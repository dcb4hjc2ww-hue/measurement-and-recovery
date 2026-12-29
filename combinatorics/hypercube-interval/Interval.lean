import GraySize
import Mathlib.Data.Fintype.EquivFin

/-! Final statement on the literal graph of length-d binary strings.
    Moving between coordinate systems does not change even a single round. -/
namespace Quarter
open PathClock Timing Node

variable {I : Type} [DecidableEq I] {d : Nat}
def flatten : Node I ≃ Point (Option I) where
  toFun
    | lo x => put false x
    | hi x => put true x
  invFun x := if x none then hi (fun j => x (some j)) else lo (fun j => x (some j))
  left_inv x := by cases x <;> rfl
  right_inv x := by
    have h := unfoldPut x
    cases e : x none <;> rw [e] at h <;> simp [e] <;> exact h.symm

theorem flatEdge (x y : Node I) : Edge (flatten x) (flatten y) ↔ E x y := by
  cases x <;> cases y <;> simp [flatten,putEdge,E]

def relabel (f : Fin d ≃ Option I) : Point (Option I) ≃ Point (Fin d) where
  toFun x j := x (f j)
  invFun y i := y (f.symm i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

theorem relabelEdge (f : Fin d ≃ Option I) (x y : Point (Option I)) :
    Edge (relabel f x) (relabel f y) ↔ Edge x y := by
  have comm (j : Fin d) :
      PathClock.flip j (relabel f x) = relabel f (PathClock.flip (f j) x) := by
    funext k; simp [PathClock.flip,relabel,f.injective.eq_iff]
  constructor
  · rintro ⟨j,h⟩; rw [comm] at h
    exact ⟨f j,(relabel f).injective h⟩
  · rintro ⟨i,rfl⟩
    exact ⟨f.symm i,by rw [comm,f.apply_symm_apply]⟩

def coords (f : Fin d ≃ Option I) : Node I ≃ Point (Fin d) :=
  flatten.trans (relabel f)

theorem coordsEdge (f : Fin d ≃ Option I) (x y : Node I) :
    Edge (coords f x) (coords f y) ↔ E x y :=
  (relabelEdge f _ _).trans (flatEdge x y)

theorem rounds (f : Fin d ≃ Option I) (S : Point (Fin d) → Prop) (t : Nat) (v : Node I) :
    Blue Edge S t (coords f v) ↔ Blue E (fun x => S (coords f x)) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro (h|⟨x,e,b,others⟩)
      · exact Or.inl ((ih _).mp h)
      obtain ⟨u,rfl⟩ := (coords f).surjective x
      refine Or.inr ⟨u,(coordsEdge f _ _).mp e,(ih _).mp b,?_⟩
      intro z a ne
      exact (ih _).mp (others _ ((coordsEdge f _ _).mpr a) (fun p => ne ((coords f).injective p)))
    · rintro (h|⟨x,e,b,others⟩)
      · exact Or.inl ((ih _).mpr h)
      refine Or.inr ⟨_,(coordsEdge f _ _).mpr e,(ih _).mpr b,?_⟩
      intro z a ne
      obtain ⟨y,rfl⟩ := (coords f).surjective z
      exact (ih _).mpr (others _ ((coordsEdge f _ _).mp a) (fun p => ne (congrArg _ p)))

omit [DecidableEq I] in
theorem sameCard (f : Fin d ≃ Option I) (S : Point (Fin d) → Prop) :
    Nat.card (Subtype (fun x => S (coords f x))) = Nat.card (Subtype S) := by
  apply Nat.card_congr
  exact { toFun := fun x => ⟨coords f x.val,x.property⟩
          invFun := fun y => ⟨(coords f).symm y.val,by simp [y.property]⟩
          left_inv := fun x => Subtype.ext ((coords f).symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext ((coords f).apply_symm_apply y.val) }


/-- Every requested time up to one quarter of the cube is attained by a
minimum zero forcing set. Edge means a single bit flip, Blue uses every
available force simultaneously, and the comparison includes all starts. -/
theorem fullInterval (d T : Nat) (hd : 2 ≤ d) (pos : 1 ≤ T) (le : T ≤ 2^(d-2)) :
    ∃ S : (Fin d → Bool) → Prop,
      Nat.card (Subtype S) = 2^(d-1) ∧
      (∀ x, Blue Edge S T x) ∧
      (∀ t, t < T → ¬ (∀ x, Blue Edge S t x)) ∧
      ∀ (R : (Fin d → Bool) → Prop) (u : Nat),
        (∀ x, Blue Edge R u x) → Nat.card (Subtype S) ≤ Nat.card (Subtype R) := by
  obtain ⟨J,dj,fj,hj,⟨w⟩⟩ := existsOrder (d-2)
  have card : Fintype.card (Option J) = d-1 := by rw [Fintype.card_option,hj]; omega
  let f : Fin d ≃ Option (Option J) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_option,card]; omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  have hk : k < 2^(d-2) := by omega
  let S := fun x => w.Start k ((coords f).symm x)
  have back : (fun x => S (coords f x)) = w.Start k := by funext x; simp [S]
  have size : Nat.card (Subtype S) = 2^(d-1) := by
    rw [← sameCard f S,back,w.size hk,card]
  have step (t : Nat) (v : Node (Option J)) :
      Blue Edge S t (coords f v) ↔ w.BlueAt k t v := by
    rw [rounds f S,back]
  refine ⟨S,size,?_,?_,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := (coords f).surjective x
    exact (step _ _).mpr ((w.exactTime hk).1 v)
  · intro t ht all
    exact (w.exactTime hk).2 t ht (fun v => (step _ _).mp (all _))
  · intro R u all
    have h := minimumSize (A:=fun x => R (coords f x)) (t:=u)
      (fun v => (rounds f R u v).mp (all _))
    rw [sameCard f R,card] at h
    exact size.le.trans h

#check fullInterval
#print axioms fullInterval
end Quarter

