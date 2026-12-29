import GrayOrder

/-! The start and the upper bound on its synchronous completion time. -/
namespace Quarter.Walk
open PathClock Node Timing
variable {I : Type} [DecidableEq I] {n k i j t v : Nat} {s r : Bool} (w : Walk I n)

def A (i : Nat) (s : Bool) := lo (put s (w.g i))
def B (i : Nat) (s : Bool) := hi (put s (w.g i))
def Start (k : Nat) : Node (Option I) → Prop
  | lo x => ∀ i, 0 < i → i ≤ k → x ≠ put (w.c i) (w.g i)
  | hi x => ∃ i, i < k ∧ x = put (w.c (i+1)) (w.g i)
abbrev BlueAt (k t : Nat) := Blue E (w.Start k) t
def b (i : Nat) := !(w.c (i+1))

theorem existsSlot (x : Point (Option I)) : ∃ i, i < n ∧ ∃ s, x = put s (w.g i) := by
  obtain ⟨i,hi,h⟩ := w.onto (fun j => x (some j))
  exact ⟨i,hi,x none,by rw [← h]; exact unfoldPut x⟩

theorem Aa (e : Edge (w.g i) (w.g j)) (s : Bool) : E (w.A i s) (w.A j s) :=
  putEdge.mpr (Or.inr ⟨rfl,e⟩)
theorem Bb (e : Edge (w.g i) (w.g j)) (s : Bool) : E (w.B i s) (w.B j s) :=
  putEdge.mpr (Or.inr ⟨rfl,e⟩)
theorem An (hi : i < n) (hj : j < n) (ne : i ≠ j) : w.A i s ≠ w.A j r :=
  fun h => ne (w.inj hi hj (putEq.mp (lo.inj h)).2)
theorem Bn (hi : i < n) (hj : j < n) (ne : i ≠ j) : w.B i s ≠ w.B j r :=
  fun h => ne (w.inj hi hj (putEq.mp (Node.hi.inj h)).2)

theorem allAt {x : Point (Option I)} (_hi : i < n) (e : Edge (put s (w.g i)) x) :
    x = put (!s) (w.g i) ∨ ∃ v, v < n ∧ Edge (w.g i) (w.g v) ∧ x = put s (w.g v) := by
  obtain ⟨j,hj,r,rfl⟩ := w.existsSlot x
  rcases putEdge.mp e with ⟨ne,h⟩|⟨rfl,h⟩
  · exact Or.inl (putEq.mpr ⟨other ne.symm,h.symm⟩)
  · exact Or.inr ⟨j,hj,h,rfl⟩

theorem aroundA {z : Node (Option I)} (hi : i < n) (e : E (w.A i s) z) :
    z = w.B i s ∨ z = w.A i (!s) ∨ ∃ v, v < n ∧ Edge (w.g i) (w.g v) ∧ z = w.A v s := by
  cases z with
  | hi x => exact Or.inl (congrArg Node.hi (Eq.symm e))
  | lo x =>
    rcases w.allAt hi e with h|⟨v,hv,a,h⟩
    · exact Or.inr (Or.inl (congrArg lo h))
    · exact Or.inr (Or.inr ⟨v,hv,a,congrArg lo h⟩)

theorem aroundB {z : Node (Option I)} (hi : i < n) (e : E (w.B i s) z) :
    z = w.A i s ∨ z = w.B i (!s) ∨ ∃ v, v < n ∧ Edge (w.g i) (w.g v) ∧ z = w.B v s := by
  cases z with
  | lo x => exact Or.inl (congrArg lo (Eq.symm e))
  | hi x =>
    rcases w.allAt hi e with h|⟨v,hv,a,h⟩
    · exact Or.inr (Or.inl (congrArg Node.hi h))
    · exact Or.inr (Or.inr ⟨v,hv,a,congrArg Node.hi h⟩)

theorem stay {u : Nat} {z : Node (Option I)} (b : w.BlueAt k t z) (le : t ≤ u) :
    w.BlueAt k u z := by
  induction le with
  | refl => exact b
  | step _ ih => exact Or.inl ih

theorem ready (hk : k < n) (hi : i < n) (h : i = 0 ∨ k < i ∨ s ≠ w.c i) :
    w.BlueAt k t (w.A i s) := by
  apply w.stay (t:=0) _ (Nat.zero_le t)
  intro j hj hjk e
  obtain ⟨a,b⟩ := putEq.mp e
  have := w.inj hi (by omega) b
  rcases h with h|h|h
  · omega
  · omega
  · exact h (by rw [this]; exact a)

theorem swept (hk : k < n) (ht : t ≤ k) :
    ∀ i, i ≤ t → ∀ s, w.BlueAt k t (w.A i s) := by
  induction t with
  | zero =>
    intro i hi s; exact w.ready hk (by omega) (Or.inl (by omega))
  | succ t ih =>
    intro i hi s
    by_cases old : i ≤ t
    · exact Or.inl (ih (by omega) i old s)
    have : i = t+1 := by omega
    subst i
    by_cases same : s = w.c (t+1)
    · subst s
      refine Or.inr ⟨_,w.Aa (w.step (by omega : t+1 < n)) _,ih (by omega) t (by omega) _,?_⟩
      intro z e ne
      rcases w.aroundA (by omega) e with rfl|rfl|⟨v,hv,a,rfl⟩
      · exact w.stay (t:=0) (z:=w.B t (w.c (t+1))) ⟨t,ht,rfl⟩ (Nat.zero_le t)
      · exact ih (by omega) t (by omega) _
      · by_cases prev : v ≤ t
        · exact ih (by omega) v prev _
        · have nv : v ≠ t+1 := fun h => ne (by rw [h])
          apply w.ready hk hv
          right; right; rw [w.chord (by omega : t+1 < v) hv a]
          cases w.c (t+1) <;> decide
    · exact w.ready hk (by omega) (Or.inr (Or.inr same))

theorem done (hk : k < n) : ∀ z, w.BlueAt k (k+1) z := by
  have a : ∀ x, w.BlueAt k k (lo x) := by
    intro x
    obtain ⟨i,hi,s,rfl⟩ := w.existsSlot x
    by_cases h : i ≤ k
    · exact w.swept hk (Nat.le_refl _) i h s
    · exact w.ready hk hi (Or.inr (Or.inl (by omega)))
  intro z
  cases z with
  | lo x => exact Or.inl (a x)
  | hi x =>
    refine Or.inr ⟨lo x,rfl,a x,?_⟩
    intro z e ne
    cases z with
    | lo y => exact a y
    | hi y => exact False.elim (ne (congrArg hi (Eq.symm e)))

end Quarter.Walk

