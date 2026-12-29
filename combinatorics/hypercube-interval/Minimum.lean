import PathClock
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/- A dimension-free certificate for the minimum size, with an explicit
   binary code of independent assignments on one of the two layers. -/
namespace PathClock
open Timing Node Path
variable {I : Type} [DecidableEq I]
abbrev Vals (I : Type) := Point I → ZMod 2
def op (a : Finset I) (f : Vals I) (x : Point I) :=
  f x + ∑ p ∈ a, (f x + f (flip p x))

theorem op_insert (a : Finset I) (p : I) (h : p ∉ a) (f : Vals I) :
    op (insert p a) f = fun x => op a f x + (f x + f (flip p x)) := by
  funext x
  unfold op
  rw [Finset.sum_insert h]
  ac_rfl

theorem op_add (a : Finset I) (f g : Vals I) (x : Point I) :
    op a (fun y => f y + g y) x = op a f x + op a g x := by
  unfold op
  have h : ∀ p, (f x + g x + (f (flip p x) + g (flip p x))) =
      (f x + f (flip p x)) + (g x + g (flip p x)) := by intro p; ac_rfl
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  ac_rfl

theorem op_move (a : Finset I) (f : Vals I) (p : I) (x : Point I) :
    op a (fun y => f (flip p y)) x = op a f (flip p x) := by
  unfold op
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  rw [commute p q]

theorem binary (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem involution (a : Finset I) (f : Vals I) (x : Point I) : op a (op a f) x = f x := by
  induction a using Finset.induction_on with
  | empty => simp [op]
  | @insert p a h ih =>
    rw [op_insert a p h,op_insert a p h]
    dsimp only
    rw [op_add a (op a f) (fun y => f y + f (flip p y)), op_add a f (fun y => f (flip p y)),op_move,ih,twice]
    calc
      _ = f x + ((op a f x + op a f x) + (op a f (flip p x) + op a f (flip p x)) +
        ((f x + f x) + (f (flip p x) + f (flip p x)))) := by ac_rfl
      _ = f x := by simp [binary]

variable [Fintype I]
def T (f : Vals I) := op Finset.univ f
def word (f : Vals I) : Node I → ZMod 2
  | lo x => f x
  | hi x => T f x

theorem op_eq {x : Point I} {f g : Vals I} (atx : f x = g x)
    (rest : ∀ y, Edge x y → f y = g y) : T f x = T g x := by
  unfold T op
  rw [atx]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [rest _ ⟨p,rfl⟩]

theorem recover {x y : Point I} {f g : Vals I} (edge : Edge x y)
    (atx : f x = g x) (check : T f x = T g x)
    (rest : ∀ z, Edge x z → z ≠ y → f z = g z) : f y = g y := by
  obtain ⟨p,rfl⟩ := edge
  unfold T op at check
  rw [atx, ← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add (Finset.univ) (fun q => g x + g (flip q x))
        (Finset.mem_univ p)] at check
  have erase : ∑ q ∈ (Finset.univ.erase p), (g x + f (flip q x)) =
      ∑ q ∈ (Finset.univ.erase p), (g x + g (flip q x)) := by
    apply Finset.sum_congr rfl
    intro q h
    have ne := (Finset.mem_erase.mp h).1
    have diff : flip q x ≠ flip p x := by
      intro e
      apply different q x
      rw [e]; simp [flip,ne]
    rw [rest _ ⟨q,rfl⟩ diff]
  rw [erase] at check
  exact add_left_cancel (add_left_cancel (add_left_cancel check))

theorem transfer {w y : Node I} {f g : Vals I} (edge : E w y)
    (blue : word f w = word g w)
    (rest : ∀ z, E w z → z ≠ y → word f z = word g z) : word f y = word g y := by
  cases w with
  | lo x =>
    cases y with
    | lo y =>
      exact recover edge blue (rest (hi x) rfl (by simp))
        (fun z e ne => rest (lo z) e (by simpa using ne))
    | hi y =>
      change x = y at edge; subst y
      exact op_eq blue (fun z e => rest (lo z) e (by simp))
  | hi x =>
    have inv (a : Vals I) : T (T a) x = a x := involution _ _ _
    cases y with
    | lo y =>
      change x = y at edge; subst y
      have h := op_eq (f:=T f) (g:=T g) (x:=x) blue
        (fun z e => rest (hi z) e (by simp))
      rw [inv,inv] at h; exact h
    | hi y =>
      have check : T (T f) x = T (T g) x := by
        rw [inv,inv]; exact rest (lo x) rfl (by simp)
      exact recover edge blue check (fun z e ne => rest (hi z) e (by simpa using ne))


private instance nodeFinite : Finite (Node I) := by
  let idn : Node I → Bool × Point I
    | lo x => (false,x)
    | hi x => (true,x)
  apply Finite.of_injective idn
  intro u v
  cases u <;> cases v <;> simp [idn]

theorem readable {A : Node I → Prop} {t : Nat} (done : ∀ z, Blue E A t z) :
    Function.Injective (fun f : Vals I => fun z : Subtype A => word f z.val) := by
  intro f g same
  have known : ∀ n z, Blue E A n z → word f z = word g z := by
    intro n
    induction n with
    | zero => exact fun z hz => congrFun same (⟨z,hz⟩ : Subtype A)
    | succ n ih =>
      intro z b
      rcases b with old | ⟨w,e,h,rest⟩
      · exact ih z old
      · exact transfer e (ih w h) (fun y a ne => ih y (rest y a ne))
  funext x
  exact known t (lo x) (done _)

theorem minimumSize {A : Node I → Prop} {t : Nat} (done : ∀ z, Blue E A t z) :
    2 ^ Fintype.card I ≤ Nat.card (Subtype A) := by
  classical
  let _ := Fintype.ofFinite (Subtype A)
  have h := Fintype.card_le_of_injective _ (readable done)
  unfold Vals Point at h
  simp only [Fintype.card_fun, ZMod.card,Fintype.card_bool] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_not_lt (fun e => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) e))

end PathClock
