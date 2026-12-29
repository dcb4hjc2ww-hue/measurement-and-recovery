import Minimum
import GrayGuard

/-! Each high-layer marker takes exactly one vacated address. -/
namespace Quarter
open PathClock Node Timing
namespace Walk
variable {I : Type} [DecidableEq I] {n k : Nat} (w : Walk I n)
noncomputable def index (x : Point I) := Classical.choose (w.onto x)

theorem own {i : Nat} (hi : i < n) : w.index (w.g i) = i := by
  have h := Classical.choose_spec (w.onto (w.g i))
  exact w.inj h.1 hi h.2.symm

noncomputable def nameSlot : Node (Option I) → Point (Option I)
  | lo x => x
  | hi x => put (x none) (w.g (w.index (fun i => x (some i)) + 1))

theorem marker {i : Nat} (hi : i < n) :
    w.nameSlot (w.B i (w.c (i+1))) = put (w.c (i+1)) (w.g (i+1)) := by
  change put (w.c (i+1)) (w.g (w.index (w.g i)+1)) = _
  rw [w.own hi]

theorem nameInj (hk : k < n) {x y : Node (Option I)} (hx : w.Start k x)
    (hy : w.Start k y) (e : w.nameSlot x = w.nameSlot y) : x = y := by
  cases x with
  | lo x =>
    cases y with
    | lo y => exact congrArg lo e
    | hi y =>
      obtain ⟨i,h,rfl⟩ := hy
      exact False.elim (hx (i+1) (by omega) h (e.trans (w.marker (by omega : i < n))))
  | hi x =>
    obtain ⟨i,h,rfl⟩ := hx
    cases y with
    | lo y => exact False.elim (hy (i+1) (by omega) h (e.symm.trans (w.marker (by omega : i < n))))
    | hi y =>
      obtain ⟨j,f,rfl⟩ := hy
      have eq := (w.marker (by omega : i < n)).symm.trans (e.trans (w.marker (by omega : j < n)))
      have := w.inj (by omega) (by omega) (putEq.mp eq).2
      have : i = j := by omega
      subst j; rfl

variable [Fintype I]
theorem size (hk : k < n) : Nat.card (Subtype (w.Start k)) = 2 ^ Fintype.card (Option I) := by
  apply Nat.le_antisymm _ (minimumSize (w.done hk))
  have f := Nat.card_le_card_of_injective
    (fun u : Subtype (w.Start k) => w.nameSlot u.val)
    (fun u v eq => Subtype.ext (w.nameInj hk u.property v.property eq))
  unfold Point at f
  rwa [Nat.card_eq_fintype_card (α:=Option I → Bool),Fintype.card_fun,Fintype.card_bool] at f

end Walk

theorem existsOrder (m : Nat) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I), Fintype.card I = m ∧ Nonempty (Walk I (2^m)) := by
  induction m with
  | zero => exact ⟨Empty,inferInstance,inferInstance,by simp,⟨Walk.base⟩⟩
  | succ m ih =>
    obtain ⟨I,di,fi,card,⟨w⟩⟩ := ih
    exact ⟨Option I,inferInstance,inferInstance,by simp [card],
      ⟨by rw [Nat.pow_succ,Nat.mul_comm]; exact w.double⟩⟩

#print axioms existsOrder
end Quarter

