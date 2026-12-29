import Std

/-! An exact timing criterion for ordinary, simultaneous zero forcing.
    E is adjacency. B is the initial blue set. At a successor time every
    premise in the rule refers only to the previous round. -/
namespace Timing
variable {V : Type} (E : V → V → Prop) (B : V → Prop)

def Blue : Nat → V → Prop
  | 0, v => B v
  | t + 1, v => Blue t v ∨ ∃ x, E x v ∧ Blue t x ∧
      ∀ y, E x y → y ≠ v → Blue t y

end Timing
