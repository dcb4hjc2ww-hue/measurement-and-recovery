import Inputs

namespace Coverage

-- Delete bit j of x to number its incident edge among the 64 for axis j.
def addr (x j : Nat) := 64*j + x % (2^j) + (x / 2^(j+1))*2^j

def star (c x : Nat) : Nat :=
  ((List.range 7).map fun j => ((c >>> (447 - addr x j)) % 2) * 2^j).sum

-- Every cube automorphism has these properties. Even this weaker relation
-- would be enough to transfer an equal antipodal pair.
def Carries (c d : Nat) : Prop :=
  ∃ f g : Nat → Nat, ∀ x, x < 128 →
    f x < 128 ∧ f (127-x) = 127 - f x ∧ star d (f x) = g (star c x)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem count : sample.length = 180 := by decide +kernel
theorem pairs : sample.all (fun p => (p.2 < 64) &&
    star p.1 p.2 == star p.1 (127-p.2)) = true := by decide +kernel
theorem separates : (List.range 128).all (fun x =>
    star witness x != star witness (127-x)) = true := by decide +kernel

theorem missing (p : Nat × Nat) (hp : p ∈ sample) : ¬ Carries p.1 witness := by
  intro claim
  obtain ⟨f, g, h⟩ := claim
  have K := List.all_eq_true.mp pairs p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at K
  obtain ⟨lt, opp, eq⟩ := h p.2 (by omega)
  have opp_eq := (h (127-p.2) (by omega)).2.2
  have J := List.all_eq_true.mp separates (f p.2) (List.mem_range.mpr lt)
  rw [← opp, eq, opp_eq, K.2] at J
  simp at J

#print axioms count
#print axioms pairs
#print axioms separates
#print axioms missing
end Coverage
