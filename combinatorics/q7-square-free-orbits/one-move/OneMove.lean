import Inputs
namespace Coverage
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

def slot (x j : Nat) := 64*j + x % (2^j) + (x / 2^(j+1))*2^j
def bit (x j : Nat) := 1 <<< (447 - slot x j)
def edge (g x j : Nat) : Bool := (g &&& bit x j) != 0
def mask (g x : Nat) : Nat :=
  ((List.range 7).map fun j => if edge g x j then 2^j else 0).sum
def equalPairs (g : Nat) := (List.range 64).filter fun x => mask g x == mask g (127-x)
def cardinal (g : Nat) := ((List.range 448).filter fun k => (g &&& (1 <<< k)) != 0).length

-- A square has a unique corner where both of its variable bits are zero.
def clear (g : Nat) : Bool :=
  (List.range 7).all fun j => (List.range j).all fun i =>
    (List.range 128).all fun x =>
      (x &&& (2^i + 2^j)) != 0 ||
      !(edge g x i && edge g x j && edge g (x+2^i) j && edge g (x+2^j) i)

def original : Nat := 0x18e7e77ee77e7e834abdbde7bde7e799897e7edb7edbdba4a4dbdbe7dbe7e79cff7f699696697ffbff7f966969967ffbff7f699696697ffb
def changed := original ^^^ (([0,1,3,4,5,6].map (bit 125)).sum)

theorem fromReference : (sample[123]?).map Prod.fst = some original := by decide +kernel
theorem switch : mask original 125 = 15 ∧ mask changed 125 = 116 := by decide +kernel
theorem valid : cardinal original = 304 ∧ cardinal changed = 304 ∧
    clear original = true ∧ clear changed = true := by decide +kernel
theorem vanished : equalPairs original = [10] ∧ equalPairs changed = [] := by decide +kernel
theorem pairs : sample.all (fun p => (p.2 < 64) &&
    mask p.1 p.2 == mask p.1 (127-p.2)) = true := by decide +kernel

def Carries (c d : Nat) : Prop :=
  ∃ f g : Nat → Nat, ∀ x, x < 128 →
    f x < 128 ∧ f (127-x) = 127 - f x ∧ mask d (f x) = g (mask c x)

theorem separated : (List.range 128).all (fun x =>
    mask changed x != mask changed (127-x)) = true := by decide +kernel

theorem missing (p : Nat × Nat) (hp : p ∈ sample) : ¬ Carries p.1 changed := by
  rintro ⟨f, g, h⟩
  have K := List.all_eq_true.mp pairs p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at K
  obtain ⟨lt, opp, eq⟩ := h p.2 (by omega)
  have opp_eq := (h (127-p.2) (by omega)).2.2
  have J := List.all_eq_true.mp separated (f p.2) (List.mem_range.mpr lt)
  rw [← opp, eq, opp_eq, K.2] at J
  simp at J

#print axioms fromReference
#print axioms switch
#print axioms valid
#print axioms vanished
#print axioms missing
end Coverage
