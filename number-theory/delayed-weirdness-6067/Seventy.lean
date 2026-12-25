import PrimePowerLifts

/- A separate example. No other module imports it. -/
namespace PrimePowerLifts
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- For the finitely many small primes, a row lists distinct proper divisors of 70p
whose sum equals 70p. All rows are checked below by the kernel. -/
private def smallWitness : ℕ → Finset ℕ
  | 2 => {70,35,28,7}
  | 3 => {105,70,35}
  | 5 => {175,70,50,35,14,5,1}
  | 7 => {245,98,70,49,14,7,5,2}
  | 11 => {385,154,77,70,55,22,7}
  | 13 => {455,182,91,70,65,26,14,7}
  | 17 => {595,238,119,85,70,35,34,14}
  | 19 => {665,266,190,133,38,19,14,5}
  | 23 => {805,322,230,115,70,35,23,10}
  | 29 => {1015,406,290,203,70,29,10,7}
  | 31 => {1085,434,310,217,62,31,14,10,7}
  | 37 => {1295,518,370,259,74,37,35,2}
  | 41 => {1435,574,410,287,82,70,7,5}
  | 43 => {1505,602,430,301,70,43,35,14,10}
  | 47 => {1645,658,470,329,94,70,14,10}
  | 53 => {1855,742,530,371,106,70,14,10,7,5}
  | 59 => {2065,826,590,413,118,59,35,14,10}
  | 61 => {2135,854,610,427,122,70,35,10,7}
  | 67 => {2345,938,670,469,134,70,35,14,10,5}
  | 71 => {2485,994,710,497,142,71,35,14,10,7,5}
  | 73 => {2555,1022,730,511,146,73,35,14,10,7,5,2}
  | 79 => {2765,1106,790,553,158,79,70,7,2}
  | 83 => {2905,1162,830,581,166,83,70,7,5,1}
  | 89 => {3115,1246,890,623,178,89,70,14,5}
  | 97 => {3395,1358,970,679,194,97,70,14,7,5,1}
  | 101 => {3535,1414,1010,707,202,101,70,14,10,7}
  | 103 => {3605,1442,1030,721,206,103,70,14,10,7,2}
  | 107 => {3745,1498,1070,749,214,107,70,35,2}
  | 109 => {3815,1526,1090,763,218,109,70,14,10,7,5,2,1}
  | 113 => {3955,1582,1130,791,226,113,70,35,7,1}
  | 127 => {4445,1778,1270,889,254,127,70,35,10,7,5}
  | 131 => {4585,1834,1310,917,262,131,70,35,14,7,5}
  | 137 => {4795,1918,1370,959,274,137,70,35,14,10,7,1}
  | 139 => {4865,1946,1390,973,278,139,70,35,14,10,7,2,1}
  | _ => ∅

set_option maxRecDepth 100000 in
private theorem smallWitness_ok : ∀ i : Fin 149, (i : ℕ).Prime →
    (∑ d ∈ smallWitness i, d) = 70*i.val ∧
    ∀ d ∈ smallWitness i, d ∣ 70*i.val ∧ d < 70*i.val := by decide +kernel

/-- Exact threshold for every positive exponent, including primes dividing 70. -/
theorem seventy_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (70*p^k).Weird ↔ 149 ≤ p := by
  constructor
  · intro hw
    by_contra! h
    obtain ⟨hs,hd⟩ := smallWitness_ok ⟨p,h⟩ hp
    have hbase : (70*p).Pseudoperfect :=
      ⟨Nat.mul_pos (by decide) hp.pos,smallWitness p,fun d hmem =>
        Nat.mem_properDivisors.mpr (hd d hmem),hs⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    apply hw.2
    simpa only [pow_succ', ← mul_assoc] using lift_representation hbase (pow_pos hp.pos j)
  · intro h
    apply large_prime_powers Nat.weird_seventy hp _ k
    have hσ : (∑ d ∈ (70:ℕ).divisors,d) = 144 := by decide
    omega

#print axioms seventy_iff
end PrimePowerLifts
