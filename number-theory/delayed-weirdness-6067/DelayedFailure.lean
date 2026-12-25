import DelayedWitness

/-! A permanent weird tower, one-less witnesses and the preceding multiplier bound
give finite first failures with no uniform upper bound, at a fixed fresh prime. -/
namespace Delayed
open Finset
open scoped ArithmeticFunction.sigma

theorem coprime_repunit {b r l : ℕ} (hb : 0 < b) (hr : 1 < r) (hl : l.Prime)
    (hlr : r < l) (hlb : b < l) (i : ℕ) :
    (b*r^i).Coprime (R r l) := by
  apply Nat.coprime_of_dvd
  intro q hq hqbr hqd
  have h := big_prime hr hl hlr hq hqd
  rcases hq.dvd_mul.mp hqbr with d | d
  · have le := Nat.le_of_dvd hb d
    omega
  · have le := Nat.le_of_dvd (show 0 < r by omega) (hq.dvd_of_dvd_pow d)
    omega

theorem repunit_gt_one {r l : ℕ} (hr : 1 < r) (hl : 1 < l) :
    1 < R r l := by
  cases l with
  | zero => omega
  | succ n =>
    unfold R
    rw [geom_sum_succ]
    have h := Nat.mul_pos (show 0 < r by omega) (R_pos (r := r) (show 0 < n by omega))
    unfold R at h
    omega

/-- A single witness persists at every later exponent, even for a composite base r. -/
theorem persist {m r i j : ℕ} (hr : 0 < r) (h : (m*r^i).Pseudoperfect)
    (le : i ≤ j) : (m*r^j).Pseudoperfect := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, ← mul_assoc]
  exact PrimePowerLifts.lift_representation h (pow_pos hr t)

theorem arbitrary_delay {b r : ℕ} (hb : 0 < b) (hr : r.Prime) (hn : ¬ r ∣ b)
    (allw : ∀ j : ℕ, (b*r^j).Weird) (initial : Near b)
    (digit : ∃ u ⊆ b.divisors, (∑ d ∈ u, d) + 1 = r) (K : ℕ) :
    ∃ m j : ℕ, m.Coprime r ∧ K < j ∧
      (∀ i : ℕ, i ≤ K → (m*r^i).Weird) ∧
      (∀ i : ℕ, j ≤ i → (m*r^i).Pseudoperfect) := by
  let S := σ 1 (b*r^K)
  obtain ⟨l,hbig,hl⟩ := Nat.exists_infinite_primes (r^(S+1)+b+r+K+2)
  have hlr : r < l := by omega
  have hlb : b < l := by omega
  have hlg : r^(S+1) < l := by omega
  have pp := repunit_gt_one hr.one_lt hl.one_lt
  have pos : 0 < R r l := by omega
  have cp := coprime_repunit hb hr.one_lt hl hlr hlb
  have eq (i : ℕ) : b*R r l*r^i = b*r^i*R r l := by ring
  refine ⟨b*R r l,l-1,?_,by omega,?_,?_⟩
  · apply (hr.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    rcases hr.dvd_mul.mp h with d | d
    · exact hn d
    · have no := big_prime hr.one_lt hl hlr hr d
      omega
  · intro i hi
    rw [eq]
    refine WeirdInterval.coprime_multiplier (allw i) pos (cp i) ?_
    have ds : (b*r^i).divisors ⊆ (b*r^K).divisors :=
      Nat.divisors_subset_of_dvd (Nat.mul_pos hb (pow_pos hr.pos _)).ne'
        (Nat.mul_dvd_mul_left _ (pow_dvd_pow r hi))
    have le : σ 1 (b*r^i) ≤ S := by
      unfold S
      rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
      exact sum_le_sum_of_subset ds
    exact (Nat.mul_le_mul_right _ le).trans_lt (light hr.one_lt hl hlr hlg)
  · intro i hi
    apply persist hr.pos _ hi
    rw [eq]
    exact fill pp (cp _) (near_tower hb hr.one_lt hn initial digit _) (hit_repunit hb hr.one_lt)

/-- An initially weird segment and one later witness suffice for an exact cutoff. -/
theorem firstFailure {m r K : ℕ} (hr : 0 < r)
    (good : ∀ i : ℕ, i ≤ K → (m*r^i).Weird)
    (ex : ∃ j : ℕ, (m*r^j).Pseudoperfect) :
    ∃ k : ℕ, K < k ∧ (∀ i : ℕ, i < k → (m*r^i).Weird) ∧
      (∀ i : ℕ, k ≤ i → (m*r^i).Pseudoperfect) := by
  classical
  have hw : m.Weird := by simpa using good 0 (Nat.zero_le _)
  have mpos : m ≠ 0 := fun hz => Nat.not_abundant_zero (hz ▸ hw.1)
  have hk := Nat.find_spec ex
  refine ⟨Nat.find ex, lt_of_not_ge (fun le => (good _ le).2 hk), ?_, fun _ => persist hr hk⟩
  exact fun i hi => ⟨hw.1.of_dvd (dvd_mul_right _ _) (Nat.mul_ne_zero mpos (pow_pos hr i).ne'),
    Nat.find_min ex hi⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem start4030 : Near 4030 := by
  refine ⟨{1,2,10,13,26,31,62,65,130,155,310,403,806,2015}, ?_, ?_⟩ <;> decide +kernel

theorem digit6067 : ∃ u ⊆ (4030 : ℕ).divisors, (∑ d ∈ u, d) + 1 = 6067 := by
  refine ⟨{1,2,5,13,2015,4030}, ?_, ?_⟩ <;> decide +kernel

/-- For each K a weird base m with fresh prime 6067 and a finite first failure beyond K. -/
theorem unbounded_first_failure (K : ℕ) :
    ∃ m k : ℕ, Nat.Prime 6067 ∧ m.Coprime 6067 ∧ m.Weird ∧ K < k ∧
      (∀ i : ℕ, i < k → (m*6067^i).Weird) ∧
      (∀ i : ℕ, k ≤ i → (m*6067^i).Pseudoperfect) := by
  have pr : Nat.Prime 6067 := by decide +kernel
  obtain ⟨m,j,cop,_,good,bad⟩ := arbitrary_delay (b := 4030) (by decide) pr
    (by decide) (PrimePowerLifts.exceptional_4030 (Or.inl rfl)) start4030 digit6067 K
  obtain ⟨k,cut⟩ := firstFailure pr.pos good ⟨j,bad j le_rfl⟩
  exact ⟨m,k,pr,cop,by simpa using good 0 (Nat.zero_le _),cut⟩

#print axioms persist
#print axioms firstFailure
#print axioms arbitrary_delay
#print axioms unbounded_first_failure
end Delayed
