import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties

open scoped ArithmeticFunction.sigma

namespace WeirdInterval
open Finset

/-- For a weird `m`, a coprime multiplier preserves weirdness when all divisor
terms outside its multiples have total mass below the multiplier. -/
theorem coprime_multiplier {m t : ℕ} (hm : m.Weird) (ht : 0 < t) (cop : m.Coprime t)
    (bound : (σ 1 m) * (σ 1 t - t) < t) : (m*t).Weird := by
  have hm0 : m ≠ 0 := fun eq => Nat.not_abundant_zero (eq ▸ hm.1)
  have hmt : m*t ≠ 0 := Nat.mul_ne_zero hm0 ht.ne'
  refine ⟨hm.1.of_dvd (dvd_mul_right _ _) hmt, ?_⟩
  rintro ⟨_, s, sub, total⟩
  let top := s.filter (fun d => t ∣ d)
  let rest := s.filter (fun d => ¬t ∣ d)
  let quotient := top.image (· / t)
  let allTop := m.divisors.image (· * t)
  have recovery (d : ℕ) (hd : d ∈ top) : d/t*t = d :=
    Nat.div_mul_cancel (mem_filter.mp hd).2
  have quotient_sub : quotient ⊆ m.properDivisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (sub (mem_filter.mp hd).1)
    rw [← recovery d hd] at dvd lt
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_right ht dvd, (Nat.mul_lt_mul_right ht).mp lt⟩
  have top_sum : (∑ d ∈ quotient, d)*t = ∑ d ∈ top, d := by
    unfold quotient
    rw [sum_image, sum_mul]
    · exact sum_congr rfl recovery
    · intro a ha b hb eq
      simpa only [recovery a ha, recovery b hb] using congrArg (· * t) eq
  have outside_disjoint : Disjoint rest allTop := by
    apply disjoint_left.mpr
    intro d hd ha
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hd).2 (dvd_mul_left t a)
  have union_sub : rest ∪ allTop ⊆ (m*t).divisors := by
    intro d hd
    rcases mem_union.mp hd with hr | ha
    · exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_properDivisors.mp (sub (mem_filter.mp hr).1)).1, hmt⟩
    · obtain ⟨a, mem, rfl⟩ := mem_image.mp ha
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp mem).1 t, hmt⟩
  have allTop_sum : (∑ d ∈ allTop, d) = (σ 1 m)*t := by
    unfold allTop
    rw [sum_image, ArithmeticFunction.sigma_one_apply, sum_mul]
    intro _ _ _ _ eq
    exact Nat.eq_of_mul_eq_mul_right ht eq
  have union_bound : (∑ d ∈ rest ∪ allTop, d) ≤ ∑ d ∈ (m*t).divisors, d :=
    sum_le_sum_of_subset_of_nonneg union_sub (fun d _ _ => Nat.zero_le d)
  rw [sum_union outside_disjoint, allTop_sum, cop.sum_divisors_mul,
    ← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply] at union_bound
  have rest_lt : (∑ d ∈ rest, d) < t := by
    apply lt_of_le_of_lt _ bound
    rw [Nat.mul_sub_left_distrib]
    exact Nat.le_sub_of_add_le union_bound
  have split_sum : (∑ d ∈ quotient, d)*t + (∑ d ∈ rest, d) = m*t := by
    rw [top_sum]
    exact (sum_filter_add_sum_filter_not s (fun d => t ∣ d) id).trans total
  have quotient_le : (∑ d ∈ quotient, d) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ ht
    omega
  have quotient_lt : (∑ d ∈ quotient, d) < m := by
    apply lt_of_le_of_ne quotient_le
    intro eq
    exact hm.2 ⟨Nat.pos_of_ne_zero hm0, quotient, quotient_sub, eq⟩
  have gap := Nat.mul_le_mul_right t (Nat.succ_le_of_lt quotient_lt)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at gap
  omega

#print axioms coprime_multiplier
end WeirdInterval
