import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LucasLehmer

/-!
# The sharp odd multiplier bound for powers of two

Gregory Fairweather · Regis University · AI-assisted formalization.
This standalone result concerns abundance tests, without a claim about weirdness.
-/

namespace OddProbe
open Nat Finset

theorem deficit (i : ℕ) : (∑ d ∈ (2^i : ℕ).divisors, d) + 1 = 2^(i+1) := by
  rw [sum_divisors_prime_pow prime_two]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ _ (i+1)]
    omega

/-- An odd prime gives a single exact threshold. -/
theorem prime_test {p : ℕ} (hp : p.Prime) (odd : Odd p) (i : ℕ) :
    Abundant (2^i*p) ↔ p+1 < 2^(i+1) := by
  have sp : (∑ d ∈ p.divisors, d) = p+1 := by
    conv_lhs => arg 1; rw [← pow_one p]
    rw [sum_divisors_prime_pow hp]
    simp [sum_range_succ, add_comm]
  have e := deficit i
  have ep := congrArg (· * p) e
  rw [add_mul, one_mul] at ep
  rw [abundant_iff_sum_divisors, (odd.coprime_two_left.pow_left i).sum_divisors_mul,
    sp, mul_add, mul_one, ← mul_assoc, ← pow_succ']
  change _ ↔ p+1 < 2^(i+1)
  rw [show i.succ = i+1 by rfl]
  omega

private lemma up {i j v : ℕ} (h : Abundant (2^i*v)) (le : i ≤ j) (hv : v ≠ 0) :
    Abundant (2^j*v) :=
  h.of_dvd (mul_dvd_mul_right (pow_dvd_pow 2 le) v) (by positivity)

/-- On any list of powers of two with at least two distinct entries,
the penultimate exponent controls every prime threshold. Only the pair
1 and 2 can impose a further cost. -/
theorem sparse_iff {S : ℕ → Prop} {a b : ℕ} (ha : S a) (hb : S b) (lt : a < b)
    (top : ∀ i, S i → i ≤ a ∨ i = b) (M : ℕ) :
    (∀ i j : ℕ, S i → S j → i < j → ∃ v ≤ M, Odd v ∧ ¬ Abundant (2^i*v) ∧ Abundant (2^j*v)) ↔
      (S 0 → S 1 → 9 ≤ M) ∧ ∃ p ≤ M, p.Prime ∧ Odd p ∧ 2^(a+1) ≤ p+1 := by
  constructor
  · intro sep
    constructor
    · intro h0 h1
      obtain ⟨u,um,ou,_,au⟩ := sep 0 1 h0 h1 (by decide)
      have small : ∀ v ∈ range 9, v % 2 = 1 → ¬ Abundant (2*v) := by decide +kernel
      by_contra! bad
      exact small u (mem_range.mpr (by omega)) (Nat.odd_iff.mp ou) au
    obtain ⟨v,vm,ov,ok,bad⟩ := sep a b ha hb lt
    have nz : v ≠ 0 := by have := Nat.odd_iff.mp ov; omega
    have nv : v ≠ 1 := by
      intro e
      rw [e, mul_one, abundant_iff_sum_divisors, ← pow_succ'] at bad
      have := deficit b
      omega
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd nv
    have op : Odd p := coprime_two_left.mp (ov.coprime_two_left.of_dvd_right dv)
    refine ⟨p,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans vm,hp,op,?_⟩
    exact le_of_not_gt fun low ↦ ok (((prime_test hp op a).mpr low).of_dvd
      (mul_dvd_mul_left _ dv) (mul_ne_zero (by positivity) nz))
  · rintro ⟨nine,p,pm,hp,op,ge⟩ i j si sj ij
    by_cases z : i = 0
    · subst i
      by_cases e : j = 1
      · subst j
        exact ⟨9,nine si sj,by decide,by decide +kernel,by decide +kernel⟩
      have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
      exact ⟨3,h3.trans pm,by decide,by decide +kernel,
        up (i := 2) (v := 3) (by decide +kernel) (by omega) (by decide)⟩
    have le : i ≤ a := by have := top i si; have := top j sj; omega
    have big : 1 < (2:ℕ)^i := Nat.one_lt_pow z (by decide)
    obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(i+1)-1) (by
      rw [pow_succ]; omega)
    have lp := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ le)).trans ge
    have test : ∃ s ≤ M, s.Prime ∧ 2^(i+1) ≤ s+1 ∧ s+1 < 2^(i+2) := by
      rw [pow_succ _ (i+1)]
      rcases le_total p q with le | le
      · exact ⟨p,pm,hp,lp,by omega⟩
      · exact ⟨q,le.trans pm,hq,by omega,by omega⟩
    obtain ⟨s,sm,hs,left,right⟩ := test
    have os : Odd s := hs.odd_of_ne_two (by rw [pow_succ] at left; omega)
    exact ⟨s,sm,os,mt (prime_test hs os i).mp left.not_gt,
      up ((prime_test hs os (i+1)).mpr right) ij hs.ne_zero⟩

/-- However far away the third input lies, the list 1, 4, 2^b has sharp cap 7. -/
theorem three_powers {b : ℕ} (hb : 2 < b) (M : ℕ) :
    (∀ i j : ℕ, (i = 0 ∨ i = 2 ∨ i = b) → (j = 0 ∨ j = 2 ∨ j = b) → i < j →
      ∃ v ≤ M, Odd v ∧ ¬ Abundant (2^i*v) ∧ Abundant (2^j*v)) ↔ 7 ≤ M := by
  rw [sparse_iff (S := fun i ↦ i = 0 ∨ i = 2 ∨ i = b)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hb (by intro i hi; omega)]
  exact ⟨fun ⟨_,p,pm,_,_,le⟩ ↦ by norm_num at le; omega,
    fun h ↦ ⟨by omega,7,h,by decide,by decide,by decide⟩⟩

/-- For consecutive exponents only the first and last cuts matter. -/
theorem separates_iff (n M : ℕ) :
    (∀ i j : ℕ, i < j → j ≤ n → ∃ v ≤ M, Odd v ∧ ¬ Abundant (2^i*v) ∧ Abundant (2^j*v)) ↔
      n = 0 ∨ (9 ≤ M ∧ ∃ p ≤ M, p.Prime ∧ 2^n ≤ p+1) := by
  obtain _ | n := n
  · exact iff_of_true (by intro i j ij jn; omega) (Or.inl rfl)
  have h := sparse_iff (S := fun i ↦ i ≤ n+1) (Nat.le_succ n) le_rfl
    (Nat.lt_succ_self n) (by intro i hi; omega) M
  constructor
  · intro sep
    obtain ⟨nine,p,pm,hp,_,ge⟩ := h.mp fun i j _ jn ij ↦ sep i j ij jn
    exact Or.inr ⟨nine (by omega) (by omega),p,pm,hp,ge⟩
  · rintro (impossible | ⟨nine,p,pm,hp,ge⟩) i j ij jn
    · omega
    have prime : ∃ q ≤ M, q.Prime ∧ Odd q ∧ 2^(n+1) ≤ q+1 := by
      by_cases eq : p = 2
      · exact ⟨3,by omega,by decide,by decide,by omega⟩
      exact ⟨p,pm,hp,hp.odd_of_ne_two eq,ge⟩
    exact h.mpr ⟨fun _ _ ↦ nine,prime⟩ i j (by omega) jn ij

/-- A sharp concrete limit with primality checked by Lucas–Lehmer. -/
theorem thirty_two (M : ℕ) :
    (∀ i j : ℕ, i < j → j ≤ 31 → ∃ v ≤ M, Odd v ∧ ¬ Abundant (2^i*v) ∧ Abundant (2^j*v)) ↔
      2147483647 ≤ M := by
  have hp : Nat.Prime 2147483647 := lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  rw [separates_iff, or_iff_right (by decide : 31 ≠ 0),
    show (2:ℕ)^31 = 2147483648 by decide +kernel]
  exact ⟨fun ⟨_,p,pm,_,le⟩ ↦ by omega,
    fun le ↦ ⟨by omega,2147483647,le,hp,by decide⟩⟩

end OddProbe
