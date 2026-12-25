/-
Adapted definitions from Formal Conjectures, copyright 2025 The Formal Conjectures Authors.
The first section adapts Erdos470TwoPowPQ by kevin132046-ui. See NOTICE for sources and licenses.
Further development by Gregory Fairweather, Regis University, with AI assistance.
-/
module

public import Mathlib

@[expose] public section

namespace Erdos470

/-- A weird number without a weird proper divisor. -/
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

end Erdos470

/-
# Erdős 470: primitive weird numbers of the form `2 ^ k * p * q`

Notation used in the comments (not as Lean definitions):
`N = 2 ^ (k + 1)`, `M = N - 1`, `u = p - M`, `v = q - M`, `E = M * N - u * v`.

Assume `1 ≤ k`, `p ≠ q` primes, `N < p`, `N < q` (so `p, q` are odd and exceed `M`).

* (a) `not_abundant_of_mem_properDivisors`: no proper divisor of `n = 2^k * p * q` is abundant,
  so the "primitive" half of `PrimitiveWeird n` holds automatically.
* (b) `abundant_iff`: `n` is abundant ↔ `u * v < M * N`.
* (c) `pseudoperfect_iff`: if `n` is abundant, then
  `n` is pseudoperfect ↔ `E = c₀ + c₁ * p + c₂ * q` for some `c₀ c₁ c₂ ≤ M`.
* Main theorem `primitiveWeird_iff`: combines (a), (b), (c).

-/

open Finset

namespace Erdos470.TwoPowPQ

/- ## 0. Small arithmetic helpers -/

lemma two_pow_succ_eq (k : ℕ) : ∃ M, 2 ^ (k + 1) = M + 1 :=
  ⟨2 ^ (k + 1) - 1, by have := pow_pos (show (0 : ℕ) < 2 by norm_num) (k + 1); omega⟩

lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

lemma ne_two_of_two_pow_lt {k p : ℕ} (h : 2 ^ (k + 1) < p) : p ≠ 2 := by
  have := two_le_two_pow (m := k + 1) (by omega)
  omega

/- ## 1. Sums of divisors (Mathlib: `Nat.sum_divisors_prime_pow`, `isMultiplicative_sigma`) -/

/-- `σ(2^k) = 2^(k+1) - 1`. -/
lemma sum_divisors_two_pow (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ 2 (k + 1)]
    have := pow_pos (show (0 : ℕ) < 2 by norm_num) (k + 1)
    omega

/-- `σ` is multiplicative on coprime arguments. -/
lemma sum_divisors_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  simpa [ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sum_divisors_prime {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, add_comm]

lemma coprime_two_pow_of_ne_two {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 ^ k).Coprime p :=
  Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))

lemma sum_divisors_two_pow_mul {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ d ∈ (2 ^ k * p).divisors, d = (2 ^ (k + 1) - 1) * (p + 1) := by
  rw [sum_divisors_mul_of_coprime (coprime_two_pow_of_ne_two hp hp2),
    sum_divisors_two_pow, sum_divisors_prime hp]

lemma sum_divisors_two_pow_mul_mul {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ d ∈ (2 ^ k * p * q).divisors, d = (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) := by
  have hcop : (2 ^ k * p).Coprime q :=
    Nat.Coprime.mul_left (coprime_two_pow_of_ne_two hq hq2) ((Nat.coprime_primes hp hq).2 hpq)
  rw [sum_divisors_mul_of_coprime hcop, sum_divisors_two_pow_mul hp hp2, sum_divisors_prime hq]

/- ## 2. Part (a): no proper divisor is abundant -/

/-- `2^k * p` is not abundant when `2^(k+1) < p`. -/
lemma not_abundant_two_pow_mul {k p : ℕ} (hp : p.Prime) (hpk : 2 ^ (k + 1) < p) :
    ¬ (2 ^ k * p).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sum_divisors_two_pow_mul hp (ne_two_of_two_pow_lt hpk),
    not_lt]
  obtain ⟨M, hM⟩ := two_pow_succ_eq k
  have h2 : 2 * (2 ^ k * p) = (M + 1) * p := by rw [← hM]; ring
  rw [h2, hM, Nat.add_sub_cancel]
  rw [hM] at hpk
  nlinarith

/-- `2^j * p * q` is not abundant when `2^(j+2) < p, q`  (this is `n / 2` for `k = j + 1`). -/
lemma not_abundant_two_pow_mul_mul {j p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpj : 2 ^ (j + 1 + 1) < p) (hqj : 2 ^ (j + 1 + 1) < q) :
    ¬ (2 ^ j * p * q).Abundant := by
  rw [Nat.abundant_iff_sum_divisors,
    sum_divisors_two_pow_mul_mul hp hq (ne_two_of_two_pow_lt hpj) (ne_two_of_two_pow_lt hqj) hpq,
    not_lt]
  obtain ⟨L, hL⟩ := two_pow_succ_eq j
  have h4 : 2 ^ (j + 1 + 1) = 2 * (L + 1) := by rw [← hL]; ring
  have h2 : 2 * (2 ^ j * p * q) = (L + 1) * p * q := by rw [← hL]; ring
  rw [h2, hL, Nat.add_sub_cancel]
  rw [h4] at hpj hqj
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hpj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hqj
  -- (L+1)PQ - L(P+1)(Q+1) = 5L + La + Lb + (a+3)(b+3) ≥ 0
  nlinarith [Nat.zero_le (L * a), Nat.zero_le (L * b), Nat.zero_le (a * b)]

/-- (a) Every proper divisor of `2^k * p * q` is non-abundant (hence non-weird). -/
lemma not_abundant_of_mem_properDivisors {k p q d : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q)
    (hd : d ∈ (2 ^ k * p * q).properDivisors) : ¬ d.Abundant := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨e, he⟩, hlt⟩ := hd
  have he1 : e ≠ 1 := by
    rintro rfl
    rw [mul_one] at he
    rw [he] at hlt
    exact lt_irrefl d hlt
  -- `n / d = e` has a prime factor `r`, and `r ∈ {2, p, q}`
  obtain ⟨r, hr, e', rfl⟩ := Nat.exists_prime_and_dvd he1
  have hrn : r ∣ 2 ^ (j + 1) * p * q := ⟨d * e', by rw [he]; ring⟩
  have hr3 : r = 2 ∨ r = p ∨ r = q := by
    rcases (Nat.Prime.dvd_mul hr).1 hrn with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).1 h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).1 h))
  -- so `d` divides one of `n/2`, `n/p`, `n/q`, none of which is abundant
  suffices h : ∃ m, d ∣ m ∧ m ≠ 0 ∧ ¬ m.Abundant by
    obtain ⟨m, hdm, hm0, hm⟩ := h
    exact fun hda => hm (hda.of_dvd hdm hm0)
  rcases hr3 with h | h | h <;> rw [h] at he
  · -- r = 2 : d ∣ 2^j * p * q
    refine ⟨2 ^ j * p * q, ⟨e', ?_⟩,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hp.ne_zero) hq.ne_zero,
      not_abundant_two_pow_mul_mul hp hq hpq hpk hqk⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    calc 2 * (2 ^ j * p * q) = 2 ^ (j + 1) * p * q := by ring
      _ = d * (2 * e') := he
      _ = 2 * (d * e') := by ring
  · -- r = p : d ∣ 2^(j+1) * q
    refine ⟨2 ^ (j + 1) * q, ⟨e', ?_⟩,
      mul_ne_zero (pow_ne_zero _ two_ne_zero) hq.ne_zero, not_abundant_two_pow_mul hq hqk⟩
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p * (2 ^ (j + 1) * q) = 2 ^ (j + 1) * p * q := by ring
      _ = d * (p * e') := he
      _ = p * (d * e') := by ring
  · -- r = q : d ∣ 2^(j+1) * p
    refine ⟨2 ^ (j + 1) * p, ⟨e', ?_⟩,
      mul_ne_zero (pow_ne_zero _ two_ne_zero) hp.ne_zero, not_abundant_two_pow_mul hp hpk⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc q * (2 ^ (j + 1) * p) = 2 ^ (j + 1) * p * q := by ring
      _ = d * (q * e') := he
      _ = q * (d * e') := by ring

/- ## 3. Part (b): the abundance criterion -/

/-- (b) `2^k p q` is abundant ↔ `(p - M)(q - M) < M (M + 1)`, where `M = 2^(k+1) - 1`. -/
lemma abundant_iff {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q) :
    (2 ^ k * p * q).Abundant ↔
      (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1)) < (2 ^ (k + 1) - 1) * 2 ^ (k + 1) := by
  rw [Nat.abundant_iff_sum_divisors, sum_divisors_two_pow_mul_mul hp hq
    (ne_two_of_two_pow_lt hpk) (ne_two_of_two_pow_lt hqk) hpq]
  obtain ⟨M, hM⟩ := two_pow_succ_eq k
  have h2 : 2 * (2 ^ k * p * q) = (M + 1) * p * q := by rw [← hM]; ring
  rw [h2, hM, Nat.add_sub_cancel]
  rw [hM] at hpk hqk
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpk
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqk
  have hu : M + 1 + u + 1 - M = u + 2 := by omega
  have hv : M + 1 + v + 1 - M = v + 2 := by omega
  rw [hu, hv]
  -- identity: M(P+1)(Q+1) - (M+1)PQ = M(M+1) - (u+2)(v+2)
  constructor <;> intro h <;> nlinarith [h]

/- ## 4. Part (c): pseudoperfect ↔ the excess is a subset sum -/

/-- Complement trick: `n` is pseudoperfect ↔ the excess `E = σ(n) - 2n` is a sum of
distinct proper divisors. -/
lemma pseudoperfect_iff_exists_sum_eq_excess {n E : ℕ} (hn : 0 < n)
    (hE : ∑ i ∈ n.properDivisors, i = n + E) :
    n.Pseudoperfect ↔ ∃ t ⊆ n.properDivisors, ∑ i ∈ t, i = E := by
  unfold Nat.Pseudoperfect
  constructor
  · rintro ⟨-, s, hs, hsum⟩
    refine ⟨n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have h := Finset.sum_sdiff hs (f := fun i => i)
    omega
  · rintro ⟨t, ht, hsum⟩
    refine ⟨hn, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
    have h := Finset.sum_sdiff ht (f := fun i => i)
    omega

/-- Sum of proper divisors of `2^k p q` = `n + E` (under abundance). -/
lemma sum_properDivisors_eq {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q)
    (hab : (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1)) < (2 ^ (k + 1) - 1) * 2 ^ (k + 1)) :
    ∑ i ∈ (2 ^ k * p * q).properDivisors, i = 2 ^ k * p * q +
      ((2 ^ (k + 1) - 1) * 2 ^ (k + 1) - (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1))) := by
  have hσ := sum_divisors_two_pow_mul_mul (k := k) hp hq
    (ne_two_of_two_pow_lt hpk) (ne_two_of_two_pow_lt hqk) hpq
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hσ
  obtain ⟨M, hM⟩ := two_pow_succ_eq k
  have h2 : 2 * (2 ^ k * p * q) = (M + 1) * p * q := by rw [← hM]; ring
  rw [hM, Nat.add_sub_cancel] at hσ hab ⊢
  rw [hM] at hpk hqk
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpk
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqk
  have hu : M + 1 + u + 1 - M = u + 2 := by omega
  have hv : M + 1 + v + 1 - M = v + 2 := by omega
  rw [hu, hv] at hab ⊢
  obtain ⟨w, hw⟩ : ∃ w, M * (M + 1) = (u + 2) * (v + 2) + w :=
    ⟨M * (M + 1) - (u + 2) * (v + 2), by omega⟩
  rw [hw, Nat.add_sub_cancel_left]
  nlinarith [hσ, h2, hw]

/-- `E < p q`, so the divisors `2^i * p * q` can never occur in a representation of `E`. -/
lemma excess_lt {k p q : ℕ} (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q) :
    (2 ^ (k + 1) - 1) * 2 ^ (k + 1) - (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1))
      < p * q := by
  obtain ⟨M, hM⟩ := two_pow_succ_eq k
  rw [hM, Nat.add_sub_cancel]
  rw [hM] at hpk hqk
  have h1 : M * (M + 1) < p * q :=
    calc M * (M + 1) < (M + 1) * (M + 1) := by nlinarith
      _ ≤ p * q := Nat.mul_le_mul hpk.le hqk.le
  exact lt_of_le_of_lt (Nat.sub_le _ _) h1

/-- Every `c < 2^(k+1)` is a sum of distinct divisors of `2^k` (binary expansion). -/
lemma exists_subset_divisors_two_pow_sum (k : ℕ) :
    ∀ c, c < 2 ^ (k + 1) → ∃ A ⊆ (2 ^ k).divisors, ∑ a ∈ A, a = c := by
  induction k with
  | zero =>
    intro c hc
    have hc2 : c < 2 := by simpa using hc
    interval_cases c
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    intro c hc
    have hsub : (2 ^ k).divisors ⊆ (2 ^ (k + 1)).divisors :=
      Nat.divisors_subset_of_dvd (pow_ne_zero _ two_ne_zero) (pow_dvd_pow 2 (Nat.le_succ k))
    have hk2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hkpos := pow_pos (show (0 : ℕ) < 2 by norm_num) k
    by_cases hlt : c < 2 ^ (k + 1)
    · obtain ⟨A, hA, hsum⟩ := ih c hlt
      exact ⟨A, hA.trans hsub, hsum⟩
    · rw [pow_succ 2 (k + 1)] at hc
      obtain ⟨A, hA, hsum⟩ := ih (c - 2 ^ (k + 1)) (by omega)
      have hnot : 2 ^ (k + 1) ∉ A := by
        intro h
        have := Nat.divisor_le (hA h)
        omega
      refine ⟨insert (2 ^ (k + 1)) A, ?_, ?_⟩
      · exact Finset.insert_subset (Nat.mem_divisors_self _ (pow_ne_zero _ two_ne_zero))
          (hA.trans hsub)
      · rw [Finset.sum_insert hnot, hsum]
        omega

/-- (c, ⇐) Coefficients `c₀, c₁, c₂ ≤ M` give a set of proper divisors summing to
`c₀ + c₁ p + c₂ q`.   ⚠ most fragile block: image/union bookkeeping. -/
lemma exists_subset_of_coeffs {k p q c₀ c₁ c₂ : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q)
    (h₀ : c₀ ≤ 2 ^ (k + 1) - 1) (h₁ : c₁ ≤ 2 ^ (k + 1) - 1) (h₂ : c₂ ≤ 2 ^ (k + 1) - 1) :
    ∃ t ⊆ (2 ^ k * p * q).properDivisors, ∑ i ∈ t, i = c₀ + c₁ * p + c₂ * q := by
  have hpos := pow_pos (show (0 : ℕ) < 2 by norm_num) (k + 1)
  obtain ⟨A₀, hA₀, hs₀⟩ := exists_subset_divisors_two_pow_sum k c₀ (by omega)
  obtain ⟨A₁, hA₁, hs₁⟩ := exists_subset_divisors_two_pow_sum k c₁ (by omega)
  obtain ⟨A₂, hA₂, hs₂⟩ := exists_subset_divisors_two_pow_sum k c₂ (by omega)
  have hp2 := ne_two_of_two_pow_lt hpk
  have hq2 := ne_two_of_two_pow_lt hqk
  have hn : 0 < 2 ^ k := by positivity
  have hdiv : ∀ a ∈ (2 ^ k).divisors, a ∣ 2 ^ k := fun a ha => Nat.dvd_of_mem_divisors ha
  have hle : ∀ a ∈ (2 ^ k).divisors, a ≤ 2 ^ k := fun a ha => Nat.divisor_le ha
  -- an odd prime never divides a divisor of `2^k`
  have hndvd : ∀ {r a : ℕ}, r.Prime → r ≠ 2 → a ∣ 2 ^ k → ¬ r ∣ a := fun hr hr2 ha h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (h.trans ha)))
  -- disjointness of the three blocks
  have hd01 : Disjoint A₀ (A₁.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx1
    exact hndvd hp hp2 (hdiv _ (hA₀ hx0)) (Dvd.intro_left a rfl)
  have hd012 : Disjoint (A₀ ∪ A₁.image (· * p)) (A₂.image (· * q)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx2
    rcases Finset.mem_union.1 hx with hx0 | hx1
    · exact hndvd hq hq2 (hdiv _ (hA₀ hx0)) (Dvd.intro_left a rfl)
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx1
      have hb' : b * p = a * q := hb
      have hpa : p ∣ a * q := ⟨b, by rw [← hb']; ring⟩
      rcases (Nat.Prime.dvd_mul hp).1 hpa with h | h
      · exact hndvd hp hp2 (hdiv _ (hA₂ ha)) h
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  -- all elements are proper divisors of `2^k p q`
  have hsub : A₀ ∪ A₁.image (· * p) ∪ A₂.image (· * q) ⊆ (2 ^ k * p * q).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · have h1 := hdiv x (hA₀ hx)
        have h2 := hle x (hA₀ hx)
        refine ⟨(h1.mul_right p).mul_right q, ?_⟩
        calc x ≤ 2 ^ k := h2
          _ < 2 ^ k * p := lt_mul_of_one_lt_right hn hp.one_lt
          _ ≤ 2 ^ k * p * q := le_mul_of_one_le_right (Nat.zero_le _) hq.one_lt.le
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        have h1 := hdiv a (hA₁ ha)
        have h2 := hle a (hA₁ ha)
        refine ⟨(mul_dvd_mul_right h1 p).mul_right q, ?_⟩
        calc a * p ≤ 2 ^ k * p := Nat.mul_le_mul_right p h2
          _ < 2 ^ k * p * q := lt_mul_of_one_lt_right (Nat.mul_pos hn hp.pos) hq.one_lt
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have h1 := hdiv a (hA₂ ha)
      have h2 := hle a (hA₂ ha)
      refine ⟨mul_dvd_mul_right (h1.mul_right p) q, ?_⟩
      calc a * q ≤ 2 ^ k * q := Nat.mul_le_mul_right q h2
        _ < 2 ^ k * q * p := lt_mul_of_one_lt_right (Nat.mul_pos hn hq.pos) hp.one_lt
        _ = 2 ^ k * p * q := by ring
  refine ⟨A₀ ∪ A₁.image (· * p) ∪ A₂.image (· * q), hsub, ?_⟩
  rw [Finset.sum_union hd012, Finset.sum_union hd01,
    Finset.sum_image (mul_left_injective₀ hp.ne_zero).injOn,
    Finset.sum_image (mul_left_injective₀ hq.ne_zero).injOn,
    ← Finset.sum_mul, ← Finset.sum_mul, hs₀, hs₁, hs₂]

/-- (c, ⇒) A set of proper divisors summing to `E < p q` yields coefficients `≤ M`.
⚠ second most fragile block: filter bookkeeping. -/
lemma coeffs_of_exists_subset {k p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hE : E < p * q)
    {t : Finset ℕ} (ht : t ⊆ (2 ^ k * p * q).properDivisors) (hsum : ∑ i ∈ t, i = E) :
    ∃ c₀ c₁ c₂, c₀ ≤ 2 ^ (k + 1) - 1 ∧ c₁ ≤ 2 ^ (k + 1) - 1 ∧ c₂ ≤ 2 ^ (k + 1) - 1 ∧
      E = c₀ + c₁ * p + c₂ * q := by
  have hσ := sum_divisors_two_pow k
  have h2k : 2 ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdvd : ∀ d ∈ t, d ∣ 2 ^ k * p * q := fun d hd => (Nat.mem_properDivisors.1 (ht hd)).1
  -- strip a prime factor that does not divide `d`
  have hcop : ∀ {r d m : ℕ}, r.Prime → ¬ r ∣ d → d ∣ m * r → d ∣ m := fun hr h hd =>
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).2 h)).dvd_of_dvd_mul_right hd
  -- split `t` by divisibility by `p`, then by `q`
  have hsplit := Finset.sum_filter_add_sum_filter_not t (fun d => p ∣ d) (fun d => d)
  have hsplitP := Finset.sum_filter_add_sum_filter_not
    (t.filter (fun d => p ∣ d)) (fun d => q ∣ d) (fun d => d)
  have hsplitN := Finset.sum_filter_add_sum_filter_not
    (t.filter (fun d => ¬ p ∣ d)) (fun d => q ∣ d) (fun d => d)
  -- block divisible by `p q`: empty, since its elements are `≥ p q > E`
  have hPQ : ∑ d ∈ (t.filter (fun d => p ∣ d)).filter (fun d => q ∣ d), d = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    exfalso
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hpd⟩, hqd⟩ := hd
    have hpqd : p * q ∣ d :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpd hqd
    have h1 : p * q ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_properDivisors (ht hdt)) hpqd
    have h2 : d ≤ ∑ i ∈ t, i := Finset.single_le_sum (fun i _ => Nat.zero_le i) hdt
    omega
  -- block `p ∣ d, q ∤ d`: `d = p * m` with `m ∣ 2^k`
  have hS₁ : ∀ d ∈ (t.filter (fun d => p ∣ d)).filter (fun d => ¬ q ∣ d),
      p ∣ d ∧ d / p ∣ 2 ^ k := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hpd⟩, hqd⟩ := hd
    refine ⟨hpd, ?_⟩
    have h1 : d ∣ 2 ^ k * p := hcop hq hqd (hdvd d hdt)
    obtain ⟨m, rfl⟩ := hpd
    rw [Nat.mul_div_cancel_left m hp.pos]
    rw [mul_comm (2 ^ k) p] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  -- block `p ∤ d, q ∣ d`: `d = q * m` with `m ∣ 2^k`
  have hS₂ : ∀ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d),
      q ∣ d ∧ d / q ∣ 2 ^ k := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hpd⟩, hqd⟩ := hd
    refine ⟨hqd, ?_⟩
    have h0 : d ∣ 2 ^ k * q * p := by rw [mul_right_comm]; exact hdvd d hdt
    have h1 : d ∣ 2 ^ k * q := hcop hp hpd h0
    obtain ⟨m, rfl⟩ := hqd
    rw [Nat.mul_div_cancel_left m hq.pos]
    rw [mul_comm (2 ^ k) q] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
  -- block `p ∤ d, q ∤ d`: `d ∣ 2^k`
  have hS₀ : ∀ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d ∣ 2 ^ k := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hpd⟩, hqd⟩ := hd
    exact hcop hp hpd (hcop hq hqd (hdvd d hdt))
  -- the coefficients and their bounds
  have hc₀ : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d
      ≤ 2 ^ (k + 1) - 1 := by
    rw [← hσ]
    exact Finset.sum_le_sum_of_subset (fun d hd => Nat.mem_divisors.2 ⟨hS₀ d hd, h2k⟩)
  have hinj : ∀ {r : ℕ} {S : Finset ℕ}, (∀ d ∈ S, r ∣ d) → Set.InjOn (fun d => d / r) S := by
    intro r S hS x hx y hy hxy
    have hxy' : x / r = y / r := hxy
    calc x = x / r * r := (Nat.div_mul_cancel (hS x hx)).symm
      _ = y / r * r := by rw [hxy']
      _ = y := Nat.div_mul_cancel (hS y hy)
  have hc₁ : ∑ d ∈ (t.filter (fun d => p ∣ d)).filter (fun d => ¬ q ∣ d), d / p
      ≤ 2 ^ (k + 1) - 1 := by
    have hI := Finset.sum_image (f := fun x => x) (hinj (fun d hd => (hS₁ d hd).1))
    rw [← hσ, ← hI]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.mem_divisors.2 ⟨(hS₁ d hd).2, h2k⟩
  have hc₂ : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q
      ≤ 2 ^ (k + 1) - 1 := by
    have hI := Finset.sum_image (f := fun x => x) (hinj (fun d hd => (hS₂ d hd).1))
    rw [← hσ, ← hI]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.mem_divisors.2 ⟨(hS₂ d hd).2, h2k⟩
  have hS₁sum : ∑ d ∈ (t.filter (fun d => p ∣ d)).filter (fun d => ¬ q ∣ d), d
      = (∑ d ∈ (t.filter (fun d => p ∣ d)).filter (fun d => ¬ q ∣ d), d / p) * p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d hd => (Nat.div_mul_cancel (hS₁ d hd).1).symm)
  have hS₂sum : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d
      = (∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d hd => (Nat.div_mul_cancel (hS₂ d hd).1).symm)
  refine ⟨_, _, _, hc₀, hc₁, hc₂, ?_⟩
  omega

/-- (c) Under abundance: `2^k p q` is pseudoperfect ↔ `E = c₀ + c₁ p + c₂ q`, `cᵢ ≤ M`. -/
lemma pseudoperfect_iff {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q)
    (hab : (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1)) < (2 ^ (k + 1) - 1) * 2 ^ (k + 1)) :
    (2 ^ k * p * q).Pseudoperfect ↔
      ∃ c₀ c₁ c₂, c₀ ≤ 2 ^ (k + 1) - 1 ∧ c₁ ≤ 2 ^ (k + 1) - 1 ∧ c₂ ≤ 2 ^ (k + 1) - 1 ∧
        (2 ^ (k + 1) - 1) * 2 ^ (k + 1) - (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1))
          = c₀ + c₁ * p + c₂ * q := by
  rw [pseudoperfect_iff_exists_sum_eq_excess
    (Nat.mul_pos (Nat.mul_pos (by positivity) hp.pos) hq.pos)
    (sum_properDivisors_eq hp hq hpq hpk hqk hab)]
  constructor
  · rintro ⟨t, ht, hs⟩
    exact coeffs_of_exists_subset hp hq hpq (excess_lt hpk hqk) ht hs
  · rintro ⟨c₀, c₁, c₂, h₀, h₁, h₂, hE⟩
    rw [hE]
    exact exists_subset_of_coeffs hp hq hpq hpk hqk h₀ h₁ h₂

/- ## 5. Main theorem -/

/-- **Characterisation.** For `1 ≤ k`, distinct primes `p, q > 2^(k+1)`, with
`M = 2^(k+1) - 1`, `u = p - M`, `v = q - M`:
`2^k p q` is primitive weird ↔ `u v < M (M+1)` and `M (M+1) - u v` is not of the form
`c₀ + c₁ p + c₂ q` with `0 ≤ cᵢ ≤ M`. -/
theorem primitiveWeird_iff {k p q : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q) :
    PrimitiveWeird (2 ^ k * p * q) ↔
      (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1)) < (2 ^ (k + 1) - 1) * 2 ^ (k + 1) ∧
      ¬ ∃ c₀ c₁ c₂, c₀ ≤ 2 ^ (k + 1) - 1 ∧ c₁ ≤ 2 ^ (k + 1) - 1 ∧ c₂ ≤ 2 ^ (k + 1) - 1 ∧
        (2 ^ (k + 1) - 1) * 2 ^ (k + 1) - (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1))
          = c₀ + c₁ * p + c₂ * q := by
  have hprim : ∀ d ∈ (2 ^ k * p * q).properDivisors, ¬ d.Weird := fun d hd hw =>
    not_abundant_of_mem_properDivisors hk hp hq hpq hpk hqk hd
      (hw : d.Abundant ∧ ¬ d.Pseudoperfect).1
  unfold PrimitiveWeird
  rw [and_iff_left hprim]
  unfold Nat.Weird
  rw [abundant_iff hp hq hpq hpk hqk]
  exact and_congr_right fun hab => not_congr (pseudoperfect_iff hp hq hpq hpk hqk hab)

end Erdos470.TwoPowPQ

namespace WeirdWindow
open Erdos470

/-- The coefficient bounds for the two prime columns follow from the excess bound. -/
theorem primitive_criterion {k p q x : ℕ} {E : ℤ} (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x+1 = 2^(k+1)) (hxp : x+1 < p)
    (he : E = (x:ℤ)*(p+q+1)-(p:ℤ)*q) :
    PrimitiveWeird (2^k*p*q) ↔
    0 < E ∧ ¬ ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ c ≤ x ∧ E = c+a*p+b*q := by
  rw [TwoPowPQ.primitiveWeird_iff hk hp hq hpq.ne (by omega) (by omega),
    ← hx, Nat.add_sub_cancel]
  let A := x*(x+1)
  let B := (p-x)*(q-x)
  have aux : E = (A:ℤ) - B := by
    dsimp [A,B]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [he]
    ring
  have cap : E < (x:ℤ)*p := by
    nlinarith [mul_le_mul_of_nonneg_right (show (x:ℤ)+1 ≤ p by omega)
      (show 0 ≤ (q:ℤ) by omega)]
  change (B < A ∧ ¬ ∃ c a b : ℕ, c ≤ x ∧ a ≤ x ∧ b ≤ x ∧ A-B = c+a*p+b*q) ↔ _
  constructor
  · rintro ⟨lt, no⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨a,b,c,ha,hb,hc,hcx,eq⟩
    have ha' : a ≤ x := by
      by_contra! hl
      nlinarith [mul_nonneg hb (Int.natCast_nonneg q),
        mul_le_mul_of_nonneg_right hl.le (Int.natCast_nonneg p)]
    have hb' : b ≤ x := by
      by_contra! hl
      nlinarith [mul_nonneg ha (Int.natCast_nonneg p),
        mul_le_mul_of_nonneg_right hl.le (Int.natCast_nonneg p),
        mul_le_mul_of_nonneg_left (show (p:ℤ) ≤ q by omega) hb]
    refine no ⟨c.toNat,a.toNat,b.toNat,by omega,by omega,by omega,?_⟩
    have hz : ((A-B:ℕ):ℤ) = (c.toNat:ℤ)+(a.toNat:ℤ)*p+(b.toNat:ℤ)*q := by
      rw [Nat.cast_sub lt.le, show (c.toNat:ℤ) = c by omega,
        show (a.toNat:ℤ) = a by omega, show (b.toNat:ℤ) = b by omega, ← aux, eq]
    exact_mod_cast hz
  · rintro ⟨gt, no⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨c,a,b,hc,_,_,eq⟩
    have hz := congrArg (fun n : ℕ => (n:ℤ)) eq
    dsimp at hz
    rw [Nat.cast_sub (by omega)] at hz
    exact no ⟨a,b,c,by omega,by omega,by omega,by omega,aux.trans hz⟩

end WeirdWindow
