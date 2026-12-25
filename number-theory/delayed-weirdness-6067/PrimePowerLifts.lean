import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.ByContra

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

open Finset

namespace PrimePowerLifts

/-- A representation as distinct proper divisors scales to every positive multiple. -/
theorem lift_representation {m t : ℕ} (hm : m.Pseudoperfect) (ht : 0 < t) :
    (m*t).Pseudoperfect := by
  obtain ⟨hmpos,s,hs,he⟩ := hm
  refine ⟨Nat.mul_pos hmpos ht,s.image (· * t),?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hs hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hdv t,Nat.mul_lt_mul_of_pos_right hlt ht⟩
  · rw [sum_image, ← he, sum_mul]
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right ht h

/-- A divisor subset with positive sum divisible by p is necessary to carry to
the next power of p. Its absence lets us divide the entire representation by p. -/
theorem descend {m p k : ℕ} (hm : 0 < m) (hp : p.Prime)
    (noCarry : ∀ s ⊆ m.divisors, p ∣ ∑ d ∈ s,d → ∑ d ∈ s,d = 0)
    (h : (m*p^(k+1)).Pseudoperfect) : (m*p^k).Pseudoperfect := by
  let N := m*p^k
  have hN : 0<N := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [pow_succ, ← mul_assoc] at h
  change (N*p).Pseudoperfect at h
  obtain ⟨_,s,hs,he⟩ := h
  let lo := s.filter (fun d => ¬ p ∣ d)
  let hi := s.filter (fun d => p ∣ d)
  have hlo : lo ⊆ m.divisors := by
    intro d hd
    obtain ⟨hd,hn⟩ := mem_filter.mp hd
    have hdiv := (Nat.mem_properDivisors.mp (hs hd)).1
    change d ∣ m*p^k*p at hdiv
    rw [mul_assoc, ← pow_succ] at hdiv
    have cop := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right (k+1)
    exact Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right hdiv,hm.ne'⟩
  have split : (∑ d ∈ hi,d) + (∑ d ∈ lo,d) = N*p :=
    (sum_filter_add_sum_filter_not s (fun d => p∣d) id).trans he
  have hhi : p ∣ ∑ d ∈ hi,d := Finset.dvd_sum (fun d hd => (mem_filter.mp hd).2)
  have hlz := noCarry lo hlo ((Nat.dvd_add_right hhi).mp (split ▸ dvd_mul_left p N))
  have all : ∀ d ∈ s, p ∣ d := by
    intro d hd
    by_contra hn
    have hit : d ∈ lo := mem_filter.mpr ⟨hd,hn⟩
    have le : d ≤ ∑ x ∈ lo,x := single_le_sum (fun x _ => Nat.zero_le x) hit
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (hs hd)).1 (Nat.mul_pos hN hp.pos)
    omega
  have recov (d : ℕ) (hd : d ∈ s) : d / p * p = d := Nat.div_mul_cancel (all d hd)
  refine ⟨hN,s.image (· / p),?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hs hd)
    rw [← recov d hd] at dvd lt
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos dvd,
      (Nat.mul_lt_mul_right hp.pos).mp lt⟩
  · rw [sum_image]
    · apply Nat.eq_of_mul_eq_mul_right hp.pos
      rw [sum_mul,← he]
      exact sum_congr rfl (fun d hd => recov d hd)
    · intro a ha b hb eq
      simpa only [recov a ha, recov b hb] using congrArg (· * p) eq

/-- A carry-free prime preserves weirdness for every exponent, uniformly. -/
theorem weird_all_powers {m p : ℕ} (hw : m.Weird) (hp : p.Prime)
    (noCarry : ∀ s ⊆ m.divisors, p ∣ ∑ d ∈ s,d → ∑ d ∈ s,d = 0)
    (k : ℕ) : (m*p^k).Weird := by
  have hm : m ≠ 0 := by intro h; subst m; exact Nat.not_abundant_zero hw.1
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    refine ⟨hw.1.of_dvd (dvd_mul_right m _) (Nat.mul_ne_zero hm (pow_ne_zero _ hp.ne_zero)),?_⟩
    exact fun h => ih.2 (descend (Nat.pos_of_ne_zero hm) hp noCarry h)

theorem large_prime_powers {m p : ℕ} (hw : m.Weird) (hp : p.Prime)
    (hlarge : (∑ d ∈ m.divisors,d) < p) (k : ℕ) : (m*p^k).Weird := by
  apply weird_all_powers hw hp _ k
  intro s hs hd
  have hlt := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)) hlarge
  by_contra hn
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

/-- Exhaustive subset-sum decision with a natural-number target. -/
private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private theorem reachable_of_subset {ds : List ℕ} {s : Finset ℕ}
    (h : s ⊆ ds.toFinset) : reachable ds (∑ i ∈ s,i) = true := by
  induction ds generalizing s with
  | nil =>
    have he : s=∅ := Finset.subset_empty.mp (by simpa using h)
    simp [he,reachable]
  | cons d ds ih =>
    by_cases hd : d ∈ s
    · have hsub : s.erase d ⊆ ds.toFinset := by
        intro x hx
        have ⟨hne,hxs⟩ := mem_erase.mp hx
        simpa [hne] using h hxs
      have e := sum_erase_add s id hd
      simp only [id_eq] at e
      have le : d ≤ ∑ i ∈ s,i := by omega
      have sub : (∑ i ∈ s,i)-d = ∑ i ∈ s.erase d,i := by omega
      simp [reachable,le,sub,ih hsub]
    · have hsub : s ⊆ ds.toFinset := by
        intro x hx
        have hne : x≠d := fun he => hd (he ▸ hx)
        simpa [hne] using h hx
      simp [reachable,ih hsub]

def divisors4030 : List ℕ := [4030,2015,806,403,310,155,130,65,62,31,26,13,10,5,2,1]

set_option maxRecDepth 100000 in
theorem divisors4030_ok : (4030:ℕ).divisors = divisors4030.toFinset := by decide +kernel

/-- Both primes are strictly below the divisor sum 8064. -/
theorem exceptional_4030 {p : ℕ} (choice : p=6067 ∨ p=8011) (k : ℕ) :
    (4030*p^k).Weird := by
  have hp : p.Prime := by rcases choice with rfl|rfl <;> decide +kernel
  have hw : (4030:ℕ).Weird := by
    constructor
    · rw [Nat.abundant_iff_sum_divisors,divisors4030_ok]
      decide
    · rintro ⟨_,s,hs,he⟩
      let ds := divisors4030.tail
      have proper : (4030:ℕ).properDivisors = ds.toFinset := by decide +kernel
      have impossible : reachable ds 4030 = false := by decide +kernel
      have hit := reachable_of_subset (proper ▸ hs)
      rw [he,impossible] at hit
      contradiction
  apply weird_all_powers hw hp _ k
  intro s hs hd
  rw [divisors4030_ok] at hs
  have cap : (∑ d ∈ s,d) ≤ 8064 := le_trans (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)) (by decide)
  have he : (∑ d ∈ s,d) = 0 ∨ (∑ d ∈ s,d) = p := by
    obtain ⟨z,hz⟩ := hd
    rcases choice with rfl|rfl <;> omega
  rcases he with h0|he
  · exact h0
  have hit := reachable_of_subset hs
  rw [he] at hit
  have impossible : reachable divisors4030 p = false := by
    rcases choice with rfl|rfl <;> decide +kernel
  simp [impossible] at hit

#print axioms weird_all_powers
#print axioms exceptional_4030

end PrimePowerLifts
