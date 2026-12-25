import DelayedArithmetic
import PrimePowerLifts
import WeirdInterval

/-! Divisor subsets that miss by one, and an exact way to fill that gap. -/
namespace Delayed
open Finset
open scoped ArithmeticFunction.sigma

def Near (b : ℕ) : Prop := ∃ s ⊆ b.properDivisors, (∑ d ∈ s, d) + 1 = b

theorem near_step {b r x : ℕ} (hb : 0 < b) (hr : 1 < r) (hn : ¬ r ∣ b)
    (hx : 0 < x) (hbx : b ∣ x) (gap : Near x)
    (digit : ∃ u ⊆ b.divisors, (∑ d ∈ u, d) + 1 = r) : Near (x*r) := by
  obtain ⟨s,hs,h⟩ := gap
  obtain ⟨u,hu,e⟩ := digit
  have rp : 0 < r := by omega
  have disj : Disjoint (s.image (· * r)) u := by
    apply disjoint_left.mpr
    intro z hz hu'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact hn (dvd_trans (dvd_mul_left _ _) (Nat.mem_divisors.mp (hu hu')).1)
  refine ⟨s.image (· * r) ∪ u, ?_, ?_⟩
  · intro d hd
    rcases mem_union.mp hd with h1 | h2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h1
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hs hv)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv r,Nat.mul_lt_mul_of_pos_right lt rp⟩
    · have db := (Nat.mem_divisors.mp (hu h2)).1
      have dx := dvd_trans db hbx
      refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dx r,?_⟩
      have le := (Nat.le_of_dvd hb db).trans (Nat.le_of_dvd hx hbx)
      exact le.trans_lt (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr hx)
  · rw [sum_union disj, sum_image (by
      intro a _ d _ ad
      exact Nat.eq_of_mul_eq_mul_right rp ad), ← sum_mul, add_assoc, e]
    nlinarith

theorem near_tower {b r : ℕ} (hb : 0 < b) (hr : 1 < r) (hn : ¬ r ∣ b)
    (h : Near b) (digit : ∃ u ⊆ b.divisors, (∑ d ∈ u, d) + 1 = r) (k : ℕ) :
    Near (b*r^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact near_step hb hr hn (Nat.mul_pos hb (pow_pos (by omega) _)) (dvd_mul_right _ _) ih digit

/-- If P is itself a full divisor subset sum of x, scale by P and fill the shortfall. -/
theorem fill {P x : ℕ} (hp : 1 < P) (cop : x.Coprime P) (gap : Near x)
    (hit : ∃ u ⊆ x.divisors, (∑ d ∈ u, d) = P) : (x*P).Pseudoperfect := by
  obtain ⟨s,hs,h⟩ := gap
  obtain ⟨u,hu,e⟩ := hit
  have hx : 0 < x := by omega
  have pp : 0 < P := by omega
  have disj : Disjoint (s.image (· * P)) u := by
    apply disjoint_left.mpr
    intro z hz hu'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    have dv : P ∣ x := dvd_trans (dvd_mul_left _ _) (Nat.mem_divisors.mp (hu hu')).1
    have one := cop.symm.eq_one_of_dvd dv
    omega
  refine ⟨Nat.mul_pos hx pp,s.image (· * P) ∪ u, ?_, ?_⟩
  · intro d hd
    rcases mem_union.mp hd with h1 | h2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h1
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hs hv)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv P,Nat.mul_lt_mul_of_pos_right lt pp⟩
    · have dv := (Nat.mem_divisors.mp (hu h2)).1
      refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,?_⟩
      exact (Nat.le_of_dvd hx dv).trans_lt (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp hx)
  · rw [sum_union disj, sum_image (by
      intro a _ d _ ad
      exact Nat.eq_of_mul_eq_mul_right pp ad), ← sum_mul, e]
    nlinarith

theorem hit_repunit {b r l : ℕ} (hb : 0 < b) (hr : 1 < r) :
    ∃ u ⊆ (b*r^(l-1)).divisors, (∑ d ∈ u, d) = R r l := by
  refine ⟨(range l).image (fun i => r^i), ?_, ?_⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hil := mem_range.mp hi
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) b,
      (Nat.mul_pos hb (pow_pos (by omega) _)).ne'⟩
  · rw [sum_image]
    · rfl
    · intro i _ j _ eq
      exact (pow_right_strictMono₀ hr).injective eq

#print axioms near_tower
#print axioms fill
#print axioms hit_repunit
end Delayed
