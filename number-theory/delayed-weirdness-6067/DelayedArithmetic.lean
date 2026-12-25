import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A multiplier with small relative proper-divisor sum.
The length is prime, but the multiplier itself need not be. -/
namespace Delayed
open Finset
open scoped ArithmeticFunction.sigma
def R (r l : ℕ) := ∑ i ∈ range l, r^i

theorem R_pos {r l : ℕ} (hl : 0 < l) : 0 < R r l := by
  cases l with
  | zero => omega
  | succ n => unfold R; rw [geom_sum_succ]; omega

theorem R_lt {r : ℕ} (hr : 1 < r) (l : ℕ) : R r l < r^l := by
  induction l with
  | zero => simp [R]
  | succ l ih =>
    rw [pow_succ']
    have h := Nat.mul_le_mul_left r (Nat.succ_le_of_lt ih)
    unfold R at *
    rw [geom_sum_succ]
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at h
    omega

theorem big_prime {r l q : ℕ} (hr : 1 < r) (hl : l.Prime) (hlr : r < l)
    (hq : q.Prime) (hd : q ∣ R r l) : l < q := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  let _ : Fact (Nat.Prime l) := ⟨hl⟩
  have e : ∑ i ∈ range l, (r : ZMod q)^i = 0 := by
    simpa only [R, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have pow : (r : ZMod q)^l = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, e, zero_mul]
  have ne : (r : ZMod q) ≠ 1 := by
    intro eq
    have lz : (l : ZMod q) = 0 := by simpa [eq] using e
    have he : q = l := ((Nat.dvd_prime hl).mp ((ZMod.natCast_eq_zero_iff _ _).mp lz)).resolve_left hq.ne_one
    have rz : ((r - 1 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_sub (by omega), eq, Nat.cast_one, sub_self]
    have le := Nat.le_of_dvd (show 0 < r-1 by omega) ((ZMod.natCast_eq_zero_iff _ _).mp rz)
    omega
  have nz : (r : ZMod q) ≠ 0 := fun hz => by
    rw [hz, zero_pow hl.ne_zero] at pow
    exact zero_ne_one pow
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [orderOf_eq_prime pow ne] at dv
  have one := hq.one_lt
  have le := Nat.le_of_dvd (show 0 < q-1 by omega) dv
  omega

/-- Charge each proper divisor d to some q*d, where q is prime and q*d divides N. -/
theorem charge {N l : ℕ} (hn : 0 < N) (big : ∀ q ∈ N.primeFactors, l ≤ q) :
    l * (σ 1 N - N) ≤ N.primeFactors.card * σ 1 N := by
  let f (d q : ℕ) := if d*q ∣ N then d*q else 0
  have row (d : ℕ) (hd : d ∈ N.properDivisors) :
      l*d ≤ ∑ q ∈ N.primeFactors, f d q := by
    obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨q,hq,hqn,hdq⟩ := Nat.exists_prime_and_dvd_and_dvd_div hdv hlt.ne
    have mem := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩
    have dv : d*q ∣ N := by
      have a := Nat.mul_dvd_mul_right hdq q
      rwa [Nat.div_mul_cancel hqn] at a
    refine le_trans ?_ (single_le_sum (f := f d) (fun _ _ => Nat.zero_le _) mem)
    unfold f
    rw [ite_eq_left_iff.mpr (fun h => (h dv).elim), mul_comm d q]
    exact Nat.mul_le_mul_right _ (big _ mem)
  have col (q : ℕ) (hq : q ∈ N.primeFactors) :
      (∑ d ∈ N.properDivisors, f d q) ≤ σ 1 N := by
    let E := N.properDivisors.filter fun d => d*q ∣ N
    have sub : E.image (· * q) ⊆ N.divisors := by
      intro z hz
      obtain ⟨d,he,rfl⟩ := mem_image.mp hz
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,hn.ne'⟩
    have h := sum_le_sum_of_subset (f := fun d : ℕ => d) sub
    rw [sum_image (by
      intro a _ b _ hh
      exact Nat.eq_of_mul_eq_mul_right (Nat.mem_primeFactors.mp hq).1.pos hh)] at h
    unfold E at h
    rw [sum_filter] at h
    rw [ArithmeticFunction.sigma_one_apply]
    exact h
  calc
    _ = ∑ d ∈ N.properDivisors, l*d := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
        Nat.add_sub_cancel, mul_sum]
    _ ≤ ∑ d ∈ N.properDivisors, ∑ q ∈ N.primeFactors, f d q := sum_le_sum row
    _ = ∑ q ∈ N.primeFactors, ∑ d ∈ N.properDivisors, f d q := sum_comm
    _ ≤ ∑ _ ∈ N.primeFactors, σ 1 N := sum_le_sum col
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem light {r l S : ℕ} (hr : 1 < r) (hl : l.Prime) (hlr : r < l)
    (hg : r^(S+1) < l) : S * (σ 1 (R r l) - R r l) < R r l := by
  let N := R r l
  let h := N.primeFactors.card
  have hn : 0 < N := R_pos hl.pos
  have big (q : ℕ) (hq : q ∈ N.primeFactors) : l ≤ q := by
    obtain ⟨p,d,_⟩ := Nat.mem_primeFactors.mp hq
    exact (big_prime hr hl hlr p d).le
  have small : (S+1)*h < l := by
    have h1 : r^((S+1)*h) < r^l := calc
      _ = ∏ _ ∈ N.primeFactors, r^(S+1) := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod fun q hq => hg.le.trans (big q hq)
      _ ≤ N := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)
      _ < _ := R_lt hr _
    exact (pow_lt_pow_iff_right₀ hr).mp h1
  have ub : l * (σ 1 N - N) ≤ h * σ 1 N := charge hn big
  have ns : N ≤ σ 1 N := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have sa : 0 < σ 1 N := by omega
  have t := Nat.mul_lt_mul_of_pos_right small sa
  have step : l*((S+1)*(σ 1 N-N)) < l * σ 1 N := calc
    _ = (S+1)*(l*(σ 1 N-N)) := by ring
    _ ≤ (S+1)*(h*σ 1 N) := Nat.mul_le_mul_left _ ub
    _ < _ := by rw [← mul_assoc]; exact t
  have u := (Nat.mul_lt_mul_left hl.pos).mp step
  rw [add_mul, one_mul] at u
  change S * (σ 1 N - N) < N
  omega

#print axioms big_prime
#print axioms charge
#print axioms light
end Delayed
