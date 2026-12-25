import Bands

/- Gregory Fairweather, Regis University. AI-assisted formalization.
   Auxiliary results for Erdős 470(ii), not an infinitude proof. -/
namespace PrimeBands
open Erdos470 WeirdWindow

/-- The same scalar inequality works on the two reflected strips. -/
theorem slack {D K z r s w b : ℝ}
    (hr : 0 ≤ r) (hz : z ≤ s) (h : K*r < D+z)
    (hw : 0 < w) (hb : 2*b ≤ (K-1)*w) :
    2*b*r < (D+s-r)*w := by
  nlinarith only [mul_le_mul_of_nonneg_right hb hr,
    mul_lt_mul_of_pos_right (h.trans_le (add_le_add_right hz D)) hw]

/-- The strip parameters imply both strict margins, independently of primality.
A(A+2t)=2tx and B(B+2t+1)=(2t+1)x specify the two inverse endpoints. -/
theorem outer_margins {x A B K z t u v : ℝ}
    (ha : A*(A+2*t) = 2*t*x) (hb : B*(B+2*t+1) = (2*t+1)*x)
    (hu : 0 < u) (hv : 0 < v)
    (hl : 2*A ≤ (K-1)*v) (hh : 2*(B+2*t+1) ≤ (K-1)*u)
    (hz : 0 ≤ z) (hs : z ≤ u-B) (hr : z ≤ A+2*t-v)
    (hs' : K*(u-B) < B-A+z) (hr' : K*(A+2*t-v) < B-A+z) :
    4*t*x < (u+v-2*t)*v ∧ u*(u+v+2*t+2) < 2*(2*t+1)*x := by
  constructor
  · nlinarith only [ha, slack (hz.trans hr) hs hr' hv hl]
  · nlinarith only [hb, slack (hz.trans hs) hr hs' hu hh]

/-- Integral two-prime certificate. No fractional score comparison is needed. -/
theorem outer_pair {k x p q : ℕ} {u v t : ℤ}
    (hk : 1 ≤ k) (hx : x+1=2^(k+1)) (hp : p.Prime) (hq : q.Prime)
    (hu : 0 < u) (hv : 0 < v) (hxu : u+1 < x)
    (hpu : (p:ℤ) = 2*x-u) (hqv : (q:ℤ) = 2*x+v)
    (hd : v ≤ u+2*t)
    (hlo : 4*t*x < (u+v-2*t)*v)
    (hhi : u*(u+v+2*t+2) < 2*(2*t+1)*x) : PrimitiveWeird (2^k*p*q) := by
  have hi := hp.eq_two_or_odd.resolve_left (by omega)
  have hj := hq.eq_two_or_odd.resolve_left (by omega)
  let h := (u-v)/2+t
  have hh : 0 ≤ h := by unfold h; omega
  have h2 : 2*h = u-v+2*t := by unfold h; omega
  let E := (x:ℤ)+(x:ℤ)*(u-v)+u*v
  have he : E = (x:ℤ)*(p+q+1)-(p:ℤ)*q := by rw [hpu,hqv]; unfold E; ring
  have low : (x:ℤ)+h*q < E := by
    rw [hqv]; unfold E
    nlinarith only [hlo,congrArg (fun z : ℤ => z * (2*(x:ℤ)+v)) h2]
  have high : E < (h+1)*p := by
    rw [hpu]; unfold E
    nlinarith only [hhi,congrArg (fun z : ℤ => z * (2*(x:ℤ)-u)) h2]
  have hpq : p < q := by omega
  apply (primitive_criterion hk hp hq hpq hx (by omega) he).mpr
  refine ⟨by have := mul_nonneg hh (Int.natCast_nonneg q); omega,?_⟩
  rintro ⟨a,b,c,ha,hb,hc,hcx,heq⟩
  have hpq' : (p:ℤ) ≤ q := by omega
  by_cases hab : a+b ≤ h
  · nlinarith only [low,hcx,heq,mul_le_mul_of_nonneg_left hpq' ha,
      mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg q)]
  · nlinarith only [high,hc,heq,mul_le_mul_of_nonneg_left hpq' hb,
      mul_le_mul_of_nonneg_right (show h+1 ≤ a+b by omega) (Int.natCast_nonneg p)]

#print axioms slack
#print axioms outer_margins
#print axioms outer_pair
end PrimeBands

open Erdos470 WeirdWindow
theorem outer_example : PrimitiveWeird 33736064 := by
  change PrimitiveWeird (2^7*449*587)
  exact PrimeBands.outer_pair (x:=255) (u:=61) (v:=77) (t:=9)
    (k:=7) (p:=449) (q:=587) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms outer_example

/-- The two inward gaps a,b and the nearer and farther outward gaps s,r.
This inequality is symmetric after naming the side with the nearer hit first. -/
theorem PrimeBands.joined_cost {K D a b s r : ℝ} (hk : 1 ≤ K) (hd : 0 ≤ D)
    (hi : D ≤ a+b) (hm : D-b ≤ K*s) (ho : D+s ≤ K*r) :
    ((K+1)*D)^2 ≤ ((K-1)^2+K^2)*((a+s)^2+(b+r)^2) := by
  have h : (K+1)*D ≤ (K-1)*(a+s)+K*(b+r) := by
    nlinarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hk), hm, ho]
  have h0 : 0 ≤ (K+1)*D := mul_nonneg (by linarith) hd
  nlinarith only [pow_le_pow_left₀ h0 h 2, sq_nonneg (K*(a+s)-(K-1)*(b+r))]

#print axioms PrimeBands.joined_cost

namespace PrimeBands

theorem signed_slack {D K r s w b : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hc : 2*b ≤ (K-1)*w)
    (hs : 0 < D+s) (hr : K*r < D+s) : 2*b*r < (D+s-r)*w := by
  rcases le_total 0 r with h | h
  · exact slack h le_rfl hr hw hc
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
      (mul_pos (by linarith) hw)

/-- A single cone allows both inward and outward probes. -/
theorem signed_margins {x A B K t u v : ℝ}
    (ha : A*(A+2*t) = 2*t*x) (hb : B*(B+2*t+1) = (2*t+1)*x)
    (ha0 : 0 < A) (hb0 : 0 < B+2*t+1)
    (hu : 0 < u) (hv : 0 < v)
    (hl : 2*A ≤ (K-1)*v) (hh : 2*(B+2*t+1) ≤ (K-1)*u)
    (hs : 0 < B-A+(u-B)) (hr : 0 < B-A+(A+2*t-v))
    (hs' : K*(u-B) < B-A+(A+2*t-v))
    (hr' : K*(A+2*t-v) < B-A+(u-B)) :
    4*t*x < (u+v-2*t)*v ∧ u*(u+v+2*t+2) < 2*(2*t+1)*x := by
  constructor
  · nlinarith only [ha, signed_slack ha0 hv hl hs hr']
  · nlinarith only [hb, signed_slack hb0 hu hh hr hs']
end PrimeBands
#print axioms PrimeBands.signed_margins

/-- Left bands are separated. For the inverse U, c < 2a follows by
decrease of U(y)/y and t+1 ≤ 2t. -/
theorem PrimeBands.separation {a b c t x : ℝ} (ht : 1 ≤ t) (ha : 0 < a)
    (hab : a < b) (hc0 : 0 < c) (hc : c < 2*a)
    (h1 : a*(a+2*t)=2*t*x)
    (h2 : b*(b+2*t+1)=(2*t+1)*x)
    (h3 : c*(c+2*t+2)=(2*t+2)*x) : b-a < 2*(c-b) := by
  have e : (b-a)*(a+b+2*t)=(c-b)*(b+c+2*t+2) := by nlinarith
  have d : b+c+2*t+2 > 0 := by linarith
  apply lt_of_mul_lt_mul_right _ d.le
  nlinarith only [e, mul_pos (sub_pos.mpr hab)
    (show 0 < 2*(a+b+2*t)-(b+c+2*t+2) by linarith)]

#print axioms PrimeBands.separation
