import Solution

/- Independent prime intervals for Erdős 470(ii).
   Gregory Fairweather, Regis University, with AI assistance. See NOTICE. -/

namespace PrimeBands
open Erdos470 WeirdWindow

/-- A lower prime and an upper prime whose two scores lie in the
same half of a unit interval, in decreasing order, give a primitive
weird number. The conditions use doubled scores and no division. -/
theorem matched {k x p q : ℕ} {u v t : ℤ}
    (hk : 1 ≤ k) (hx : x+1=2^(k+1)) (hp : p.Prime) (hq : q.Prime)
    (hu : 0 < u) (hv : 0 < v) (hxu : u+1 < x)
    (hpu : (p:ℤ) = 2*x-u) (hqv : (q:ℤ) = 2*x+v)
    (hlo : 2*t*(x+v) < v^2)
    (horder : v^2*(x-u) < u^2*(x+v))
    (hhi : u^2 < (2*t+1)*(x-u)) : PrimitiveWeird (2^k*p*q) := by
  have hprod : 0 < (u+v)*((x:ℤ)*(u-v)+u*v) := by nlinarith only [horder]
  have hpos := pos_of_mul_pos_right hprod (by omega)
  have hd : v-u ≤ 2*t := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ v-u by omega)
      (show 0 ≤ (x:ℤ)-u by omega)
    nlinarith only [hpos,hhi,h']
  have hi := hp.eq_two_or_odd.resolve_left (by omega)
  have hj := hq.eq_two_or_odd.resolve_left (by omega)
  let h := (u-v)/2+t
  have hh : 0 ≤ h := by unfold h; omega
  have h2 : 2*h = u-v+2*t := by unfold h; omega
  let E := (x:ℤ)+(x:ℤ)*(u-v)+u*v
  have he : E = (x:ℤ)*(p+q+1)-(p:ℤ)*q := by rw [hpu,hqv]; unfold E; ring
  have low : (x:ℤ)+h*q < E := by
    rw [hqv]
    unfold E
    nlinarith only [hlo,mul_nonneg hh hv.le,congrArg (fun z : ℤ => z * ((x:ℤ)+v)) h2]
  have high : E < (h+1)*p := by
    rw [hpu]
    unfold E
    nlinarith only [hhi,mul_nonneg hh hu.le,congrArg (fun z : ℤ => z * ((x:ℤ)-u)) h2]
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

/-- Each predicate inspects just one side of the center 2x. -/
def Left (x : ℕ) (t : ℤ) : Prop :=
  ∃ (p : ℕ) (u : ℤ), p.Prime ∧ 0 < u ∧ u+1 < x ∧ (p:ℤ) = 2*x-u ∧
    (4*t+1)*(x-u) < 2*u^2 ∧ u^2 < (2*t+1)*(x-u)

def Right (x : ℕ) (t : ℤ) : Prop :=
  ∃ (q : ℕ) (v : ℤ), q.Prime ∧ 0 < v ∧ (q:ℤ) = 2*x+v ∧
    2*t*(x+v) < v^2 ∧ 2*v^2 < (4*t+1)*(x+v)

theorem split {k x : ℕ} {t : ℤ}
    (hk : 1 ≤ k) (hx : x+1=2^(k+1)) (l : Left x t) (r : Right x t) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ PrimitiveWeird (2^k*p*q) := by
  obtain ⟨p,u,hp,hu,hxu,hpu,hl,hhi⟩ := l
  obtain ⟨q,v,hq,hv,hqv,hlo,hr⟩ := r
  refine ⟨p,q,hp,hq,matched hk hx hp hq hu hv hxu hpu hqv hlo ?_ hhi⟩
  nlinarith only [mul_lt_mul_of_pos_right hl (show 0 < (x:ℤ)+v by omega),
    mul_lt_mul_of_pos_right hr (show 0 < (x:ℤ)-u by omega)]

/-- A sufficient unproved prime-distribution hypothesis. -/
theorem infinite_if
    (H : ∀ K : ℕ, ∃ (k x : ℕ) (t : ℤ), K ≤ k ∧ 1 ≤ k ∧
      x+1=2^(k+1) ∧ Left x t ∧ Right x t) :
    Set.Infinite {n | PrimitiveWeird n} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨n,hn⟩
  obtain ⟨k,x,t,hnk,hk,hx,l,r⟩ := H n
  obtain ⟨p,q,hp,hq,hw⟩ := split hk hx l r
  have hm : 2^k*p*q ≤ n := hn hw
  have h₁ := Nat.le_mul_of_pos_right (2^k) hp.pos
  have h₂ := Nat.le_mul_of_pos_right (2^k*p) hq.pos
  have h₃ : k < 2^k := Nat.lt_two_pow_self
  omega

#print axioms matched
#print axioms split
#print axioms infinite_if
/-- An overlap certificate can be checked with just two separate counts.
No statistical independence of the prime tests is assumed. -/
theorem coverage {x : ℕ} {S L R : Finset ℤ} (hl : L ⊆ S) (hr : R ⊆ S)
    (hleft : ∀ t ∈ L, Left x t) (hright : ∀ t ∈ R, Right x t)
    (hs : S.card < L.card + R.card) : ∃ t, Left x t ∧ Right x t := by
  have hcard := Finset.card_le_card (Finset.union_subset hl hr)
  have hi : 0 < (L ∩ R).card := by
    have := Finset.card_union_add_card_inter L R
    omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hi
  exact ⟨t,hleft t (Finset.mem_inter.mp ht).1,hright t (Finset.mem_inter.mp ht).2⟩

theorem infinite_of_coverage
    (H : ∀ K : ℕ, ∃ (k x : ℕ) (S L R : Finset ℤ),
      K ≤ k ∧ 1 ≤ k ∧ x+1=2^(k+1) ∧ L ⊆ S ∧ R ⊆ S ∧
      (∀ t ∈ L, Left x t) ∧ (∀ t ∈ R, Right x t) ∧ S.card < L.card+R.card) :
    Set.Infinite {n | PrimitiveWeird n} := by
  apply infinite_if
  intro K
  obtain ⟨k,x,S,L,R,hK,hk,hx,hL,hR,hl,hr,hs⟩ := H K
  obtain ⟨t,l,r⟩ := coverage hL hR hl hr hs
  exact ⟨k,x,t,hK,hk,hx,l,r⟩

/-- A nonzero row certificate from the largest exponent in the test file. -/
theorem example25 : PrimitiveWeird 604499717087532853231616 := by
  change PrimitiveWeird (2^25 * 133177103 * 135274721)
  exact matched (x:=67108863) (u:=1040623) (v:=1056995) (t:=8195)
    (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms coverage
#print axioms infinite_of_coverage
#print axioms example25
end PrimeBands
