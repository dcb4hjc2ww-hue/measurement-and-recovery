import Bands

/- The adaptive interval argument for Erdős 470(ii).
   Gregory Fairweather, Regis University, with AI assistance. See NOTICE. -/
namespace PrimeBands
open Erdos470

/-- If no two scores occur in strict descending order, a single threshold
separates the scores in the open band. Either list can be empty. -/
theorem separator (P Q : Finset ℝ) {t a : ℝ} (hta : t ≤ a)
    (miss : ¬ ∃ f ∈ P, ∃ g ∈ Q, t < g ∧ g < f ∧ f < a) :
    ∃ c, t ≤ c ∧ c ≤ a ∧ (∀ f ∈ P, f < a → f ≤ c) ∧
      (∀ g ∈ Q, t < g → c ≤ g) := by
  classical
  let S := insert t (P.filter (· < a))
  have ht : t ∈ S := Finset.mem_insert_self _ _
  let h : S.Nonempty := ⟨t,ht⟩
  refine ⟨S.max' h, Finset.le_max' S t ht, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (S.max'_mem h) with e | m
    · exact e.le.trans hta
    · exact (Finset.mem_filter.mp m).2.le
  · intro f hf hfa
    exact Finset.le_max' S f (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf,hfa⟩))
  · intro g hg htg
    rcases Finset.mem_insert.mp (S.max'_mem h) with e | m
    · exact e.le.trans htg.le
    · obtain ⟨hp,ha⟩ := Finset.mem_filter.mp m
      exact le_of_not_gt fun hgf => miss ⟨_,hp,g,hg,htg,hgf,ha⟩

/-- A common lower slope for H(z) = sqrt(z² + 2xz), valid down to zero. -/
theorem secant {x a t r : ℝ} (hx : 0 < x) (ha : 0 < a)
    (ht : 0 ≤ t) (htr : t ≤ r) (hra : r ≤ a) :
    (r-t)*((x+a)/Real.sqrt (a^2+2*x*a)) ≤
      Real.sqrt (r^2+2*x*r) - Real.sqrt (t^2+2*x*t) := by
  let H := fun z : ℝ => Real.sqrt (z^2+2*x*z)
  have hs (z : ℝ) (hz : 0 ≤ z) : H z ^ 2 = z^2+2*x*z :=
    Real.sq_sqrt (by positivity)
  have hA : 0 < H a := by unfold H; positivity
  have bound (z : ℝ) (hz : 0 ≤ z) (hza : z ≤ a) : H z * (x+a) ≤ (x+z) * H a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hs z hz, hs a ha.le]
    nlinarith only [show 0 ≤ x^2*(a-z)*(a+z+2*x) by
      have : 0 ≤ a-z := sub_nonneg.mpr hza
      positivity]
  change (r-t)*((x+a)/H a) ≤ H r - H t
  rw [← mul_div_assoc, div_le_iff₀ hA]
  rcases htr.eq_or_lt with e | h
  · simp [e]
  have hr := ht.trans_lt h
  have hR : 0 < H r := by unfold H; positivity
  have hT : 0 ≤ H t := Real.sqrt_nonneg _
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hR hT)
  have b := mul_le_mul_of_nonneg_left (add_le_add (bound r hr.le hra)
    (bound t ht (h.le.trans hra))) (sub_nonneg.mpr h.le)
  nlinarith only [b, congrArg (fun z : ℝ => z*H a) (hs r hr.le),
    congrArg (fun z : ℝ => z*H a) (hs t ht)]

/-- Sharp for the two linear lower bounds on the empty lengths. -/
theorem two_sides {C L R r s : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r+s = 1/2) (hl : (C-1)*r ≤ L) (hu : (C+1)*s ≤ R) :
    (C^2-1)^2 ≤ 8*(C^2+1)*(L^2+R^2) := by
  have lower := add_le_add
    (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hC) hr) hl 2)
    (pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ C+1) hs) hu 2)
  have e : 8*(C^2+1)*(((C-1)*r)^2+((C+1)*s)^2) =
      4*(C^2-1)^2*(r+s)^2 + 4*((C-1)^2*r-(C+1)^2*s)^2 := by ring
  rw [h] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 8*(C^2+1)))
  rw [e]
  nlinarith only [sq_nonneg ((C-1)^2*r-(C+1)^2*s)]

/-- A linear lower estimate with the optimal constant for this slope bound. -/
theorem cost {x a C L R : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hc : (a^2+2*x*a)*(C^2-1)=x^2)
    (h : (C^2-1)^2 ≤ 8*(C^2+1)*(L^2+R^2)) :
    2*x < a*(32*(L^2+R^2)+9) := by
  have d : 2*x-a < 4*a*(C^2-1) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ a+2*x)
    nlinarith only [hc, sq_pos_of_pos ha]
  have w : C^2-3 < 8*(L^2+R^2) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ C^2+1)
    nlinarith only [h]
  nlinarith only [d, mul_lt_mul_of_pos_left w ha]

/-- Local cost for an arbitrary separator, with no unspecified slope. -/
theorem local_cost {x a t c : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (ha : a = t+1/2) (h₁ : t ≤ c) (h₂ : c ≤ a) :
    let H := fun z : ℝ => Real.sqrt (z^2+2*x*z)
    let L := (H a-a)-(H c-c)
    let R := (H c+c)-(H t+t)
    2*x < a*(32*(L^2+R^2)+9) := by
  let H := fun z : ℝ => Real.sqrt (z^2+2*x*z)
  let C := (x+a)/H a
  have hap : 0 < a := by linarith
  have hA : 0 < H a := by unfold H; positivity
  have hsq : H a ^ 2 = a^2+2*x*a := Real.sq_sqrt (by positivity)
  have hC : 1 ≤ C := by
    unfold C
    rw [le_div_iff₀ hA, one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsq, sq_nonneg x]
  have hc : (a^2+2*x*a)*(C^2-1)=x^2 := by
    unfold C
    rw [← hsq, div_pow, mul_sub, mul_div_cancel₀ _ (ne_of_gt (pow_pos hA 2))]
    linarith
  refine cost hx hap hc (two_sides (r:=a-c) (s:=c-t) hC
    (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁) (by linarith) ?_ ?_)
  · have e : (a-c)*C ≤ H a-H c := secant hx hap (ht.trans h₁) h₂ le_rfl
    change (C-1)*(a-c) ≤ (H a-a)-(H c-c)
    linarith
  · have e : (c-t)*C ≤ H c-H t := secant hx hap ht h₁ h₂
    change (C+1)*(c-t) ≤ (H c+c)-(H t+t)
    linarith

/-- A match which the fixed quarter rule misses. -/
theorem test63 : PrimitiveWeird 519712 := by
  change PrimitiveWeird (2^5 * 109 * 149)
  exact matched (x:=63) (u:=17) (v:=23) (t:=3)
    (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


/-- Equal offsets already work below the half-band edge. -/
theorem equal_offsets {k x p q : ℕ} {u : ℤ}
    (hk : 1 ≤ k) (hx : x+1=2^(k+1)) (hp : p.Prime) (hq : q.Prime)
    (hu : 0 < u) (hxu : u+1 < x)
    (hpu : (p:ℤ) = 2*x-u) (hqv : (q:ℤ) = 2*x+u) (h : u^2 < (x:ℤ)-u) :
    PrimitiveWeird (2^k*p*q) := by
  refine matched (t:=0) hk hx hp hq hu hu hxu hpu hqv ?_ ?_ ?_
  · simpa using sq_pos_of_pos hu
  · nlinarith only [show 0 < u^2*u by positivity]
  · simpa using h

theorem test127 : PrimitiveWeird (2^6*251*257) :=
  equal_offsets (x:=127) (u:=3) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The precise remaining existence condition for this route.
The integer t is chosen separately for each pair, without a quarter split. -/
theorem infinite_of_ordered
    (H : ∀ K : ℕ, ∃ (k x p q : ℕ) (u v t : ℤ), K ≤ k ∧ 1 ≤ k ∧
      x+1=2^(k+1) ∧ p.Prime ∧ q.Prime ∧ 0 < u ∧ 0 < v ∧ u+1 < x ∧
      (p:ℤ) = 2*x-u ∧ (q:ℤ) = 2*x+v ∧ 2*t*(x+v) < v^2 ∧
      v^2*(x-u) < u^2*(x+v) ∧ u^2 < (2*t+1)*(x-u)) :
    Set.Infinite {n | PrimitiveWeird n} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨n,hn⟩
  obtain ⟨k,x,p,q,u,v,t,hnk,hk,hx,hp,hq,hu,hv,hxu,hpu,hqv,hl,ho,hh⟩ := H n
  have hm : 2^k*p*q ≤ n := hn (matched hk hx hp hq hu hv hxu hpu hqv hl ho hh)
  have h₁ := Nat.le_mul_of_pos_right (2^k) hp.pos
  have h₂ := Nat.le_mul_of_pos_right (2^k*p) hq.pos
  have h₃ : k < 2^k := Nat.lt_two_pow_self
  omega

/-- Empty intervals may share a prime gap. Their lengths add before squaring. -/
theorem packing {ι γ : Type*} [DecidableEq γ] {S : Finset ι} {J : Finset γ}
    (L R : ι → ℝ) (g : γ → ℝ) (l r : ι → γ)
    (hL : ∀ i ∈ S, 0 ≤ L i) (hR : ∀ i ∈ S, 0 ≤ R i)
    (hl : ∀ i ∈ S, l i ∈ J) (hr : ∀ i ∈ S, r i ∈ J)
    (fit : ∀ j ∈ J, (∑ i ∈ S.filter (fun i => l i = j), L i) +
        (∑ i ∈ S.filter (fun i => r i = j), R i) ≤ g j) :
    ∑ i ∈ S, (L i ^ 2 + R i ^ 2) ≤ ∑ j ∈ J, g j ^ 2 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to hl,
    ← Finset.sum_fiberwise_of_maps_to hr, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have p : ∀ i ∈ S.filter (fun i => l i = j), 0 ≤ L i :=
    fun i hi => hL i (Finset.mem_filter.mp hi).1
  have q : ∀ i ∈ S.filter (fun i => r i = j), 0 ≤ R i :=
    fun i hi => hR i (Finset.mem_filter.mp hi).1
  have a := Finset.sum_nonneg p
  have b := Finset.sum_nonneg q
  apply le_trans (add_le_add (Finset.sum_sq_le_sq_sum_of_nonneg p)
    (Finset.sum_sq_le_sq_sum_of_nonneg q))
  apply le_trans _ (pow_le_pow_left₀ (add_nonneg a b) (fit j hj) 2)
  nlinarith only [mul_nonneg a b]

/-- The finite cost bound, given nonnegative lengths and a capacity certificate
for the gaps carrying them. The geometric construction of the certificate
for ordinary primes is explained in Adaptive.md. -/
theorem gap_budget {ι γ : Type*} [DecidableEq γ] {S : Finset ι} {J : Finset γ}
    (hne : S.Nonempty) {x : ℝ} (hx : 0 < x) (t c : ι → ℝ)
    (ht : ∀ i ∈ S, 0 ≤ t i)
    (hc : ∀ i ∈ S, t i ≤ c i ∧ c i ≤ t i + 1/2)
    (g : γ → ℝ) (l r : ι → γ)
    (hl : ∀ i ∈ S, l i ∈ J) (hr : ∀ i ∈ S, r i ∈ J) :
    let H := fun z : ℝ => Real.sqrt (z^2+2*x*z)
    let L := fun i => (H (t i+1/2)-(t i+1/2))-(H (c i)-c i)
    let R := fun i => (H (c i)+c i)-(H (t i)+t i)
    (∀ i ∈ S, 0 ≤ L i) → (∀ i ∈ S, 0 ≤ R i) →
    (∀ j ∈ J, (∑ i ∈ S.filter (fun i => l i = j), L i) +
        (∑ i ∈ S.filter (fun i => r i = j), R i) ≤ g j) →
    ∑ i ∈ S, (x/(16*(t i+1/2)) - 9/32) < ∑ j ∈ J, g j ^ 2 := by
  intro H L R hL hR fit
  refine lt_of_lt_of_le ?_ (packing L R g l r hL hR hl hr fit)
  refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
  have h : 2*x < (t i+1/2)*(32*(L i^2+R i^2)+9) :=
    local_cost hx (ht i hi) rfl (hc i hi).1 (hc i hi).2
  have hti := ht i hi
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  nlinarith only [h]

/-- Two empty intervals per miss fit into at most twice as many distinct gaps.
The input is a capacity certificate for the occupied gaps, without a
disjointness assumption on the assigned gap indices. -/
theorem gap_coverage {ι γ : Type*} [DecidableEq γ] (S : Finset ι)
    (x : ℝ) (t c : ι → ℝ) (hc : ∀ i ∈ S, t i ≤ c i)
    (g : γ → ℝ) (l r : ι → γ) :
    let J := S.image l ∪ S.image r
    let H := fun z : ℝ => Real.sqrt (z^2+2*x*z)
    let L := fun i => (H (t i+1/2)-(t i+1/2))-(H (c i)-c i)
    let R := fun i => (H (c i)+c i)-(H (t i)+t i)
    (∀ j ∈ J, (∑ i ∈ S.filter (fun i => l i = j), L i) +
        (∑ i ∈ S.filter (fun i => r i = j), R i) ≤ g j) →
    J.card ≤ 2*S.card ∧
    ∑ i ∈ S, (H (t i+1/2)-H (t i)-1/2) ≤ ∑ j ∈ J, g j := by
  intro J H L R fit
  constructor
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      Finset.card_image_le)
  have hl : ∀ i ∈ S, l i ∈ J := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem l hi)
  have hr : ∀ i ∈ S, r i ∈ J := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem r hi)
  calc
    _ ≤ ∑ i ∈ S, (L i + R i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp only [L,R]
      linarith only [hc i hi]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to hl,
        ← Finset.sum_fiberwise_of_maps_to hr, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fit

#print axioms gap_coverage

#print axioms packing
#print axioms gap_budget

#print axioms equal_offsets
#print axioms test127
#print axioms infinite_of_ordered
#print axioms separator
#print axioms local_cost
#print axioms test63
end PrimeBands
