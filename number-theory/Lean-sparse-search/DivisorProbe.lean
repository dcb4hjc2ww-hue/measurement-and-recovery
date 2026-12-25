import OddProbe
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Exact search on a divisibility chain

Gregory Fairweather · Regis University · AI-assisted formalization.

A test chooses a fresh multiplier v whose prime factors exceed a fixed cutoff.
It reports whether all products of the input, v and one element of a finite
window are nonabundant. The input stays fixed across tests.

* `DivisorWindow.separate_multiple` realizes every necessary threshold.
* `DivisorWindow.exact_batch_capacity` treats prescribed batch sizes.
* `DivisorWindow.search_iff` gives the exact criterion with a worst-case budget.
* `DivisorWindow.searchable_correct` certifies the executable decision procedure.
* `DivisorWindow.thirty_two` specializes the sharp bound to 32 powers of two.
* `DivisorWindow.restricted_iff` allows arbitrary multiplier restrictions containing 1.
* `DivisorWindow.bounded_binary` joins the test budget and the odd multiplier cap.
* `DivisorWindow.thirty_two_bounded` certifies the exact 32-input cap by Lucas–Lehmer.
* `DivisorWindow.sparse_search` applies to any selected exponents, including gaps.

The unrestricted theorem counts tests only. The final results also charge for size.
-/

/-! ## Diminishing gains in abundancy -/

namespace DivisorWindow
open Nat Finset

/-- Sum of positive divisors. -/
def sigmaSum (n : ℕ) := ∑ d ∈ n.divisors, d

theorem sigmaSum_pos {n : ℕ} (hn : 0 < n) : 0 < sigmaSum n :=
  hn.trans_le (Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩))

private def geom (p e : ℕ) := ∑ i ∈ range (e + 1), p^i

private lemma peel {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ u : ℕ, 0 < u ∧ sigmaSum n = geom p (n.factorization p) * u ∧
      sigmaSum (n*p) = p * sigmaSum n + u := by
  obtain ⟨m, h, cm⟩ : ∃ m : ℕ, n = p^(n.factorization p)*m ∧ p.Coprime m :=
    ⟨_, (ordProj_mul_ordCompl_eq_self n p).symm, coprime_ordCompl hp hn.ne'⟩
  generalize n.factorization p = e at h ⊢
  subst n
  refine ⟨sigmaSum m, sigmaSum_pos (Nat.pos_of_mul_pos_left hn), ?_, ?_⟩
  · unfold sigmaSum geom
    rw [(cm.pow_left e).sum_divisors_mul, sum_divisors_prime_pow hp]
  · rw [mul_right_comm, ← pow_succ]
    unfold sigmaSum
    rw [(cm.pow_left (e+1)).sum_divisors_mul, (cm.pow_left e).sum_divisors_mul,
      sum_divisors_prime_pow hp, sum_divisors_prime_pow hp, sum_range_succ' (fun i ↦ p^i) (e+1)]
    simp only [pow_succ', ← Finset.mul_sum, pow_zero, add_mul, one_mul, mul_assoc]

/-- Adjoining any prime strictly raises the abundancy index. -/
theorem strict_prime_gain {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    sigmaSum n * p < sigmaSum (n*p) := by
  obtain ⟨u, hu, _, eq⟩ := peel hp hn
  rw [eq, mul_comm (sigmaSum n)]
  exact Nat.lt_add_of_pos_right hu

private lemma prime_gain {a c p : ℕ} (ha : 0 < a) (hc : 0 < c) (hp : p.Prime) :
    sigmaSum (a*c*p) * sigmaSum a ≤ sigmaSum (a*p) * sigmaSum (a*c) ∧
    (sigmaSum (a*c*p) * sigmaSum a = sigmaSum (a*p) * sigmaSum (a*c) ↔ c.Coprime p) := by
  obtain ⟨u, hu, x, x'⟩ := peel hp ha
  obtain ⟨v, hv, y, y'⟩ := peel hp (Nat.mul_pos ha hc)
  have sm : StrictMono (geom p) := strictMono_nat_of_lt_succ fun i ↦ by
    unfold geom
    rw [sum_range_succ _ (i+1)]
    exact Nat.lt_add_of_pos_right (pow_pos hp.pos _)
  rw [x', y', add_mul, add_mul, mul_right_comm p, add_le_add_iff_left,
    Nat.add_left_cancel_iff, x, y, factorization_mul ha.ne' hc.ne', Finsupp.add_apply,
    mul_left_comm v, mul_left_comm u (geom p _), mul_comm v u,
    mul_le_mul_iff_of_pos_right (Nat.mul_pos hu hv), Nat.mul_right_cancel_iff (Nat.mul_pos hu hv),
    sm.injective.eq_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd, hp.dvd_iff_one_le_factorization hc.ne']
  exact ⟨sm.monotone (Nat.le_add_right _ _), by omega⟩

lemma gain_chain {A B C D E F : ℕ} (hb : 0 < B) (hc : 0 < C) (he : 0 < E)
    (h : A*B ≤ C*D) (g : D*E ≤ B*F) :
    A*E ≤ C*F ∧ (A*E = C*F ↔ A*B = C*D ∧ D*E = B*F) := by
  have x := Nat.mul_le_mul_right E h
  have y := Nat.mul_le_mul_left C g
  rw [mul_assoc C D E, mul_right_comm A B E] at x
  rw [mul_comm B F, ← mul_assoc C F B] at y
  refine ⟨Nat.le_of_mul_le_mul_right (x.trans y) hb, ?_⟩
  rw [← Nat.mul_right_cancel_iff hb, ← Nat.mul_right_cancel_iff (n := A*B) he,
    ← Nat.mul_left_cancel_iff (m := D*E) hc, mul_assoc C D E, mul_right_comm A B E,
    mul_comm B F, ← mul_assoc C F B]
  exact ⟨fun z ↦ ⟨le_antisymm x (y.trans z.ge), le_antisymm y (z.ge.trans x)⟩,
    fun ⟨u, v⟩ ↦ u.trans v⟩

/-- Extending the starting number from a to ac can only reduce the
multiplicative gain from r. It strictly reduces it exactly when c and r
share a prime, even if a already contains that prime. -/
theorem diminishing {a c r : ℕ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) :
    sigmaSum (a*c*r) * sigmaSum a ≤ sigmaSum (a*r) * sigmaSum (a*c) ∧
    (sigmaSum (a*c*r) * sigmaSum a = sigmaSum (a*r) * sigmaSum (a*c) ↔ c.Coprime r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r = 1
    · simp [h, mul_comm]
    obtain ⟨p, hp, t, h⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ r :=
      ⟨_, minFac_prime h, minFac_dvd r⟩
    rw [mul_comm] at h
    subst r
    have ht := Nat.pos_of_mul_pos_right hr
    obtain ⟨g, eg⟩ := ih t (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ht) ht
    obtain ⟨f, ef⟩ := prime_gain (Nat.mul_pos ha ht) hc hp
    rw [mul_right_comm a t c] at f ef
    rw [← mul_assoc, ← mul_assoc a t p, Nat.coprime_mul_iff_right, and_comm (a := c.Coprime t),
      ← ef, ← eg]
    exact gain_chain (sigmaSum_pos (Nat.mul_pos ha ht)) (sigmaSum_pos (Nat.mul_pos (Nat.mul_pos ha ht) hp.pos))
      (sigmaSum_pos ha) f g

end DivisorWindow

/-! ## Separation using large prime factors -/

namespace DivisorWindow
open Nat Finset Filter

/-- No prime at or below K divides t. -/
def Rough (K t : ℕ) := ∀ d : ℕ, 0 < d → d ≤ K → t.Coprime d

private lemma primes_far (K : ℕ) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ K < p) ∧ 2 < ∑ p ∈ s, (1 : ℝ) / p := by
  let f := fun p : ℕ ↦ if p.Prime ∧ K < p then (1 : ℝ) / p else 0
  have h : ∃ u : Finset ℕ, 2 < ∑ p ∈ u, f p := by
    by_contra! h
    have hf : 0 ≤ f := by
      intro p
      change (0 : ℝ) ≤ if p.Prime ∧ K < p then 1 / (p : ℝ) else 0
      split <;> positivity
    apply not_summable_one_div_on_primes
    refine (summable_congr_atTop ?_).mp (summable_of_sum_le hf h)
    filter_upwards [eventually_gt_atTop K] with p hp
    simp [f, hp, Set.indicator]
  obtain ⟨u, hu⟩ := h
  refine ⟨u.filter (fun p ↦ p.Prime ∧ K < p), fun p hp ↦ (mem_filter.mp hp).2, ?_⟩
  rw [sum_filter]
  exact hu

private lemma reciprocal {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (1 : ℝ) / d) * n = (sigmaSum n : ℝ) := by
  rw [Finset.sum_mul, sigmaSum, Nat.cast_sum,
    ← Nat.sum_div_divisors n (fun d ↦ (d : ℝ))]
  refine sum_congr rfl fun d hd ↦ ?_
  have dd := (Nat.mem_divisors.mp hd).1
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos dd hn).ne'
  rw [Nat.cast_div dd hd0, div_mul_eq_mul_div, one_mul]

/-- An abundant multiple can be reached with all added primes arbitrarily large. -/
theorem large_rough (K y : ℕ) (hy : 0 < y) :
    ∃ t : ℕ, 0 < t ∧ Rough K t ∧ 2*(y*t) < sigmaSum (y*t) := by
  obtain ⟨s, hs, sm⟩ := primes_far K
  let t := ∏ p ∈ s, p
  have ht : 0 < t := prod_pos fun p hp ↦ (hs p hp).1.pos
  refine ⟨t, ht, fun d hd bd ↦ Nat.coprime_prod_left_iff.mpr (fun p hp ↦ ?_), ?_⟩
  · exact (hs p hp).1.coprime_iff_not_dvd.mpr fun dv ↦
      (hs p hp).2.not_ge ((Nat.le_of_dvd hd dv).trans bd)
  have hn := Nat.mul_pos hy ht
  have sub : s ⊆ (y*t).divisors := fun p hp ↦ Nat.mem_divisors.mpr
    ⟨dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i : ℕ ↦ i) hp) _, hn.ne'⟩
  have big : (2 : ℝ) < ∑ p ∈ (y*t).divisors, (1 : ℝ) / p :=
    sm.trans_le (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity))
  have h := mul_lt_mul_of_pos_right big (show (0 : ℝ) < ↑(y*t) by exact_mod_cast hn)
  rw [reciprocal hn] at h
  exact_mod_cast h

/-- Start at or below abundance. With only factors above K, approach the
threshold from below to within a multiplicative factor (p+1)/p for some p > K. -/
theorem approach (K y : ℕ) (hy : 0 < y) (h : sigmaSum y ≤ 2*y) :
    ∃ v p : ℕ, 0 < v ∧ Rough K v ∧ K < p ∧ sigmaSum (y*v) ≤ 2*(y*v) ∧
      2*(y*v)*p < (p+1)*sigmaSum (y*v) := by
  classical
  let e := large_rough K y hy
  let t := Nat.find e
  obtain ⟨ht, rt, big⟩ : 0 < t ∧ Rough K t ∧ 2*(y*t) < sigmaSum (y*t) := Nat.find_spec e
  obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro eq
    rw [eq, mul_one] at big
    exact big.not_ge h)
  obtain ⟨v, eq⟩ := dp
  have hv : 0 < v := Nat.pos_of_mul_pos_left (eq ▸ ht : 0 < p*v)
  have rv : Rough K v := fun d hd bd ↦
    (rt d hd bd).of_dvd_left (eq ▸ (dvd_mul_left v p) : v ∣ t)
  have pk : K < p := lt_of_not_ge fun le ↦
    hp.coprime_iff_not_dvd.mp (rt p hp.pos le).symm ⟨v, eq⟩
  refine ⟨v, p, hv, rv, pk, le_of_not_gt (fun bad ↦ ?_), ?_⟩
  · have vt : v < t := by rw [eq]; exact (lt_mul_of_one_lt_left hv hp.one_lt)
    exact Nat.find_min e vt ⟨hv, rv, bad⟩
  rw [eq, mul_comm p, ← mul_assoc y, ← mul_assoc] at big
  have f := (diminishing (a := 1) (by decide) (Nat.mul_pos hy hv) hp.pos).1
  have sp : sigmaSum p = p+1 := by
    unfold sigmaSum
    conv_lhs => arg 1; rw [← pow_one p]
    rw [sum_divisors_prime_pow hp]
    simp [sum_range_succ, add_comm]
  have so : sigmaSum 1 = 1 := by decide +kernel
  rw [one_mul, one_mul, so, mul_one, sp] at f
  exact big.trans_le f

/-- An integer gap of one suffices once the price of crossing is small enough. -/
theorem ratio_step {X Y p : ℕ} (gap : X < Y) (large : X < p) : (p+1)*X ≤ p*Y := by
  refine le_trans ?_ (Nat.mul_le_mul_left p (show X+1 ≤ Y from gap))
  rw [add_mul, mul_add, one_mul, mul_one]
  exact Nat.add_le_add_left large.le _

/-- If x is below or at the threshold and y has higher abundancy, some
common multiplier with arbitrarily large prime factors separates them. -/
theorem separate {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (small : sigmaSum x ≤ 2*x)
    (gap : sigmaSum x*y < sigmaSum y*x) (K : ℕ) :
    ∃ v : ℕ, 0 < v ∧ Rough K v ∧ x.Coprime v ∧ y.Coprime v ∧
      sigmaSum (x*v) ≤ 2*(x*v) ∧ 2*(y*v) < sigmaSum (y*v) := by
  obtain ⟨v, p, hv, rough, big, low, high⟩ :=
    approach (K+x+y+sigmaSum x*y) x hx small
  have cx := (rough x hx (by omega)).symm
  have cy := (rough y hy (by omega)).symm
  refine ⟨v, hv, fun d hd le ↦ rough d hd (by omega), cx, cy, low, ?_⟩
  have h := ratio_step gap (show sigmaSum x*y < p by omega)
  have sx : sigmaSum (x*v) = sigmaSum x*sigmaSum v := cx.sum_divisors_mul
  have sy : sigmaSum (y*v) = sigmaSum y*sigmaSum v := cy.sum_divisors_mul
  rw [sx] at high
  rw [sy]
  apply Nat.lt_of_mul_lt_mul_right (a := x*p)
  calc
    _ = 2*(x*v)*p*y := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right high hy
    _ = (p+1)*(sigmaSum x*y)*sigmaSum v := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right (sigmaSum v) h
    _ = _ := by ac_rfl

end DivisorWindow

/-! ## A maximal ratio controls the whole window -/

namespace DivisorWindow
open Nat Finset

def Pass (W : Finset ℕ) (m : ℕ) : Prop := ∀ r ∈ W, sigmaSum (m*r) ≤ 2*(m*r)

/-- Multiplying by an integer greater than one strictly raises abundancy. -/
theorem proper_gain {w m : ℕ} (hw : 0 < w) (hm : 1 < m) :
    sigmaSum w * m < sigmaSum (w*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, a, eq⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have ha : 0 < a := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < m by omega) : 0 < p*a)
    have prev : sigmaSum w * a ≤ sigmaSum (w*a) := by
      by_cases e : a = 1
      · simp [e]
      exact (ih a (eq.symm ▸ lt_mul_of_one_lt_left ha hp.one_lt) (by omega)).le
    rw [eq, mul_comm p a, ← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right p prev).trans_lt (strict_prime_gain (Nat.mul_pos hw ha) hp)

variable {W : Finset ℕ} {w : ℕ}

def Peak (W : Finset ℕ) (w : ℕ) : Prop :=
  w ∈ W ∧ ∀ r ∈ W, sigmaSum r * w ≤ sigmaSum w * r

theorem exists_peak (ne : W.Nonempty) (pos : ∀ r ∈ W, 0 < r) : ∃ w, Peak W w := by
  obtain ⟨w, h, top⟩ := W.exists_max_image (fun n ↦ (sigmaSum n : ℚ) / n) ne
  refine ⟨w, h, fun r hr ↦ ?_⟩
  have u := (div_le_div_iff₀ (show (0 : ℚ) < r by exact_mod_cast pos r hr)
    (show (0 : ℚ) < w by exact_mod_cast pos w h)).mp (top r hr)
  exact_mod_cast u

/-- A single maximizer determines the entire window for starts coprime to it. -/
theorem peak_test (pos : ∀ r ∈ W, 0 < r) (top : Peak W w) {m : ℕ}
    (hm : 0 < m) (co : m.Coprime w) : Pass W m ↔ sigmaSum (w*m) ≤ 2*(w*m) := by
  rw [mul_comm w m]
  refine ⟨fun h ↦ h w top.1, fun ok r hr ↦ ?_⟩
  have sub := (diminishing (by decide : 0 < 1) hm (pos r hr)).1
  rw [one_mul, one_mul, show sigmaSum 1 = 1 by decide +kernel, mul_one] at sub
  have eq : sigmaSum (m*w) = sigmaSum m*sigmaSum w := co.sum_divisors_mul
  apply Nat.le_of_mul_le_mul_right _ (pos w top.1)
  calc
    _ ≤ sigmaSum r*sigmaSum m*w := Nat.mul_le_mul_right w sub
    _ = sigmaSum r*w*sigmaSum m := by ac_rfl
    _ ≤ sigmaSum w*r*sigmaSum m := Nat.mul_le_mul_right _ (top.2 r hr)
    _ = sigmaSum (m*w)*r := by rw [eq]; ac_rfl
    _ ≤ 2*(m*w)*r := Nat.mul_le_mul_right _ ok
    _ = _ := by ac_rfl

end DivisorWindow

/-! ## From arithmetic thresholds to optimal schedules -/

namespace DivisorWindow
open Finset Nat

variable {W : Finset ℕ} {m : ℕ → ℕ} {K b i j : ℕ} {S : Finset ℕ}

/-- Every later input is a proper multiple of every earlier one. -/
structure Chain (m : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < m i
  grow : ∀ {i j : ℕ}, i < j → ∃ d, 1 < d ∧ m j = m i * d

theorem prime_chain {p : ℕ} (hp : p.Prime) : Chain (fun i ↦ p^i) := by
  refine ⟨fun i ↦ pow_pos hp.pos i, fun {i j} ij ↦ ⟨p^(j-i),
    Nat.one_lt_pow (by omega) hp.one_lt, ?_⟩⟩
  exact (pow_add p i (j-i) ▸ by rw [Nat.add_sub_of_le ij.le] : p^j = p^i*p^(j-i))

/-- Once a candidate fails, every further multiplier fails. -/
theorem pass_factor (pos : ∀ r ∈ W, 0 < r) {x v : ℕ} (hx : 0 < x) (hv : 0 < v)
    (h : Pass W (x*v)) : Pass W x := by
  rcases (show v = 1 ∨ 1 < v by omega) with e | gt
  · simpa [e] using h
  intro r hr
  have big := proper_gain (Nat.mul_pos hx (pos r hr)) gt
  rw [mul_right_comm x r] at big
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [mul_assoc 2, mul_right_comm x r]
  exact big.le.trans (h r hr)

theorem pass_down (pos : ∀ r ∈ W, 0 < r) (hm : Chain m) {v : ℕ} (hv : 0 < v)
    (ij : i ≤ j) (h : Pass W (m j*v)) : Pass W (m i*v) := by
  rcases ij.eq_or_lt with e | lt
  · exact e ▸ h
  obtain ⟨d, hd, eq⟩ := hm.grow lt
  rw [eq, mul_right_comm] at h
  exact pass_factor pos (Nat.mul_pos (hm.pos i) hv) (by omega : 0 < d) h

/-- The maximizing factor may depend on the starting input. A strict
multiple always raises the ratio at that factor, even if it shares primes. -/
theorem separate_multiple (ne : W.Nonempty) (pos : ∀ r ∈ W, 0 < r)
    {x d : ℕ} (hx : 0 < x) (hd : 1 < d) (ok : Pass W x) (K : ℕ) :
    ∃ v, 0 < v ∧ Rough K v ∧ Pass W (x*v) ∧ ¬ Pass W (x*d*v) := by
  let U := W.image (x * ·)
  have up : ∀ w ∈ U, 0 < w := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
    exact Nat.mul_pos hx (pos r hr)
  obtain ⟨w, top⟩ := exists_peak (W := U) (ne.image _) up
  have hw := up w top.1
  obtain ⟨r, hr, eq⟩ := mem_image.mp top.1
  have low : sigmaSum w ≤ 2*w := eq ▸ ok r hr
  have gap : sigmaSum w * (w*d) < sigmaSum (w*d)*w := by
    rw [← mul_assoc, mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (proper_gain hw hd) hw
  obtain ⟨v, hv, rv, cv, _, good, bad⟩ :=
    separate hw (Nat.mul_pos hw (by omega : 0 < d)) low gap K
  have pass := (peak_test up top hv cv.symm).mpr good
  refine ⟨v, hv, rv, fun s hs ↦ ?_, fun h ↦ bad.not_ge ?_⟩
  · rw [show x*v*s = v*(x*s) by ac_rfl]
    exact pass _ (mem_image_of_mem _ hs)
  · rw [← eq, show x*r*d*v = x*d*v*r by ac_rfl]
    exact h r hr

/-- All but possibly the last candidate must pass the initial window. -/
def Live (W : Finset ℕ) (m : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → Pass W (m i)

private theorem Live.subset {T : Finset ℕ} (h : Live W m S) (sub : T ⊆ S) :
    Live W m T := fun i hi j hj ↦ h i (sub hi) j (sub hj)

/-- Indices of all passing tests. This retains the full labelled response. -/
noncomputable def hits (W : Finset ℕ) (m : ℕ → ℕ) (f : Fin b → ℕ) (i : ℕ) : Finset (Fin b) := by
  classical
  exact univ.filter fun t ↦ Pass W (m i*f t)

private lemma hit_iff {f : Fin b → ℕ} {t : Fin b} :
    t ∈ hits W m f i ↔ Pass W (m i*f t) := by
  classical
  simp [hits]

/-- Exact identification with prescribed batch sizes. Each branch knows
only the earlier sets of passing tests. Empty branches impose no information cost. -/
def Identifies (W : Finset ℕ) (m : ℕ → ℕ) (K : ℕ) : List ℕ → Finset ℕ → Prop
  | [], S => S.card ≤ 1
  | b :: bs, S => ∃ f : Fin b → ℕ, (∀ t, 0 < f t ∧ Rough K (f t)) ∧
      ∀ A : Finset (Fin b), Identifies W m K bs (S.filter fun i ↦ hits W m f i = A)

/-- Every pattern is determined by its number of hits, because the sets are nested. -/
theorem hits_eq_of_card (pos : ∀ r ∈ W, 0 < r) (hm : Chain m)
    {f : Fin b → ℕ} (valid : ∀ t, 0 < f t)
    (h : (hits W m f i).card = (hits W m f j).card) :
    hits W m f i = hits W m f j := by
  have mono {x y : ℕ} (le : x ≤ y) : hits W m f y ⊆ hits W m f x := by
    intro t ht
    exact hit_iff.mpr (pass_down pos hm (valid t) le (hit_iff.mp ht))
  rcases le_total i j with l | l
  · exact (eq_of_subset_of_card_le (mono l) h.le).symm
  · exact eq_of_subset_of_card_le (mono l) h.ge

private lemma count_batch (pos : ∀ r ∈ W, 0 < r) (hm : Chain m)
    {f : Fin b → ℕ} (valid : ∀ t, 0 < f t ∧ Rough K (f t)) {c : ℕ}
    (next : ∀ A : Finset (Fin b), (S.filter fun i ↦ hits W m f i = A).card ≤ c) :
    S.card ≤ (b+1)*c := by
  let count (i : ℕ) := (hits W m f i).card
  have bound (k : ℕ) :
      (S.filter fun i ↦ count i = k).card ≤ c := by
    by_cases e : (S.filter fun i ↦ count i = k).Nonempty
    · obtain ⟨j, hj⟩ := e
      refine le_trans (card_le_card ?_) (next (hits W m f j))
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hits_eq_of_card pos hm
        (fun t ↦ (valid t).1) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)⟩
    · simp [not_nonempty_iff_eq_empty.mp e]
  have maps : Set.MapsTo count S (range (b+1)) := by
    intro i _
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa [count] using card_le_univ (hits W m f i))
  rw [card_eq_sum_card_fiberwise maps]
  exact (Finset.sum_le_sum (fun k _ ↦ bound k)).trans (by simp)

/-- No batch of b tests can split a chain into more than b + 1 classes. -/
theorem batch_bound (pos : ∀ r ∈ W, 0 < r) (hm : Chain m)
    {bs : List ℕ} (h : Identifies W m K bs S) :
    S.card ≤ (bs.map Nat.succ).prod := by
  induction bs generalizing S with
  | nil => exact h
  | cons b bs ih =>
    rw [Identifies] at h
    obtain ⟨f, valid, next⟩ := h
    exact count_batch pos hm valid (fun A ↦ ih (next A))

/-- Position in the increasing order, starting at zero. -/
private def place (S : Finset ℕ) (i : ℕ) := (S.filter (· < i)).card

private lemma place_lt (hi : i ∈ S) (lt : i < j) : place S i < place S j := by
  apply card_lt_card
  exact ⟨fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans lt⟩,
    fun sub ↦ (lt_irrefl i) (mem_filter.mp (sub (mem_filter.mpr ⟨hi, lt⟩))).2⟩

private lemma place_bound (hi : i ∈ S) : place S i < S.card :=
  card_lt_card ⟨filter_subset _ _, fun sub ↦ (lt_irrefl i) (mem_filter.mp (sub hi)).2⟩

/-- A batch of b probes splits candidates into consecutive groups of at most
c elements whenever there are at most (b + 1) * c candidates. -/
private lemma group (pos : ∀ r ∈ W, 0 < r) (hm : Chain m)
    (ne : W.Nonempty) (live : Live W m S)
    {c : ℕ} (hc : 0 < c) (size : S.card ≤ (b+1)*c) :
    ∃ f : Fin b → ℕ, (∀ t, 0 < f t ∧ Rough K (f t)) ∧
      ∀ A : Finset (Fin b), (S.filter fun i ↦ hits W m f i = A).card ≤ c := by
  let block (i : ℕ) := place S i / c
  have small {i} (hi : i ∈ S) : block i ≤ b :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hc).mpr ((place_bound hi).trans_le size))
  have pick (t : Fin b) : ∃ v, 0 < v ∧ Rough K v ∧
      ∀ i ∈ S, ∀ j ∈ S, block i ≤ t.val → t.val < block j →
        Pass W (m i*v) ∧ ¬ Pass W (m j*v) := by
    let L := S.filter fun i ↦ block i ≤ t.val
    by_cases use : L.Nonempty ∧ ∃ j ∈ S, t.val < block j
    · obtain ⟨nonempty, j, hj, gj⟩ := use
      let a := L.max' nonempty
      obtain ⟨ha, ga⟩ := mem_filter.mp (max'_mem L nonempty)
      have later (k) (hk : k ∈ S) (gk : t.val < block k) : a < k := by
        by_contra! le
        apply gk.not_ge
        have h : place S k ≤ place S a := by
          rcases le.eq_or_lt with e | lt
          · exact e ▸ le_rfl
          · exact (place_lt hk lt).le
        exact (Nat.div_le_div_right h).trans ga
      obtain ⟨d, hd, eq⟩ := hm.grow (Nat.lt_succ_self a)
      obtain ⟨v, hv, rv, ok, fail⟩ :=
        separate_multiple ne pos (hm.pos a) hd (live a ha j hj (later j hj gj)) K
      rw [← eq] at fail
      refine ⟨v, hv, rv, fun i hi k hk gi gk ↦ ⟨?_, fun yes ↦ ?_⟩⟩
      · exact pass_down pos hm hv (le_max' L i (mem_filter.mpr ⟨hi, gi⟩)) ok
      · exact fail (pass_down pos hm hv (later k hk gk) yes)
    · exact ⟨1, by decide, fun _ _ _ ↦ Nat.coprime_one_left _,
        fun i hi j hj gi gj ↦ False.elim (use ⟨⟨i, mem_filter.mpr ⟨hi, gi⟩⟩, j, hj, gj⟩)⟩
  choose f hf using pick
  refine ⟨f, fun t ↦ ⟨(hf t).1, (hf t).2.1⟩, fun A ↦ ?_⟩
  let T := S.filter fun i ↦ hits W m f i = A
  by_cases e : T.Nonempty
  · obtain ⟨j, hj⟩ := e
    have le {x y} (hx : x ∈ T) (hy : y ∈ T) : block x ≤ block y := by
      obtain ⟨sx, ex⟩ := mem_filter.mp hx
      obtain ⟨sy, ey⟩ := mem_filter.mp hy
      by_contra! gt
      let t : Fin b := ⟨block y, gt.trans_le (small sx)⟩
      obtain ⟨yes, no⟩ := (hf t).2.2 y sy x sx le_rfl gt
      have hit : t ∈ hits W m f y := hit_iff.mpr yes
      rw [ey, ← ex] at hit
      exact no (hit_iff.mp hit)
    have maps : Set.MapsTo (place S) T (Ico (block j*c) (block j*c+c)) := by
      intro i hi
      have eq := le_antisymm (le hj hi) (le hi hj)
      rw [eq]
      exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hc⟩
    suffices T.card ≤ (Ico (block j*c) (block j*c+c)).card by simpa using this
    refine card_le_card_of_injOn _ maps ?_
    intro x hx y hy eq
    exact le_antisymm
      (le_of_not_gt fun l ↦ (place_lt (mem_filter.mp hy).1 l).ne eq.symm)
      (le_of_not_gt fun l ↦ (place_lt (mem_filter.mp hx).1 l).ne eq)
  · change T.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp e]

/-- Up to B tests along each answer path in r rounds. Even the size of
the next batch can depend on the answers. A zero batch is allowed. -/
def Flexible (W : Finset ℕ) (m : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, _, S => S.card ≤ 1
  | r+1, B, S => ∃ b ≤ B, ∃ f : Fin b → ℕ, (∀ t, 0 < f t ∧ Rough K (f t)) ∧
      ∀ A : Finset (Fin b), Flexible W m K r (B-b) (S.filter fun i ↦ hits W m f i = A)

variable {r B : ℕ}

private lemma within_budget {bs : List ℕ} (h : Identifies W m K bs S) (cost : bs.sum ≤ B) :
    Flexible W m K bs.length B S := by
  induction bs generalizing B S with
  | nil => exact h
  | cons b bs ih =>
    rw [Identifies] at h
    rw [List.sum_cons] at cost
    obtain ⟨f, valid, next⟩ := h
    rw [List.length_cons, Flexible]
    exact ⟨b, by omega, f, valid, fun A ↦ ih (next A) (by omega)⟩

/-- Two already failed inputs always follow the same branch. -/
theorem initial_obstruction (pos : ∀ a ∈ W, 0 < a) (hm : Chain m)
    (h : Flexible W m K r B S) : Live W m S := by
  induction r generalizing B S with
  | zero =>
    change S.card ≤ 1 at h
    exact fun i hi j hj lt ↦ False.elim (lt.ne (Finset.card_le_one.mp h i hi j hj))
  | succ r ih =>
    rw [Flexible] at h
    obtain ⟨b, _, f, valid, next⟩ := h
    intro i hi j hj ij
    by_contra bad
    have missed {k} (e : i ≤ k) : hits W m f k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t yes
      exact bad (pass_factor pos (hm.pos _) (valid t).1
        (pass_down pos hm (valid t).1 e (hit_iff.mp yes)))
    exact bad (ih (next ∅) i (mem_filter.mpr ⟨hi, missed le_rfl⟩)
      j (mem_filter.mpr ⟨hj, missed ij.le⟩) ij)

/-- Exact classification for arbitrary finite subsets of any chain. -/
theorem exact_batch_capacity (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a)
    (hm : Chain m) (K : ℕ) (bs : List ℕ) (S : Finset ℕ) :
    Identifies W m K bs S ↔ Live W m S ∧ S.card ≤ (bs.map Nat.succ).prod := by
  refine ⟨fun h ↦ ⟨initial_obstruction pos hm (within_budget h le_rfl), batch_bound pos hm h⟩, ?_⟩
  have nz (l : List ℕ) : 0 < (l.map Nat.succ).prod := by
    induction l with
    | nil => exact Nat.one_pos
    | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih
  induction bs generalizing S with
  | nil => exact fun h ↦ h.2
  | cons b bs ih =>
    rintro ⟨live, size⟩
    obtain ⟨f, valid, small⟩ :=
      group (K := K) (b := b) pos hm ne live (nz bs) size
    rw [Identifies]
    exact ⟨f, valid, fun A ↦ ih _ ⟨live.subset (filter_subset _ _), small A⟩⟩

/-- One test per round gives binary search on every distinguishable set. -/
theorem exact_feedback_cost (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a)
    (hm : Chain m) (K d : ℕ) (S : Finset ℕ) :
    Identifies W m K (List.replicate d 1) S ↔ Live W m S ∧ Nat.clog 2 S.card ≤ d := by
  rw [exact_batch_capacity ne pos hm, Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    List.map_replicate, List.prod_replicate]

/-- Follow the largest remaining class at each round. The sizes on this
single path give a schedule with enough capacity for the entire tree. -/
theorem path_schedule (pos : ∀ a ∈ W, 0 < a) (hm : Chain m)
    (h : Flexible W m K r B S) :
    ∃ bs : List ℕ, bs.length = r ∧ bs.sum ≤ B ∧ S.card ≤ (bs.map Nat.succ).prod := by
  induction r generalizing B S with
  | zero => exact ⟨[], rfl, Nat.zero_le _, h⟩
  | succ r ih =>
    rw [Flexible] at h
    obtain ⟨b, hb, f, valid, next⟩ := h
    let part (A : Finset (Fin b)) := S.filter fun i ↦ hits W m f i = A
    obtain ⟨A, _, big⟩ := univ.exists_max_image (fun a ↦ (part a).card) univ_nonempty
    obtain ⟨bs, len, cost, size⟩ := ih (next A)
    refine ⟨b :: bs, by simp [len], by rw [List.sum_cons]; omega, ?_⟩
    exact count_batch pos hm valid (fun a ↦ (big a (mem_univ _)).trans size)

/-- Allowing the batch sizes to change with the answers gives no extra
worst-case capacity under a fixed path budget. -/
theorem exact_budget (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a)
    (hm : Chain m) (K r B : ℕ) (S : Finset ℕ) :
    Flexible W m K r B S ↔ Live W m S ∧
      ∃ bs : List ℕ, bs.length = r ∧ bs.sum ≤ B ∧ S.card ≤ (bs.map Nat.succ).prod := by
  refine ⟨fun h ↦ ⟨initial_obstruction pos hm h, path_schedule pos hm h⟩, ?_⟩
  rintro ⟨live, bs, rfl, cost, size⟩
  exact within_budget ((exact_batch_capacity ne pos hm K bs S).mpr ⟨live, size⟩) cost

/-- At price t = (a+1)/(a+2), the discounted number of outcomes
(x+1)t^x peaks at the two consecutive batch sizes a and a+1. -/
private lemma price (a : ℕ) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧
      (∀ x : ℕ, (x+1 : ℚ)*t^x ≤ (a+1 : ℚ)*t^a) ∧
      (a+2 : ℚ)*t^(a+1) = (a+1 : ℚ)*t^a := by
  let t : ℚ := (a+1 : ℚ)/(a+2 : ℚ)
  have ht : 0 < t := by unfold t; positivity
  let F (x : ℕ) := (x+1 : ℚ)*t^x
  have diff (x : ℕ) :
      (F (x+1) - F x) * (a+2 : ℚ) = (a - (x : ℚ)) * t^x := by
    unfold F
    rw [pow_succ]
    push_cast
    have ht' : t * (a+2 : ℚ) = a+1 := div_mul_cancel₀ _ (by positivity)
    linear_combination ((x:ℚ)+2)*t^x * ht'
  have ha : 0 < (a+2 : ℚ) := by positivity
  refine ⟨t, ht, (div_le_iff₀ ha).mpr (by linarith), fun x ↦ ?_, ?_⟩
  · change F x ≤ F a
    rcases le_total x a with le | ge
    · induction le using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ x hx ih =>
        apply le_trans _ ih
        apply sub_nonneg.mp
        apply (mul_nonneg_iff_of_pos_right ha).mp
        rw [diff]
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hx.le)) (pow_nonneg ht.le _)
    · induction x, ge using Nat.le_induction with
      | base => exact le_rfl
      | succ x hx ih =>
        apply le_trans _ ih
        apply sub_nonpos.mp
        apply (mul_le_mul_iff_left₀ ha).mp
        rw [zero_mul]
        rw [diff]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hx)) (pow_nonneg ht.le _)
  · have e : F (a+1) = F a := by
      have h := diff a
      rw [sub_self, zero_mul] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha.ne')
    norm_num [F, add_assoc] at e
    exact e

/-- The most even allocation of B tests to r positive rounds. -/
def evenBatches (r B : ℕ) : List ℕ :=
  List.replicate (r-B%r) (B/r) ++ List.replicate (B%r) (B/r+1)

private lemma budget_sizes (hr : 0 < r) (B : ℕ) :
    (evenBatches r B).length = r ∧ (evenBatches r B).sum = B := by
  have h := Nat.mod_lt B hr
  simp only [evenBatches, List.length_append, List.length_replicate, List.sum_append,
    List.sum_replicate, smul_eq_mul]
  refine ⟨by omega, ?_⟩
  rw [mul_add, mul_one, ← add_assoc, ← add_mul, Nat.sub_add_cancel h.le, add_comm]
  exact Nat.mod_add_div B r

/-- The integer product bound, with arbitrary list length and unused budget. -/
theorem balanced_max {bs : List ℕ} (hr : 0 < r) (len : bs.length = r) (cost : bs.sum ≤ B) :
    (bs.map Nat.succ).prod ≤ ((evenBatches r B).map Nat.succ).prod := by
  let a := B/r
  obtain ⟨t, ht, one, bound, tie⟩ := price a
  let M := (a+1 : ℚ)*t^a
  let value (l : List ℕ) := ((l.map Nat.succ).prod : ℚ)*t^l.sum
  have step (x : ℕ) (l : List ℕ) : value (x::l) = ((x+1 : ℚ)*t^x)*value l := by
    simp only [value, List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul,
      Nat.cast_succ, pow_add]
    ring
  have upper (l : List ℕ) : value l ≤ M^l.length := by
    induction l with
    | nil => simp [value]
    | cons x l ih =>
      rw [step, List.length_cons, _root_.pow_succ']
      exact mul_le_mul (bound x) ih (by unfold value; positivity) (by unfold M; positivity)
  have sharp (l : List ℕ) (h : ∀ x ∈ l, x = a ∨ x = a+1) : value l = M^l.length := by
    induction l with
    | nil => simp [value]
    | cons x l ih =>
      rw [step, List.length_cons, _root_.pow_succ', ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]
      rcases h x List.mem_cons_self with rfl | rfl
      · rfl
      · simp only [Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℚ)+1 = 2 by norm_num, tie]
        rfl
  have eq := sharp (evenBatches r B) (by simp [evenBatches, a]; grind)
  obtain ⟨hlen, hcost⟩ := budget_sizes hr B
  rw [hlen] at eq
  have u := upper bs
  rw [len] at u
  have cmp := u.trans_eq eq.symm
  unfold value at cmp
  rw [hcost] at cmp
  have small := pow_le_pow_of_le_one ht.le one cost
  have lift := (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℚ)
    (bs.map Nat.succ).prod)).trans cmp
  exact_mod_cast (mul_le_mul_iff_left₀ (pow_pos ht B)).mp lift

/-- The sharp worst-case bound for positive r. Equality is attainable using
batch sizes fixed in advance even against strategies with changing batch sizes. -/
theorem optimal_rounds (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a)
    (hm : Chain m) (K r B : ℕ) (S : Finset ℕ) (hr : 0 < r) :
    Flexible W m K r B S ↔ Live W m S ∧
      S.card ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) := by
  have value : ((evenBatches r B).map Nat.succ).prod =
      (B/r+1)^(r-B%r) * (B/r+2)^(B%r) := by
    simp only [evenBatches, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, Nat.succ_eq_add_one]
  rw [exact_budget ne pos hm, ← value, and_congr_right_iff]
  intro _
  obtain ⟨len, cost⟩ := budget_sizes hr B
  exact ⟨fun ⟨_, l, c, h⟩ ↦ h.trans (balanced_max hr l c),
    fun h ↦ ⟨_, len, cost.le, h⟩⟩

end DivisorWindow

/-! ## An explicit count of the indistinguishable failures -/

namespace DivisorWindow
open Finset Nat

variable {W S : Finset ℕ} {m : ℕ → ℕ}

noncomputable def failures (W : Finset ℕ) (m : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun i ↦ ¬ Pass W (m i))

/-- The obstruction is exactly two or more initial failures, even with gaps in S. -/
theorem live_iff (pos : ∀ a ∈ W, 0 < a) (hm : Chain m) :
    Live W m S ↔ (failures W m S).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  simp only [failures, mem_filter]
  constructor
  · rintro live i ⟨hi, ni⟩ j ⟨hj, nj⟩
    exact le_antisymm (le_of_not_gt fun lt ↦ nj (live j hj i hi lt))
      (le_of_not_gt fun lt ↦ ni (live i hi j hj lt))
  · intro one i hi j hj ij
    by_contra ni
    apply ij.ne
    apply one i ⟨hi, ni⟩ j
    refine ⟨hj, fun ok ↦ ni ?_⟩
    simpa using pass_down pos hm (v := 1) Nat.one_pos ij.le (by simpa using ok)

/-- Numerical decision criterion for the whole experiment. -/
theorem search_iff (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a)
    (hm : Chain m) (K r B : ℕ) (S : Finset ℕ) (hr : 0 < r) :
    Flexible W m K r B S ↔ (failures W m S).card ≤ 1 ∧
      S.card ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) := by
  rw [optimal_rounds ne pos hm K r B S hr, live_iff pos hm]

end DivisorWindow

/-! ## A computable test with a correctness proof -/

namespace DivisorWindow
open Finset

/-- Evaluate the criterion without constructing any of the test multipliers.
The caller supplies a valid window and a strict divisibility chain. -/
def searchable (W : Finset ℕ) (m : ℕ → ℕ) (r B : ℕ) (S : Finset ℕ) : Bool :=
  if r = 0 then decide (S.card ≤ 1)
  else decide ((S.filter fun i ↦ ∃ a ∈ W, 2 * (m i * a) < sigmaSum (m i * a)).card ≤ 1 ∧
    S.card ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r))

/-- Correct even for zero rounds. The cutoff K never has to be evaluated. -/
theorem searchable_correct {W : Finset ℕ} {m : ℕ → ℕ}
    (ne : W.Nonempty) (pos : ∀ a ∈ W, 0 < a) (hm : Chain m)
    (K r B : ℕ) (S : Finset ℕ) :
    searchable W m r B S = true ↔ Flexible W m K r B S := by
  by_cases z : r = 0
  · subst r
    simp [searchable, Flexible]
  have e : (S.filter fun i ↦ ∃ a ∈ W, 2 * (m i * a) < sigmaSum (m i * a)) =
      failures W m S := by
    classical
    ext i
    simp [failures, Pass]
  rw [search_iff ne pos hm K r B S (by omega)]
  simp [searchable, z, e]

/-- Capacity four. A single failing input is allowed, but two cannot be told apart. -/
theorem failure_boundary (K : ℕ) :
    Flexible {3} (fun i ↦ 2^i) K 2 2 (range 3) ∧
    ¬ Flexible {3} (fun i ↦ 2^i) K 2 2 (range 4) := by
  have criterion := searchable_correct (singleton_nonempty 3) (by simp)
    (prime_chain Nat.prime_two) K 2 2
  rw [← criterion, ← criterion]
  decide +kernel

end DivisorWindow

/-! ## Sharp budgets for 32 powers of two -/

namespace DivisorWindow
open Finset Nat

/-- Powers of two stay below the threshold by exactly one. -/
theorem binary_deficit (i : ℕ) : sigmaSum (2^i)+1 = 2*(2^i) := by
  rw [← pow_succ']
  exact OddProbe.deficit i

/-- Exact threshold for the 32-input demonstration, for every prime cutoff. -/
theorem thirty_two (K : ℕ) :
    let feasible := fun r B ↦ Flexible {1} (fun i ↦ 2^i) K r B (range 32)
    (feasible 1 31 ∧ ¬ feasible 1 30) ∧
    (feasible 2 10 ∧ ¬ feasible 2 9) ∧
    (feasible 3 7 ∧ ¬ feasible 3 6) ∧
    (feasible 4 6 ∧ ¬ feasible 4 5) ∧
    (feasible 5 5 ∧ ¬ feasible 5 4) := by
  have live : Live {1} (fun i ↦ 2^i) (range 32) := by
    intro i _ _ _ _ a ha
    have e : a = 1 := mem_singleton.mp ha
    rw [e, mul_one]
    exact (Nat.le_succ _).trans (binary_deficit i).le
  have bound {r B : ℕ} (hr : 0 < r) :
      Flexible {1} (fun i ↦ 2^i) K r B (range 32) ↔
        32 ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) := by
    rw [optimal_rounds (singleton_nonempty _) (by simp) (prime_chain Nat.prime_two) K r B _
      hr, and_iff_right live, card_range]
  dsimp only
  simp only [bound (by decide : 0 < 1), bound (by decide : 0 < 2), bound (by decide : 0 < 3),
    bound (by decide : 0 < 4), bound (by decide : 0 < 5)]
  decide +kernel

end DivisorWindow

/-! ## Least odd multipliers for binary cuts -/

namespace DivisorWindow
open Finset Nat

/-- An odd multiplier separating two consecutive powers of two. -/
def BinaryCut (i v : ℕ) : Prop :=
  0 < v ∧ Rough 2 v ∧ Pass {1} (2^i*v) ∧ ¬ Pass {1} (2^(i+1)*v)

private lemma odd_rough (v : ℕ) : Rough 2 v ↔ v.Coprime 2 := by
  refine ⟨fun h => h 2 (by decide) le_rfl, ?_⟩
  intro h d hd le
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
  · simp
  · exact h

/-- The first cut is exceptional. Its least multiplier is a prime square. -/
theorem first_cut : IsLeast {v | BinaryCut 0 v} 9 := by
  constructor
  · change BinaryCut 0 9
    rw [BinaryCut, odd_rough]
    unfold Pass
    decide +kernel
  · intro v hv
    change BinaryCut 0 v at hv
    rw [BinaryCut, odd_rough] at hv
    by_contra! h
    have bound : ∀ n ∈ range 9, ¬(0 < n ∧ n.Coprime 2 ∧ Pass {1} (2^0*n) ∧
        ¬ Pass {1} (2^(0+1)*n)) := by unfold Pass; decide +kernel
    exact bound v (mem_range.mpr h) hv

private lemma pass_one (x : ℕ) : Pass {1} x ↔ ¬ Abundant x := by
  simp [Pass, sigmaSum, abundant_iff_sum_divisors]

/-- The comparison for odd primes is a threshold with equality on the passing side. -/
theorem prime_reading (i : ℕ) {p : ℕ} (hp : p.Prime) (co : p.Coprime 2) :
    Pass {1} (2^i*p) ↔ 2*2^i ≤ p+1 := by
  rw [pass_one, OddProbe.prime_test hp (coprime_two_left.mp co.symm), not_lt, pow_succ']

/-- At every later cut the first prime above the inclusive threshold is optimal
even among composite odd multipliers. -/
theorem least_cut {i : ℕ} (hi : 0 < i) :
    ∃ p, IsLeast {q : ℕ | q.Prime ∧ 2*2^i ≤ q+1} p ∧
      IsLeast {v | BinaryCut i v} p := by
  classical
  have big : 1 < (2:ℕ)^i := Nat.one_lt_pow hi.ne' (by decide)
  obtain ⟨q,hq,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*2^i-1) (by omega)
  have e : ∃ p : ℕ, p.Prime ∧ 2*2^i ≤ p+1 := ⟨q,hq,by omega⟩
  let p := Nat.find e
  obtain ⟨hp,ge⟩ : p.Prime ∧ 2*2^i ≤ p+1 := Nat.find_spec e
  have pq : p ≤ q := Nat.find_min' e ⟨hq,by omega⟩
  have co : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun dv => by
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega)
  refine ⟨p, ⟨⟨hp,ge⟩, by intro n h; exact Nat.find_min' e h⟩,
    ⟨⟨hp.pos,(odd_rough p).mpr co,(prime_reading i hp co).mpr ge,fun h => ?_⟩,?_⟩⟩
  · have lim := (prime_reading (i+1) hp co).mp h
    rw [pow_succ] at lim
    omega
  · intro v hv
    rcases hv with ⟨hv,rv,ok,bad⟩
    have nv : v ≠ 1 := by
      intro eq
      apply bad
      rw [eq,mul_one]
      simp only [Pass,mem_singleton,forall_eq,mul_one]
      exact (Nat.le_succ _).trans (binary_deficit (i+1)).le
    obtain ⟨s,hs,dv⟩ := Nat.exists_prime_and_dvd nv
    have cop := ((odd_rough v).mp rv).of_dvd_left dv
    have pk : Pass {1} (2^i*s) := by
      obtain ⟨d,ed⟩ := dv
      have hd : 0 < d := Nat.pos_of_mul_pos_left (ed ▸ hv : 0 < s*d)
      rw [ed, ← mul_assoc] at ok
      exact pass_factor (by simp) (Nat.mul_pos (by positivity) hs.pos) hd ok
    exact (Nat.find_min' e ⟨hs,(prime_reading i hs cop).mp pk⟩).trans (Nat.le_of_dvd hv dv)

end DivisorWindow

/-! ## Restricting the allowed multipliers -/

namespace DivisorWindow
open Finset Nat
variable {W S T : Finset ℕ} {m : ℕ → ℕ} {K r B : ℕ} {P : ℕ → Prop}

/-- Impose an extra restriction P on each individual multiplier. -/
def Restricted (W : Finset ℕ) (m : ℕ → ℕ) (K : ℕ) (P : ℕ → Prop) :
    ℕ → ℕ → Finset ℕ → Prop
  | 0, _, S => S.card ≤ 1
  | r+1, B, S => ∃ b ≤ B, ∃ f : Fin b → ℕ, (∀ t, 0 < f t ∧ Rough K (f t) ∧ P (f t)) ∧
      ∀ A : Finset (Fin b), Restricted W m K P r (B-b) (S.filter fun i ↦ hits W m f i = A)

/-- Every ordered pair admits an allowed test that separates it. -/
def Covers (W : Finset ℕ) (m : ℕ → ℕ) (K : ℕ) (P : ℕ → Prop) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∃ v, 0 < v ∧ Rough K v ∧ P v ∧
    Pass W (m i*v) ∧ ¬ Pass W (m j*v)

private lemma forget (pos : ∀ a ∈ W, 0 < a) (hm : Chain m)
    (h : Restricted W m K P r B S) : Flexible W m K r B S ∧ Covers W m K P S := by
  induction r generalizing B S with
  | zero =>
    exact ⟨h, fun i hi j hj lt ↦ False.elim (lt.ne (card_le_one.mp h i hi j hj))⟩
  | succ r ih =>
    rw [Restricted] at h
    obtain ⟨b,hb,f,hf,next⟩ := h
    rw [Flexible]
    refine ⟨⟨b,hb,f,fun t ↦ ⟨(hf t).1,(hf t).2.1⟩, fun A ↦ (ih (next A)).1⟩, ?_⟩
    intro i hi j hj lt
    by_cases e : hits W m f i = hits W m f j
    · exact (ih (next _)).2 i (mem_filter.mpr ⟨hi,e⟩) j (mem_filter.mpr ⟨hj,rfl⟩) lt
    · by_contra no
      apply e
      ext t
      rw [hit_iff, hit_iff]
      exact ⟨fun ok ↦ by
        by_contra fail
        exact no ⟨f t,(hf t).1,(hf t).2.1,(hf t).2.2,ok,fail⟩,
        pass_down pos hm (hf t).1 lt.le⟩

/-- Replace the last pass and first failure by one allowed separator.
A constant reading may be replaced by any legal test. -/
private lemma replace_test (pos : ∀ a ∈ W, 0 < a) (hm : Chain m)
    (one : P 1) (cov : Covers W m K P S) {v : ℕ} (hv : 0 < v) :
    ∃ u, 0 < u ∧ Rough K u ∧ P u ∧ ∀ i ∈ S, ∀ j ∈ S,
      (Pass W (m i*u) ↔ Pass W (m j*u)) → (Pass W (m i*v) ↔ Pass W (m j*v)) := by
  classical
  let L := S.filter fun i ↦ Pass W (m i*v)
  let R := S.filter fun i ↦ ¬Pass W (m i*v)
  by_cases mix : L.Nonempty ∧ R.Nonempty
  · let a := L.max' mix.1
    let b := R.min' mix.2
    obtain ⟨ha,yes⟩ := mem_filter.mp (max'_mem L mix.1)
    obtain ⟨hb,no⟩ := mem_filter.mp (min'_mem R mix.2)
    have lt : a < b := lt_of_not_ge fun le ↦ no (pass_down pos hm hv le yes)
    obtain ⟨u,hu,ru,pu,ok,fail⟩ := cov a ha b hb lt
    have eq i (hi : i ∈ S) : Pass W (m i*v) ↔ Pass W (m i*u) := by
      refine ⟨fun h ↦ pass_down pos hm hu (le_max' L i (mem_filter.mpr ⟨hi,h⟩)) ok, ?_⟩
      intro h
      by_contra bad
      exact fail (pass_down pos hm hu (min'_le R i (mem_filter.mpr ⟨hi,bad⟩)) h)
    exact ⟨u,hu,ru,pu,fun i hi j hj same ↦ (eq i hi).trans (same.trans (eq j hj).symm)⟩
  · refine ⟨1,by decide,fun _ _ _ ↦ Nat.coprime_one_left _,one,?_⟩
    have impl i (hi : i ∈ S) j (hj : j ∈ S) (yes : Pass W (m i*v)) : Pass W (m j*v) := by
      by_contra no
      exact mix ⟨⟨i,mem_filter.mpr ⟨hi,yes⟩⟩,⟨j,mem_filter.mpr ⟨hj,no⟩⟩⟩
    exact fun i hi j hj _ ↦ ⟨impl i hi j hj,impl j hj i hi⟩

/-- If the menu contains 1, then its only possible cost is losing a distinction.
When all pairs remain separable, even the same adaptive budget suffices. -/
theorem restricted_iff (pos : ∀ a ∈ W, 0 < a) (hm : Chain m) (one : P 1) :
    Restricted W m K P r B S ↔ Flexible W m K r B S ∧ Covers W m K P S := by
  refine ⟨forget pos hm, ?_⟩
  suffices lift : ∀ {T : Finset ℕ}, T ⊆ S → Flexible W m K r B S →
      Covers W m K P T → Restricted W m K P r B T from
    fun h ↦ lift (Subset.refl S) h.1 h.2
  induction r generalizing S B with
  | zero => exact fun sub h _ ↦ (card_le_card sub).trans h
  | succ r ih =>
    intro T sub h cov
    rw [Flexible] at h
    obtain ⟨b,hb,f,hf,next⟩ := h
    choose g hg using fun t ↦ replace_test pos hm one cov (hf t).1
    rw [Restricted]
    refine ⟨b,hb,g,fun t ↦ ⟨(hg t).1,(hg t).2.1,(hg t).2.2.1⟩,fun A ↦ ?_⟩
    let U := T.filter fun i ↦ hits W m g i = A
    have contained : ∃ D, U ⊆ S.filter fun i ↦ hits W m f i = D := by
      by_cases e : U.Nonempty
      · obtain ⟨j,hj⟩ := e
        obtain ⟨sj,ej⟩ := mem_filter.mp hj
        refine ⟨hits W m f j, ?_⟩
        intro i hi
        obtain ⟨si,ei⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨sub si, ?_⟩
        ext t
        rw [hit_iff, hit_iff]
        apply (hg t).2.2.2 i si j sj
        rw [← hit_iff, ← hit_iff,ei,ej]
      · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp e]⟩
    obtain ⟨D,hD⟩ := contained
    exact ih hD (next D) (fun i hi j hj ↦ cov i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)

end DivisorWindow

/-! ## A joint bound on size and test count -/

namespace DivisorWindow
open Finset Nat

private lemma covers_binary (S : Finset ℕ) (M : ℕ) :
    Covers {1} (fun i ↦ 2^i) 2 (· ≤ M) S ↔
    ∀ i j : ℕ, i ∈ S → j ∈ S → i < j →
      ∃ v ≤ M, Odd v ∧ ¬ Abundant (2^i*v) ∧ Abundant (2^j*v) := by
  constructor
  · intro h i j si sj lt
    obtain ⟨v,_,rv,vm,ok,bad⟩ := h i si j sj lt
    exact ⟨v,vm,coprime_two_left.mp ((odd_rough v).mp rv).symm,
      (pass_one _).mp ok,by simpa only [pass_one,not_not] using bad⟩
  · intro h i si j sj lt
    obtain ⟨v,vm,ov,ok,bad⟩ := h i j si sj lt
    exact ⟨v,by have := Nat.odd_iff.mp ov; omega,
      (odd_rough v).mpr ov.coprime_two_left.symm,vm,(pass_one _).mpr ok,
      fun yes ↦ (pass_one _).mp yes bad⟩

private lemma binary_search (S : Finset ℕ) {M r B : ℕ} (hm : 0 < M) (hr : 0 < r) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B S ↔
      S.card ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) ∧ Covers {1} (fun i ↦ 2^i) 2 (· ≤ M) S := by
  have live : Live {1} (fun i ↦ 2^i) S := by
    intro i _ _ _ _ a ha
    rw [mem_singleton.mp ha, mul_one]
    exact (Nat.le_succ _).trans (binary_deficit i).le
  rw [restricted_iff (by simp) (prime_chain Nat.prime_two) (show 1 ≤ M from hm),
    optimal_rounds (singleton_nonempty _) (by simp) (prime_chain Nat.prime_two) _ _ _ _ hr,
    and_iff_right live]

/-- The number of candidates fixes the budget. The second-largest exponent
and the possible presence of both 0 and 1 fix the multiplier threshold. -/
theorem sparse_search {S : Finset ℕ} {a b M r B : ℕ} (ha : a ∈ S) (hb : b ∈ S) (lt : a < b)
    (top : ∀ i ∈ S, i ≤ a ∨ i = b) (hm : 0 < M) (hr : 0 < r) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B S ↔
      S.card ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) ∧
      (0 ∈ S → 1 ∈ S → 9 ≤ M) ∧ ∃ p ≤ M, p.Prime ∧ Odd p ∧ 2^(a+1) ≤ p+1 := by
  rw [binary_search S hm hr, covers_binary, OddProbe.sparse_iff (S := (· ∈ S)) ha hb lt top]

/-- To separate a binary prefix it suffices to afford the first and last gaps. -/
theorem prefix_cuts {n M : ℕ} (hn : 0 < n) :
    Covers {1} (fun i ↦ 2^i) 2 (· ≤ M) (range (n+1)) ↔
      9 ≤ M ∧ ∃ p ≤ M, p.Prime ∧ 2^n ≤ p+1 := by
  have h := (OddProbe.separates_iff n M).trans (or_iff_right hn.ne')
  rw [covers_binary, ← h]
  simp only [mem_range]
  exact ⟨fun h i j ij jn ↦ h i j (by omega) (by omega) ij,
    fun h i j _ jn ij ↦ h i j ij (by omega)⟩

/-- Joint sharp bound on the number and size of odd probes. -/
theorem bounded_binary {n M r B : ℕ} (hn : 0 < n) (hm : 0 < M) (hr : 0 < r) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (range (n+1)) ↔
    n+1 ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) ∧
      9 ≤ M ∧ ∃ p ≤ M, p.Prime ∧ 2^n ≤ p+1 := by
  rw [binary_search _ hm hr, card_range, prefix_cuts hn]

/-- The 32-input cap is sharp for every feasible number of tests and rounds. -/
theorem thirty_two_bounded {r B M : ℕ} (hr : 0 < r) (hm : 0 < M) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (range 32) ↔
    32 ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) ∧ 2147483647 ≤ M := by
  rw [bounded_binary (n := 31) (by decide) hm hr, ← OddProbe.thirty_two,
    OddProbe.separates_iff, or_iff_right (by decide : 31 ≠ 0)]

end DivisorWindow

namespace DivisorWindow
open Nat Finset

/-- Raising the largest exponent can only help. The only possible change
is from the pair of inputs 1, 2 to 1, 2^c with c > 1. -/
theorem move_largest {S : Finset ℕ} {a b c M r B : ℕ} (ha : a ∈ S)
    (top : ∀ i ∈ S, i ≤ a) (ab : a < b) (bc : b < c) (hm : 0 < M) (hr : 0 < r) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (insert b S) ↔
      Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (insert c S) ∧ (b = 1 → 9 ≤ M) := by
  have step (x : ℕ) (hx : a < x) :=
    sparse_search (B := B) (S := insert x S) (a := a) (b := x)
      (by simp [ha]) (mem_insert_self _ _) hx
      (by simp only [mem_insert]; grind) hm hr
  have absent (x : ℕ) (hx : a < x) : x ∉ S := fun h ↦ hx.not_ge (top x h)
  have start : b = 1 → 0 ∈ S := fun h ↦ (show a = 0 by omega) ▸ ha
  rw [step b ab, step c (ab.trans bc), card_insert_of_notMem (absent b ab),
    card_insert_of_notMem (absent c (ab.trans bc))]
  simp only [mem_insert, show 0 ≠ b by omega, show 0 ≠ c by omega, show 1 ≠ c by omega, false_or]
  grind

/-- For the pair 1 and 2^c, one test is enough precisely at cap 9 when
c = 1 and at cap 3 otherwise. No amount of extra testing lowers the cap. -/
theorem first_pair {c M r B : ℕ} (hc : 0 < c) (hm : 0 < M) (hr : 0 < r) :
    Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B {0, c} ↔
      0 < B ∧ 3 ≤ M ∧ (c = 1 → 9 ≤ M) := by
  have budget : 2 ≤ (B/r+1)^(r-B%r) * (B/r+2)^(B%r) ↔ 0 < B := by
    constructor
    · contrapose!
      intro h
      simp [show B = 0 by omega]
    · intro pos
      rcases lt_or_ge B r with lt | ge
      · rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
        simp only [Nat.zero_add, one_pow, one_mul]
        exact Nat.one_lt_pow pos.ne' (show 1 < (2:ℕ) by decide)
      · have q : 0 < B/r := Nat.div_pos ge hr
        have h := Nat.one_lt_pow (show r - B%r ≠ 0 from (Nat.sub_pos_of_lt (Nat.mod_lt _ hr)).ne')
          (show 1 < B/r+1 by omega)
        exact h.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have primes : (∃ p ≤ M, p.Prime ∧ Odd p ∧ 2^(0+1) ≤ p+1) ↔ 3 ≤ M := by
    refine ⟨fun ⟨p, hp, pp, op, _⟩ ↦ ?_, fun h ↦ ⟨3, h, by decide, by decide, by decide⟩⟩
    have := pp.two_le
    have := Nat.odd_iff.mp op
    omega
  rw [sparse_search (a := 0) (b := c) (by simp) (by simp) hc (by simp) hm hr,
    card_pair hc.ne, budget, primes]
  simp [eq_comm, and_comm]

/-- The only gain from moving the top input farther away occurs for
1 versus 2, with a positive test budget and a cap from 3 through 8. -/
theorem move_gain {S : Finset ℕ} {a b c M r B : ℕ} (ha : a ∈ S)
    (top : ∀ i ∈ S, i ≤ a) (ab : a < b) (bc : b < c) (hm : 0 < M) (hr : 0 < r) :
    (Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (insert c S) ∧
      ¬ Restricted {1} (fun i ↦ 2^i) 2 (· ≤ M) r B (insert b S)) ↔
      b = 1 ∧ 0 < B ∧ 3 ≤ M ∧ M < 9 := by
  rw [move_largest ha top ab bc hm hr]
  by_cases eb : b = 1
  · have hS : S = {0} := by
      ext i
      rw [mem_singleton]
      constructor
      · intro hi
        have := top i hi
        omega
      · rintro rfl
        exact (show a = 0 by omega) ▸ ha
    rw [hS, Finset.pair_comm c 0, first_pair (by omega) hm hr]
    have nc : c ≠ 1 := by omega
    simp only [eb, nc, false_implies, true_implies, and_true]
    grind
  · simp [eb]

end DivisorWindow
