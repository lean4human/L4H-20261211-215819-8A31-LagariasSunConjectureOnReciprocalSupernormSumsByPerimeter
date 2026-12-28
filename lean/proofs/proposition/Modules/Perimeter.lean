import Mathlib
-- Adapted from the-omega-institute/trureturing SupernormSizeAsymptotic and PrimeBoundarySecondOrder, Apache-2.0, 49b80db273600c5489cb65a855de868e655ef5e2
import D5.S3.Arith.Robin.PriceRecord.QuantitativePrimeAbel
import D5.S3.Weil.Mertens.Third
noncomputable section
open Finset Filter Real
open D5.S3.Arith.Robin.PriceRecord
open scoped Topology BigOperators
namespace Perim
def partPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)
lemma partPrime_pos (k : ℕ) : 0 < partPrime k :=
  (Nat.prime_nth_prime (k - 1)).pos
lemma partPrime_top :
    Tendsto (fun n : ℕ => (partPrime n : ℝ)) atTop atTop := by
  have hp : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  exact hp.comp (tendsto_sub_atTop_nat 1)
lemma partPrime_count (n : ℕ) (hn : 0 < n) :
    QuantitativePrimeAbel.primeCount (partPrime n : ℝ) = n := by
  have hc : Nat.primeCounting (partPrime n) = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime,
      Nat.sub_add_cancel hn]
  simp only [QuantitativePrimeAbel.primeCount, Nat.floor_natCast, hc]
open D5.S3.Arith.Robin.PriceRecord.QuantitativePrimeAbel
lemma pi_normalized :
    Tendsto (fun x : ℝ => log x * primeCount x / x) atTop (𝓝 1) := by
  have hi := tendsto_log_atTop.const_div_atTop 1
  have hc1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (((hc1.add hi).add ((hi.pow 2).const_mul 2)).add
    ((hi.pow 3).const_mul 6)).add (prime_counting_four_terms.mul (hi.pow 4))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp only [countingPolynomial]
  field_simp [show x ≠ 0 by linarith, (log_pos hx).ne']
  ring

lemma partPrime_normalized :
    Tendsto (fun n : ℕ => (n : ℝ) * log (partPrime n) / partPrime n)
      atTop (𝓝 1) := by
  have h := pi_normalized.comp partPrime_top
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change log (partPrime n) *
    QuantitativePrimeAbel.primeCount
      (partPrime n : ℝ) / partPrime n = _
  rw [partPrime_count n hn]
  ring
lemma log_index_div_log_prime :
    Tendsto (fun n : ℕ => log (n : ℝ) / log (partPrime n)) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => log (partPrime n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp partPrime_top
  have hs : Tendsto (fun n : ℕ => log (log (partPrime n)) /
      log (partPrime n)) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.comp_tendsto hL).tendsto_div_nhds_zero
  have he : Tendsto (fun n : ℕ =>
      log ((n : ℝ) * log (partPrime n) / partPrime n) /
        log (partPrime n)) atTop (𝓝 0) :=
    (partPrime_normalized.log one_ne_zero).div_atTop hL
  have h := ((tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub hs).add he
  norm_num only [sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp1 : (1 : ℝ) < partPrime n := by
    exact_mod_cast (Nat.prime_nth_prime (n - 1)).one_lt
  have hp0 : (0 : ℝ) < partPrime n := lt_trans zero_lt_one hp1
  have hLp : 0 < log (partPrime n : ℝ) := log_pos hp1
  change 1 - log (log (partPrime n)) / log (partPrime n) +
    log ((n : ℝ) * log (partPrime n) / partPrime n) /
      log (partPrime n) = log (n : ℝ) / log (partPrime n)
  rw [log_div (mul_ne_zero hn0.ne' hLp.ne') hp0.ne', log_mul hn0.ne' hLp.ne']
  field_simp [hLp.ne']
  ring
lemma partPrime_log_ratio :
    Tendsto (fun n : ℕ => log (partPrime n) / log (n : ℝ)) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using log_index_div_log_prime.inv₀ one_ne_zero
lemma partPrime_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * log n / partPrime n) atTop (𝓝 1) := by
  have h := partPrime_normalized.mul log_index_div_log_prime
  norm_num only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hp1 : (1 : ℝ) < partPrime n := by
    exact_mod_cast (Nat.prime_nth_prime (n - 1)).one_lt
  have hLp : log (partPrime n : ℝ) ≠ 0 := (log_pos hp1).ne'
  change (n : ℝ) * log (partPrime n) / partPrime n *
    (log n / log (partPrime n)) = (n : ℝ) * log n / partPrime n
  field_simp [hLp]

def E (m : ℕ) : ℝ :=
  ∏ j ∈ Icc 1 m, (1 - (partPrime j : ℝ)⁻¹)⁻¹
lemma E_eq_prime_product {m : ℕ} (hm : 1 ≤ m) :
    E m = (∏ p ∈ Ioc 0 (partPrime m) with p.Prime,
      (1 - (1 : ℝ) / p))⁻¹ := by
  classical
  rw [← prod_inv_distrib]
  unfold E
  refine prod_bij (fun j _ => partPrime j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨partPrime_pos j, ?_⟩, Nat.prime_nth_prime (j - 1)⟩
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.sub_le_sub_right hjm 1)
  · intro i hi j hj hij
    have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
    have hi1 := (mem_Icc.mp hi).1
    have hj1 := (mem_Icc.mp hj).1
    omega
  · intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hp_le := (mem_Ioc.mp hpI).2
    have hp_nth : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
      Nat.nth_count hpp
    have hindex : Nat.primeCounting' p ≤ m - 1 := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      rw [hp_nth]
      exact hp_le
    refine ⟨Nat.primeCounting' p + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [partPrime, Nat.add_sub_cancel] using hp_nth
  · intro j hj
    simp only [one_div]
lemma E_log_limit :
    Tendsto (fun m : ℕ => E m / log m)
      atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have hne : ∀ᶠ x : ℝ in atTop,
      (exp (-eulerMascheroniConstant) / log x)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact inv_ne_zero (div_ne_zero (exp_ne_zero _) (log_pos hx).ne')
  have hraw := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Mertens.E₃.bound''.inv
  have hreal : Tendsto (fun x : ℝ =>
      (∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p))⁻¹ / log x)
      atTop (𝓝 (exp eulerMascheroniConstant)) := by
    have h := hraw.mul_const (exp eulerMascheroniConstant)
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    change ((∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p))⁻¹ /
      (exp (-eulerMascheroniConstant) / log x)⁻¹) *
        exp eulerMascheroniConstant = _
    rw [exp_neg]
    field_simp [(log_pos hx).ne', exp_ne_zero eulerMascheroniConstant]
  have h := (hreal.comp partPrime_top).mul partPrime_log_ratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hp1 : (1 : ℝ) < partPrime m := by
    exact_mod_cast (Nat.prime_nth_prime (m - 1)).one_lt
  have hLp : log (partPrime m : ℝ) ≠ 0 := (log_pos hp1).ne'
  change ((∏ p ∈ Ioc 0 ⌊(partPrime m : ℝ)⌋₊ with p.Prime,
    (1 - (1 : ℝ) / p))⁻¹ / log (partPrime m)) *
      (log (partPrime m) / log m) = E m / log m
  rw [Nat.floor_natCast, ← E_eq_prime_product (by omega : 1 ≤ m)]
  field_simp [hLp]

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) / log n⌋₊
lemma cutoff_scale_top :
    Tendsto (fun n : ℕ => (n : ℝ) / log n) atTop atTop := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n : ℕ in atTop, 0 < log (n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (log_pos hn1) (lt_trans zero_lt_one hn1)
  have hw := tendsto_nhdsWithin_iff.mpr ⟨h, hp⟩
  simpa only [Pi.inv_def, Function.comp_apply, id_eq, inv_div] using
    hw.inv_tendsto_nhdsGT_zero
lemma cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp cutoff_scale_top
lemma cutoff_ratio :
    Tendsto (fun n : ℕ => (cutoff n : ℝ) / ((n : ℝ) / log n)) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp cutoff_scale_top
lemma cutoff_small :
    Tendsto (fun n : ℕ => (cutoff n : ℝ) / n) atTop (𝓝 0) := by
  have h := cutoff_ratio.div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  dsimp
  field_simp [(log_pos hn1).ne', (lt_trans zero_lt_one hn1).ne']
lemma cutoff_log_ratio :
    Tendsto (fun n : ℕ => log (cutoff n) / log n) atTop (𝓝 1) := by
  have hlogn := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have herror := (cutoff_ratio.log one_ne_zero).div_atTop hlogn
  have hloglog := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogn
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub hloglog).add herror
  norm_num only [sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), cutoff_top.eventually_ge_atTop 1]
    with n hn hc
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hc0 : (0 : ℝ) < cutoff n := by exact_mod_cast (by omega : 0 < cutoff n)
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have hL : 0 < log (n : ℝ) := log_pos hn1
  change 1 - log (log (n : ℝ)) / log n +
    log ((cutoff n : ℝ) / ((n : ℝ) / log n)) / log n = _
  rw [log_div hc0.ne' (div_pos hn0 hL).ne', log_div hn0.ne' hL.ne']
  field_simp [hL.ne']
  ring

def occupationWeight (m : ℕ) (x : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, (partPrime (i.val + 1) : ℝ)⁻¹ ^ x i
def occupationBox (m L : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ => range L)
lemma occupationWeight_nonneg (m : ℕ) (x : Fin m → ℕ) :
    0 ≤ occupationWeight m x := by
  exact Finset.prod_nonneg fun _ _ => by positivity
lemma box_mass_product (m L : ℕ) :
    (∑ x ∈ occupationBox m L, occupationWeight m x) =
      ∏ i : Fin m, ∑ r ∈ range L, (partPrime (i.val + 1) : ℝ)⁻¹ ^ r := by
  exact (Finset.prod_univ_sum (fun _ : Fin m => range L)
    (fun i r => (partPrime (i.val + 1) : ℝ)⁻¹ ^ r)).symm
lemma prime_reciprocal_lt_one (k : ℕ) :
    (partPrime k : ℝ)⁻¹ < 1 := by
  have hp : (1 : ℝ) < partPrime k := by
    exact_mod_cast (Nat.prime_nth_prime (k - 1)).one_lt
  exact inv_lt_one_of_one_lt₀ hp
lemma box_mass_limit (m : ℕ) :
    Tendsto (fun L => ∑ x ∈ occupationBox m L, occupationWeight m x) atTop
      (𝓝 (∏ i : Fin m, (1 - (partPrime (i.val + 1) : ℝ)⁻¹)⁻¹)) := by
  simp_rw [box_mass_product]
  apply tendsto_finsetProd
  intro i _
  exact (hasSum_geometric_of_lt_one (by positivity)
    (prime_reciprocal_lt_one _)).tendsto_sum_nat
lemma E_eq_fin (m : ℕ) :
    E m = ∏ i : Fin m, (1 - (partPrime (i.val + 1) : ℝ)⁻¹)⁻¹ := by
  calc
    E m = ∏ j ∈ range m, (1 - (partPrime (j + 1) : ℝ)⁻¹)⁻¹ := by
      rw [E, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
      simp [Nat.add_comm]
    _ = _ := Finset.prod_range _
lemma geometric_partial (k L : ℕ) :
    (∑ r ∈ range L, (partPrime k : ℝ)⁻¹ ^ r) ≤
      (1 - (partPrime k : ℝ)⁻¹)⁻¹ := by
  exact sum_le_hasSum (range L) (fun r _ => by positivity)
    (hasSum_geometric_of_lt_one (by positivity) (prime_reciprocal_lt_one k))


/- Tilt each part by three halves. Every local geometric sum is bounded by the square of its original mass. -/
def len {m : ℕ} (x : Fin m → ℕ) := ∑ i, x i

lemma tilted (m L : ℕ) :
    ∑ x ∈ occupationBox m L, occupationWeight m x * (3/2 : ℝ)^len x ≤ E m ^ 2 := by
  rw [E_eq_fin, ← Finset.prod_pow]
  have he (x : Fin m → ℕ) : occupationWeight m x * (3/2 : ℝ)^len x =
      ∏ i : Fin m, ((partPrime (i.val + 1) : ℝ)⁻¹ * (3/2)) ^ x i := by
    simp only [occupationWeight, len, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [occupationBox, ← Finset.prod_univ_sum (fun _ : Fin m => range L)
    (fun i r => ((partPrime (i.val + 1) : ℝ)⁻¹ * (3/2)) ^ r)]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _; exact sum_nonneg (fun r _ => by positivity)
  intro i _
  let a := (partPrime (i.val+1) : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1/2 := by
    rw [one_div]
    apply inv_anti₀ (by norm_num)
    exact_mod_cast (Nat.prime_nth_prime (i.val + 1 - 1)).two_le
  have hc : a * (3/2) < 1 := by linarith
  refine le_trans (sum_le_hasSum (range L) (fun r _ => pow_nonneg (mul_nonneg ha (by norm_num)) r)
    (hasSum_geometric_of_lt_one (mul_nonneg ha (by norm_num)) hc)) ?_
  change (1 - a * (3/2))⁻¹ ≤ ((1-a)⁻¹)^2
  rw [inv_pow]
  apply inv_anti₀ (by nlinarith : 0 < (1-a)^2)
  nlinarith

def err (m k : ℕ) := (2/3 : ℝ)^k * E m ^ 2

lemma tail (m L k : ℕ) :
    ∑ x ∈ (occupationBox m L).filter (fun x => k < len x), occupationWeight m x ≤ err m k := by
  unfold err
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted m L) (by positivity : (0:ℝ) ≤ (2/3)^k))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun x _ _ => mul_nonneg (by positivity) (mul_nonneg (occupationWeight_nonneg _ _) (by positivity))))
  intro x hx
  have h := (mem_filter.mp hx).2
  have he : (2/3 : ℝ)^k * (occupationWeight m x * (3/2)^k) = occupationWeight m x := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  exact he.ge.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) h.le) (occupationWeight_nonneg _ _)) (by positivity))

/- Multiplicities of positive parts and the reciprocal prime product. -/
def vec {m : ℕ} (x : Fin m → ℕ) : Multiset ℕ :=
  (Finsupp.equivFunOnFinite.symm x).toMultiset.map fun i => i.val + 1

def coords (m : ℕ) (w : Multiset ℕ) : Fin m → ℕ := fun i => w.count (i.val+1)

lemma coords_vec {m : ℕ} (x : Fin m → ℕ) : coords m (vec x) = x := by
  funext i
  have hi : Function.Injective (fun j : Fin m => j.val+1) :=
    fun a b h => Fin.ext (Nat.succ.inj h)
  exact (Multiset.count_map_eq_count' _ _ hi i).trans (Finsupp.count_toMultiset _ _)

lemma card_vec {m : ℕ} (x : Fin m → ℕ) : (vec x).card = len x := by
  rw [vec, Multiset.card_map, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (by simp)]
  rfl

lemma mem_vec {m : ℕ} {x : Fin m → ℕ} {d : ℕ} (h : d ∈ vec x) : 0 < d ∧ d ≤ m := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Nat.succ_pos _, i.isLt⟩

lemma vec_coords {m : ℕ} {w : Multiset ℕ} (hw : ∀ d ∈ w, 0 < d ∧ d ≤ m) :
    vec (coords m w) = w := by
  apply Multiset.ext.mpr
  intro d
  by_cases hd : 0 < d ∧ d ≤ m
  · have h := congrFun (coords_vec (coords m w)) ⟨d-1, by omega⟩
    simpa only [coords, Nat.sub_add_cancel hd.1] using h
  · rw [Multiset.count_eq_zero.mpr (fun h => hd (mem_vec h)),
      Multiset.count_eq_zero.mpr (fun h => hd (hw d h))]

def pp (k : ℕ) := if k = 0 then 1 else partPrime k
def wt (w : Multiset ℕ) : ℝ := 1 / ((w.map pp).prod : ℝ)

lemma wt_vec {m : ℕ} (x : Fin m → ℕ) : wt (vec x) = occupationWeight m x := by
  rw [wt, vec, Multiset.map_map, Finset.prod_multiset_map_count]
  simp only [Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset]
  change (1:ℝ) / ((Finsupp.equivFunOnFinite.symm x).prod
    (fun i k => pp (i.val+1) ^ k) : ℕ) = _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [occupationWeight, pp, Finset.prod_inv_distrib, inv_pow]

def peak (w : Multiset ℕ) := w.toFinset.sup id

lemma peak_add {a : ℕ} {w : Multiset ℕ} (h : ∀ d ∈ w, d ≤ a) :
    peak (a ::ₘ w) = a := by
  rw [peak, Multiset.toFinset_cons, sup_insert]
  exact sup_eq_left.mpr (Finset.sup_le (fun d hd => h d (Multiset.mem_toFinset.mp hd)))

abbrev P (n : ℕ) := Σ k : Fin (n*n+1), k.val.Partition
def ok {n : ℕ} (p : P n) := (if p.1.val = 0 then 1 else peak p.2.parts + p.2.parts.card - 1) = n
def good (n : ℕ) : Finset (P n) := by classical exact univ.filter ok

lemma Pext {n : ℕ} {p q : P n} (h : p.2.parts = q.2.parts) : p = q := by
  rcases p with ⟨k, p⟩
  rcases q with ⟨l, q⟩
  have hkl : k = l := by
    apply Fin.ext
    simpa only [p.parts_sum, q.parts_sum] using congrArg Multiset.sum h
  subst l
  have hpq : p = q := Nat.Partition.ext h
  subst q
  rfl

/- Remove one maximum. Its value is determined by the residual length, even in a tie. -/
def rest {n : ℕ} (p : P n) := p.2.parts.erase (peak p.2.parts)
def code {n : ℕ} (p : P n) := coords n (rest p)

lemma decode {n : ℕ} (hn : 2 ≤ n) {p : P n} (hp : p ∈ good n) :
    vec (code p) = rest p ∧ len (code p) < n ∧
    p.2.parts = (n - len (code p)) ::ₘ vec (code p) := by
  classical
  have ho : ok p := (mem_filter.mp hp).2
  unfold ok at ho
  split at ho
  · omega
  next hnz =>
    have hne : p.2.parts.toFinset.Nonempty := by
      by_contra he
      have hz : p.2.parts = 0 := by simpa using not_nonempty_iff_eq_empty.mp he
      exact hnz (by rw [← p.2.parts_sum, hz, Multiset.sum_zero])
    have ha : peak p.2.parts ∈ p.2.parts := by
      simpa [peak] using (Finset.sup_mem_of_nonempty (f := id) hne)
    have hpos := p.2.parts_pos ha
    have he : peak p.2.parts ::ₘ rest p = p.2.parts := Multiset.cons_erase ha
    have hc := congrArg Multiset.card he
    rw [Multiset.card_cons] at hc
    have hv : vec (code p) = rest p := by
      apply vec_coords
      intro d hd
      have hd' : d ∈ p.2.parts := Multiset.mem_of_mem_erase hd
      have hle : d ≤ peak p.2.parts := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hd')
      exact ⟨p.2.parts_pos hd', by omega⟩
    have hl := card_vec (code p)
    rw [hv] at hl
    refine ⟨hv, by omega, ?_⟩
    rw [hv, show n - len (code p) = peak p.2.parts by omega]
    exact he.symm

lemma sumBound (w : Multiset ℕ) (n : ℕ) (hw : ∀ d ∈ w, d ≤ n) :
    w.sum ≤ w.card * n := by
  induction w using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun d hd => hw d (Multiset.mem_cons_of_mem hd)))
      (hw a (Multiset.mem_cons_self _ _))

lemma attachPart {n m : ℕ} (hn : 2 ≤ n) (hm : 2*m ≤ n)
    (x : Fin m → ℕ) (hx : len x ≤ m) :
    ∃ p ∈ good n, rest p = vec x ∧ p.2.parts = (n - len x) ::ₘ vec x := by
  let a := n - len x
  let w := a ::ₘ vec x
  have ha : 0 < a := by unfold a; omega
  have hu : ∀ d ∈ vec x, d ≤ a := by
    intro d hd
    have := (mem_vec hd).2
    unfold a
    omega
  have hpeak : peak w = a := peak_add hu
  have hw : w.card = len x + 1 := by unfold w; rw [ Multiset.card_cons, card_vec]
  have hs : w.sum ≤ n*n := by
    apply (sumBound w n ?_).trans (Nat.mul_le_mul_right n (by omega))
    intro d hd
    have hd' : d ≤ peak w := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hd)
    rw [hpeak] at hd'
    unfold a at hd'
    omega
  have ht : w.sum ≠ 0 := by simp [w, ha.ne']
  have hp : ∀ {d}, d ∈ w → 0 < d := by
    intro d hd
    rcases Multiset.mem_cons.mp hd with rfl | h
    · exact ha
    · exact (mem_vec h).1
  let p : P n := ⟨⟨w.sum, by omega⟩, ⟨w, hp, rfl⟩⟩
  refine ⟨p, ?_, ?_, rfl⟩
  · classical
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change (if w.sum = 0 then 1 else peak w + w.card - 1) = n
    rw [ite_eq_right ht, hpeak, hw]
    unfold a
    omega
  · change w.erase (peak w) = vec x
    rw [hpeak]
    simp [w]

lemma wt_add (a : ℕ) (ha : 0 < a) {m : ℕ} (x : Fin m → ℕ) :
    wt (a ::ₘ vec x) = occupationWeight m x / partPrime a := by
  rw [← wt_vec]
  simp [wt, pp, ha.ne', div_eq_mul_inv, mul_comm]

/- Short vectors fit below the new maximum. For the upper estimate all long vectors are charged to the tilted tail. -/
def W (n : ℕ) := ∑ p ∈ good n, wt p.2.parts

lemma monoPP : Monotone partPrime := by
  intro a b h
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)

lemma lower {n m : ℕ} (hn : 2 ≤ n) (hm : 2*m ≤ n) :
    (E m - err m m) / partPrime n ≤ W n := by
  classical
  rw [E_eq_fin]
  apply le_of_tendsto ((box_mass_limit m).sub_const (err m m) |>.div_const (partPrime n : ℝ))
  filter_upwards with L
  let s := (occupationBox m L).filter (fun x => len x ≤ m)
  have he : (∑ x ∈ occupationBox m L, occupationWeight m x) - err m m ≤
      ∑ x ∈ s, occupationWeight m x := by
    have h := sum_filter_add_sum_filter_not (occupationBox m L)
      (fun x => len x ≤ m) (occupationWeight m)
    simp only [not_le] at h
    exact sub_le_iff_le_add.mpr (h.ge.trans (add_le_add le_rfl (tail m L m)))
  choose f hf using (fun x : s => attachPart hn hm x.val (mem_filter.mp x.property).2)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hv := (hf x).2.1.symm.trans ((congrArg rest h).trans (hf y).2.1)
    simpa only [coords_vec] using congrArg (coords m) hv
  refine (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ partPrime n)).trans ?_
  rw [sum_div, ← sum_coe_sort]
  unfold W
  apply sum_le_sum_of_injOn f hi.injOn (by intro y hy; obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact (hf x).1)
  · intro x _
    have hx := (mem_filter.mp x.property).2
    rw [(hf x).2.2, wt_add _ (by omega)]
    apply div_le_div_of_nonneg_left (occupationWeight_nonneg _ _)
    · exact_mod_cast partPrime_pos _
    · exact_mod_cast monoPP (Nat.sub_le n (len x.val))
  · intro p _ _
    unfold wt
    positivity

lemma box_le (n L : ℕ) : ∑ x ∈ occupationBox n L, occupationWeight n x ≤ E n := by
  rw [box_mass_product, E_eq_fin]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    (fun _ _ => geometric_partial _ _)

lemma upper {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    W n ≤ E n / partPrime (n-m) + err n m := by
  classical
  have hi : Set.InjOn (@code n) (↑(good n)) := by
    intro p hp q hq he
    apply Pext
    rw [(decode hn hp).2.2, (decode hn hq).2.2, he]
  have hc : Set.MapsTo (@code n) (↑(good n)) (↑(occupationBox n n)) := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    exact lt_of_le_of_lt (single_le_sum (f := code p) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (decode hn hp).2.1
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (box_le n n)
    (by positivity : (0:ℝ) ≤ partPrime (n-m))) (tail n n m))
  rw [sum_div, sum_filter, ← sum_add_distrib]
  unfold W
  apply sum_le_sum_of_injOn code hi (by intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hc hx)
  · intro p hp
    have h := (decode hn hp).2.1
    rw [(decode hn hp).2.2, wt_add _ (by omega)]
    have hpos := occupationWeight_nonneg n (code p)
    split
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact div_le_self hpos (by exact_mod_cast partPrime_pos (n - len (code p)))
    · rw [add_zero]
      apply div_le_div_of_nonneg_left hpos
      · exact_mod_cast partPrime_pos _
      · exact_mod_cast monoPP (show n-m ≤ n-len (code p) by omega)
  · intro x _ _
    have := occupationWeight_nonneg n x
    split <;> positivity

/- The cutoff exceeds the square root eventually, so exponential decay absorbs the cubic factor. -/
lemma small : ∀ᶠ n : ℕ in atTop, 2*cutoff n ≤ n := by
  filter_upwards [cutoff_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_ge_atTop (1:ℕ)] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht := (div_lt_iff₀ hn').mp h
  exact_mod_cast (show (2:ℝ)*cutoff n ≤ n by linarith)

lemma cubic : Tendsto (fun n : ℕ => (n:ℝ)^3 * (2/3:ℝ)^cutoff n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 6 (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)).comp cutoff_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [cutoff_log_ratio.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    eventually_ge_atTop (2:ℕ), cutoff_top.eventually_ge_atTop 1] with n hh hn hc
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hc' : (0:ℝ) < cutoff n := by exact_mod_cast hc
  have ht := (lt_div_iff₀ (log_pos hn')).mp hh
  have he : (n:ℝ) ≤ (cutoff n : ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num
    linarith
  change _ ≤ (cutoff n:ℝ)^6 * (2/3:ℝ)^cutoff n
  rw [show 6 = 2*3 by rfl, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)

lemma cutoffE : Tendsto (fun n : ℕ => E (cutoff n) / log n)
    atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have h := (E_log_limit.comp cutoff_top).mul cutoff_log_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [cutoff_top.eventually_ge_atTop 2] with n hn
  have hp := log_pos (show (1:ℝ) < cutoff n by exact_mod_cast (show 1 < cutoff n by omega))
  dsimp
  field_simp [hp.ne']

lemma errLimit (f : ℕ → ℕ) (hf : Tendsto (fun n : ℕ => E (f n) / log n)
    atTop (𝓝 (exp eulerMascheroniConstant))) :
    Tendsto (fun n : ℕ => (n:ℝ)*err (f n) (cutoff n)) atTop (𝓝 0) := by
  have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := cubic.mul ((hf.mul hl).pow 2)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  dsimp [err]
  field_simp [(log_pos hn').ne', (zero_lt_one.trans hn').ne']

/- The shifted prime index and the original one have the same leading asymptotic. -/
def gap (n : ℕ) := n - cutoff n

lemma gap_top : Tendsto gap atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [small, eventually_ge_atTop (2*b)] with n h hn
  unfold gap
  omega

lemma gap_ratio : Tendsto (fun n : ℕ => (gap n:ℝ)/n) atTop (𝓝 1) := by
  have h := cutoff_small.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [small, eventually_ge_atTop (1:ℕ)] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [gap, Nat.cast_sub (by omega), sub_div, div_self hn'.ne']

lemma gap_log : Tendsto (fun n : ℕ => log (gap n) / log n) atTop (𝓝 1) := by
  have h := ((gap_ratio.log one_ne_zero).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [gap_top.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)] with n hg hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hg' : (0:ℝ) < gap n := by exact_mod_cast hg
  simp only [Function.comp_apply]
  rw [log_div hg'.ne' (zero_lt_one.trans hn').ne', sub_div, div_self (log_pos hn').ne']
  ring

lemma gap_prime : Tendsto (fun n : ℕ => (n:ℝ)*log n / partPrime (gap n)) atTop (𝓝 1) := by
  have h := (partPrime_asymptotic.comp gap_top).div (gap_ratio.mul gap_log) (by norm_num)
  norm_num only [one_mul, div_one] at h
  apply h.congr'
  filter_upwards [gap_top.eventually_ge_atTop 2] with n hg
  have hg' : (1:ℝ) < gap n := by exact_mod_cast (show 1 < gap n by omega)
  dsimp
  field_simp [(zero_lt_one.trans hg').ne', (log_pos hg').ne']

lemma mainTerm (f g : ℕ → ℕ) (hf : Tendsto (fun n : ℕ => E (f n) / log n)
    atTop (𝓝 (exp eulerMascheroniConstant)))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*log n / partPrime (g n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(E (f n) / partPrime (g n))) atTop
      (𝓝 (exp eulerMascheroniConstant)) := by
  have h := hf.mul hg
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  field_simp [(log_pos hn').ne']

theorem result : Tendsto (fun n : ℕ => (n:ℝ)*W n) atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have lo := (mainTerm cutoff id cutoffE partPrime_asymptotic).sub (errLimit cutoff cutoffE)
  have hi := (mainTerm id gap E_log_limit gap_prime).add (errLimit id E_log_limit)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [small, eventually_ge_atTop (2:ℕ)] with n h hn
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (lower hn h)
    rw [sub_div]
    exact sub_le_sub_left (div_le_self (by unfold err; positivity)
      (show (1:ℝ) ≤ partPrime n by exact_mod_cast partPrime_pos n)) _
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (upper hn (cutoff n)) (by positivity)

end Perim
end
