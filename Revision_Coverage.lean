import Revision_Correspondence

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

theorem paper_step_price_path (E : Economy) (P : PriceSystem E) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (h10 : 0 ≤ theta1) (h11 : theta1 ≤ 1) (ha : 0 < a) (hr : E.rho < 1) :
    (∀ t, 0 ≤ t → t < E.T - E.cStar theta0 theta1 →
      actualRatio P (E.G theta1) (E.exactStepStock theta0 theta1 (fun e => e ^ a) t) =
      priceRatio E.eta E.rho E.lam (E.G theta1) (E.exactStepStock theta0 theta1 (fun e => e ^ a) t)) ∧
    Tendsto (fun t => actualRatio P (E.G theta1)
      (E.exactStepStock theta0 theta1 (fun e => e ^ a) t))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) atTop := by
  exact ⟨fun t _ ht => actual_ratio_eq E P _ _ (E.G_pos h10 h11)
    (step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht),
    paper_step_price_limit E P theta0 theta1 a h0 h1 h10 h11 ha hr⟩

theorem paper_branch_log_sensitivity (E : Economy) (C p theta : ℝ)
    (hC : 0 < C) (hp : 0 < p) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (hk : E.LG ≤ E.KAI) (hr : E.rho < 1) :
    HasDerivAt
      (fun t => Real.log (priceRatio E.eta E.rho E.lam (E.G t) (branchStock C p t)))
      ((1 - E.rho) * ((E.KAI - E.LG) / E.G theta + p / (1 - theta))) theta ∧
    0 < (1 - E.rho) * ((E.KAI - E.LG) / E.G theta + p / (1 - theta)) := by
  exact ⟨branch_log_derivative E C p theta hC ht0 ht1,
    branch_log_derivative_pos E p theta hp ht0 ht1 hk hr⟩

theorem smooth_promotion_min (E : Economy) (b e : ℝ) (hb : 0 < b) (he : 0 < e) :
    E.gSmooth b e = min ((e / E.tauStar) ^ b) 1 := by
  unfold Economy.gSmooth
  by_cases h : E.tauStar ≤ e
  · rw [if_pos h, min_eq_right (Real.one_le_rpow ((one_le_div E.tauStar_pos).mpr h) hb.le)]
  · rw [if_neg h, min_eq_left
      (Real.rpow_le_one (div_pos he E.tauStar_pos).le
        ((div_le_one E.tauStar_pos).mpr (le_of_not_ge h)) hb.le)]

theorem paper_learning_smooth_floor (E : Economy) (chi a b t : ℝ)
    (hchi : 0 < chi) (hb : 0 < b) :
    learningTimeStock E chi (fun _ => 1) (E.gSmooth b) (fun e => e ^ a) t =
      E.nu * E.Ts * (chi * E.Tj) ^ a * min ((chi * E.Tj / E.tauStar) ^ b) 1 ∧
    0 < E.nu * E.Ts * (chi * E.Tj) ^ a * min ((chi * E.Tj / E.tauStar) ^ b) 1 := by
  constructor
  · rw [learning_stationary_stock, learning_experience_at_one,
      smooth_promotion_min E b (chi * E.Tj) hb (mul_pos hchi E.Tj_pos)]
    ring
  · exact learning_smooth_endpoint_pos E chi a b hchi

theorem paper_cobb_marginals (E : Economy) (P : PriceSystem E) (G V : ℝ)
    (hr : E.rho = 0) (hG : 0 < G) (hV : 0 < V) :
    P.wG G V = E.eta * G ^ (E.eta - 1) * (E.lam * V) ^ (1 - E.eta) ∧
    P.wV G V = (1 - E.eta) * G ^ E.eta * E.lam ^ (1 - E.eta) * V ^ (-E.eta) := by
  have hg := cobb_generation_share_derived P.F E.eta E.lam G V (P.wG G V)
    (P.cobb hr) (P.generation G V hG hV) hG hV
  have hv := cobb_verification_share_derived P.F E.eta E.lam G V (P.wV G V)
    (P.cobb hr) (P.verification G V hG hV) E.lam_pos hG hV
  constructor
  · apply mul_right_cancel₀ (ne_of_gt hG)
    rw [hg, P.cobb hr G V hG hV, Real.rpow_sub_one (ne_of_gt hG)]
    field_simp
  · apply mul_right_cancel₀ (ne_of_gt hV)
    rw [hv, P.cobb hr G V hG hV, Real.mul_rpow E.lam_pos.le hV.le]
    rw [show 1 - E.eta = -E.eta + 1 by ring,
      Real.rpow_add hV, Real.rpow_one]
    ring

theorem paper_marginal_limits (E : Economy) (P : PriceSystem E) (G : ℝ)
    (hG : 0 < G) (hr1 : E.rho < 1) :
    (E.rho < 0 →
      Tendsto (P.wV G) (𝓝[>] 0) (𝓝 (E.lam * (1 - E.eta) ^ (1 / E.rho))) ∧
      Tendsto (P.wG G) (𝓝[>] 0) (𝓝 0)) ∧
    (E.rho = 0 →
      Tendsto (P.wV G) (𝓝[>] 0) atTop ∧ Tendsto (P.wG G) (𝓝[>] 0) (𝓝 0)) ∧
    (0 < E.rho →
      Tendsto (P.wV G) (𝓝[>] 0) atTop ∧
      Tendsto (P.wG G) (𝓝[>] 0) (𝓝 (E.eta ^ (1 / E.rho)))) := by
  have hcesG : E.rho ≠ 0 → (P.wG G) =ᶠ[𝓝[>] 0] cesMarginalG E.eta E.rho E.lam G := by
    intro hr
    filter_upwards [self_mem_nhdsWithin] with V hV
    exact (ces_marginals_match P.F E.eta E.rho E.lam G V (P.wG G V) (P.wV G V)
      (P.ces hr) (P.generation G V hG hV) (P.verification G V hG hV)
      E.eta_pos E.eta_lt_one E.lam_pos hG hV hr).1
  have hcesV : E.rho ≠ 0 → (P.wV G) =ᶠ[𝓝[>] 0] cesMarginalV E.eta E.rho E.lam G := by
    intro hr
    filter_upwards [self_mem_nhdsWithin] with V hV
    exact (ces_marginals_match P.F E.eta E.rho E.lam G V (P.wG G V) (P.wV G V)
      (P.ces hr) (P.generation G V hG hV) (P.verification G V hG hV)
      E.eta_pos E.eta_lt_one E.lam_pos hG hV hr).2
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    exact ⟨(negative_marginal_verification_limit E.eta E.rho E.lam G E.eta_pos E.eta_lt_one E.lam_pos hG hr).congr' (hcesV (ne_of_lt hr)).symm,
      (negative_marginal_generation_limit E.eta E.rho E.lam G E.eta_pos E.eta_lt_one E.lam_pos hG hr).congr' (hcesG (ne_of_lt hr)).symm⟩
  · intro hr
    constructor
    · apply (cobb_marginal_verification_limit E.eta E.lam G E.eta_pos E.eta_lt_one E.lam_pos hG).congr'
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact (paper_cobb_marginals E P G V hr hG hV).2.symm
    · apply (cobb_marginal_generation_limit E.eta E.lam G E.eta_lt_one).congr'
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact (paper_cobb_marginals E P G V hr hG hV).1.symm
  · intro hr
    exact ⟨(positive_marginal_verification_limit E.eta E.rho E.lam G E.eta_pos E.eta_lt_one E.lam_pos hG hr hr1).congr' (hcesV (ne_of_gt hr)).symm,
      (positive_marginal_generation_limit E.eta E.rho E.lam G E.eta_pos E.lam_pos hG hr hr1).congr' (hcesG (ne_of_gt hr)).symm⟩

theorem paper_aggregation_below_one {ι α : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : α → ι → ℝ) (j : ι) (hj : j ∈ s)
    (sigma : ℝ) (hs0 : 0 < sigma) (hs1 : sigma < 1)
    (l : Filter α) (hw : ∀ i ∈ s, 0 < w i)
    (hy : ∀ᶠ t in l, ∀ i ∈ s, 0 < y t i)
    (hjlim : Tendsto (fun t => y t j) l (𝓝 0)) :
    (sigma - 1) / sigma < 0 ∧
    Tendsto (fun t =>
      (∑ i ∈ s, w i * (y t i) ^ ((sigma - 1) / sigma)) ^
        (1 / ((sigma - 1) / sigma))) l (𝓝 0) := by
  have hq : (sigma - 1) / sigma < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hs1) hs0
  exact ⟨hq, negative_aggregate_zero_limit s w y j hj _ hq l hw hy hjlim⟩

theorem paper_efficiency_sensitivity
    (eta rho t lam' generation' stock' : ℝ)
    (lam generation stock wG wV : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hCES : ∀ᶠ x in 𝓝 t, rho ≠ 0 → Economy.IsCES (F x) eta rho (lam x))
    (hCD : ∀ᶠ x in 𝓝 t, rho = 0 → Economy.IsCobbDouglas (F x) eta (lam x))
    (hwG : ∀ᶠ x in 𝓝 t, HasDerivAt (fun G => F x G (stock x)) (wG x) (generation x))
    (hwV : ∀ᶠ x in 𝓝 t, HasDerivAt (fun V => F x (generation x) V) (wV x) (stock x))
    (hl : HasDerivAt lam lam' t) (hg : HasDerivAt generation generation' t)
    (hv : HasDerivAt stock stock' t)
    (hl0 : 0 < lam t) (hg0 : 0 < generation t) (hv0 : 0 < stock t) :
    HasDerivAt (fun x => Real.log (wV x / wG x))
      (rho * (lam' / lam t) +
        (1 - rho) * (generation' / generation t - stock' / stock t)) t := by
  apply (price_ratio_log_derivative eta rho t lam' generation' stock' lam generation stock
    heta heta1 hl hg hv hl0 hg0 hv0).congr_of_eventuallyEq
  filter_upwards [hl.continuousAt.eventually (Ioi_mem_nhds hl0),
    hg.continuousAt.eventually (Ioi_mem_nhds hg0),
    hv.continuousAt.eventually (Ioi_mem_nhds hv0), hCES, hCD, hwG, hwV]
    with x hxL hxG hxV hxCES hxCD hxwG hxwV
  congr 1
  by_cases hr : rho = 0
  · rw [hr]
    exact cobb_price_ratio_derived (F x) eta (lam x) (generation x) (stock x) (wG x) (wV x)
      (hxCD hr) hxwG hxwV heta hxL hxG hxV
  · exact ces_price_ratio_derived (F x) eta rho (lam x) (generation x) (stock x) (wG x) (wV x)
      (hxCES hr) hxwG hxwV heta heta1 hxL hxG hxV hr

theorem generation_price_positive (E : Economy) (P : PriceSystem E) (G V : ℝ)
    (hG : 0 < G) (hV : 0 < V) : 0 < P.wG G V := by
  by_cases hr : E.rho = 0
  · rw [(paper_cobb_marginals E P G V hr hG hV).1]
    exact mul_pos (mul_pos E.eta_pos (Real.rpow_pos_of_pos hG _))
      (Real.rpow_pos_of_pos (mul_pos E.lam_pos hV) _)
  · rw [ces_generation_marginal P.F E.eta E.rho E.lam G V (P.wG G V)
      (P.ces hr) (P.generation G V hG hV) E.eta_pos E.eta_lt_one E.lam_pos hG hV hr]
    exact mul_pos (mul_pos E.eta_pos (Real.rpow_pos_of_pos hG _))
      (Real.rpow_pos_of_pos
        (ces_value_pos P.F E.eta E.rho E.lam G V (P.ces hr)
          E.eta_pos E.eta_lt_one E.lam_pos hG hV) _)

theorem paper_stationary_wedge (E : Economy) (P : PriceSystem E)
    (r a theta : ℝ) (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hrho : E.rho < 1) (ht : theta ∈ Ico (0 : ℝ) E.thetaStar) :
    Economy.wedge (P.wG (E.G theta) (E.VinfHard a theta))
      (P.wV (E.G theta) (E.VinfHard a theta))
      (E.gHard (E.eBar theta)) (E.eBar theta ^ a) (E.LambdaJ r) (E.Lambda r) theta =
        E.wedgeExplicit r a theta := by
  have hg := E.G_pos ht.1 (lt_trans ht.2 E.thetaStar_in_unit_interval.2).le
  have hv : 0 < E.VinfHard a theta := by
    rw [E.thm_collapse_below_threshold a theta ht.2.le]
    exact mul_pos (mul_pos E.nu_pos E.Ts_pos)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le E.tauStar_pos
        ((E.eBar_ge_tauStar_iff_theta_le_thetaStar theta).mpr ht.2.le)) a)
  have hratio : P.wV (E.G theta) (E.VinfHard a theta) /
      P.wG (E.G theta) (E.VinfHard a theta) = E.wageRatio (E.VinfHard a theta) theta := by
    simpa [actualRatio, priceRatio, Economy.wageRatio] using actual_ratio_eq E P _ _ hg hv
  exact E.wedge_eq_wedgeExplicit hr ht.1 ht.2 (generation_price_positive E P _ _ hg hv) hratio

theorem paper_hard_wedge_monotone (E : Economy) (P : PriceSystem E) (r a : ℝ)
    (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1) (hrho : E.rho < 1)
    (hK : E.LG ≤ E.KAI) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) E.thetaStar) (hy : y ∈ Ico (0 : ℝ) E.thetaStar)
    (hxy : x ≤ y) :
    Economy.wedge (P.wG (E.G x) (E.VinfHard a x)) (P.wV (E.G x) (E.VinfHard a x))
      (E.gHard (E.eBar x)) (E.eBar x ^ a) (E.LambdaJ r) (E.Lambda r) x ≤
    Economy.wedge (P.wG (E.G y) (E.VinfHard a y)) (P.wV (E.G y) (E.VinfHard a y))
      (E.gHard (E.eBar y)) (E.eBar y ^ a) (E.LambdaJ r) (E.Lambda r) y := by
  rw [paper_stationary_wedge E P r a x hr ha ha1 hrho hx,
    paper_stationary_wedge E P r a y hr ha ha1 hrho hy]
  exact E.wedgeExplicit_monotone hr ha ha1 hrho hK hx.1 hxy hy.2

theorem paper_smooth_wedge_endpoints (E : Economy) (P : PriceSystem E) (r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hrho : E.rho < 1) :
    let wG := fun t => P.wG (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a))
    let wV := fun t => P.wV (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a))
    (E.smoothWedgeExponent a b < 0 →
      Tendsto (fun t => E.smoothMarginalProductWedge wG wV r a b t) (𝓝[<] 1) atTop) ∧
    (E.smoothWedgeExponent a b = 0 →
      0 < E.smoothWedgeEndpointCoefficient r a b ∧
      Tendsto (fun t => E.smoothMarginalProductWedge wG wV r a b t) (𝓝[<] 1)
        (𝓝 (E.smoothWedgeEndpointCoefficient r a b))) ∧
    (0 < E.smoothWedgeExponent a b →
      Tendsto (fun t => E.smoothMarginalProductWedge wG wV r a b t) (𝓝[<] 1) (𝓝 0)) := by
  dsimp only
  have hg : ∀ t ∈ Ioo E.thetaStar (1 : ℝ), 0 < E.G t :=
    fun t ht => E.G_pos (le_trans E.thetaStar_in_unit_interval.1 ht.1.le) ht.2.le
  have hv : ∀ t ∈ Ioo E.thetaStar (1 : ℝ),
      0 < E.Vinf t (E.gSmooth b) (fun e => e ^ a) := by
    intro t ht
    rw [E.smoothStockAbove_eq_paperClosedForm ht.1 ht.2]
    exact mul_pos (mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos)
      (Real.rpow_pos_of_pos E.Tj_pos _)) (Real.rpow_pos_of_pos E.tauStar_pos _))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  have hwG : ∀ t ∈ Ioo E.thetaStar (1 : ℝ),
      0 < P.wG (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a)) :=
    fun t ht => generation_price_positive E P _ _ (hg t ht) (hv t ht)
  have hratio : ∀ t ∈ Ioo E.thetaStar (1 : ℝ),
      P.wV (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a)) /
      P.wG (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a)) =
      E.wageRatio (E.Vinf t (E.gSmooth b) (fun e => e ^ a)) t := by
    intro t ht
    simpa [actualRatio, priceRatio, Economy.wageRatio] using
      actual_ratio_eq E P _ _ (hg t ht) (hv t ht)
  refine ⟨E.smoothMarginalProductWedge_tendsto_atTop hr hwG hratio, ?_,
    E.smoothMarginalProductWedge_tendsto_zero hr hwG hratio⟩
  intro he
  exact ⟨E.smoothWedgeEndpointCoefficient_pos hr,
    E.smoothMarginalProductWedge_tendsto_endpoint hr hwG hratio he⟩

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.paper_step_price_path
#print axioms VerificationAsymmetry.Revision.paper_branch_log_sensitivity
#print axioms VerificationAsymmetry.Revision.paper_learning_smooth_floor
#print axioms VerificationAsymmetry.Revision.paper_marginal_limits
#print axioms VerificationAsymmetry.Revision.paper_aggregation_below_one
#print axioms VerificationAsymmetry.Revision.paper_efficiency_sensitivity
#print axioms VerificationAsymmetry.Revision.paper_stationary_wedge
#print axioms VerificationAsymmetry.Revision.paper_hard_wedge_monotone
#print axioms VerificationAsymmetry.Revision.paper_smooth_wedge_endpoints
