import Revision_Coverage

namespace VerificationAsymmetry.Revision

open Filter Set MeasureTheory
open scoped Topology

theorem step_stock_shrinking_bound (E : Economy) (theta0 theta1 a t : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (ha : 0 < a) (ht : t < E.T - E.cStar theta0 theta1) :
    E.exactStepStock theta0 theta1 (fun e => e ^ a) t ≤
      E.nu * ((1 - theta0) * E.Tj) ^ a * (E.T - E.cStar theta0 theta1 - t) := by
  have hlen : t - E.T < min (t - E.Tj) (-E.cStar theta0 theta1) :=
    lt_min (by linarith [E.Tj_lt_T]) (by linarith)
  obtain ⟨hc0, _⟩ := E.cStar_mem_open_interval h0 h1
  have hbounded : ∀ c ∈ Icc (t - E.T) (min (t - E.Tj) (-E.cStar theta0 theta1)),
      (E.stepExperience theta0 theta1 c) ^ a ≤ ((1 - theta0) * E.Tj) ^ a := by
    intro c hc
    have hcut : c ≤ -E.cStar theta0 theta1 := le_trans hc.2 (min_le_right _ _)
    have he0 : 0 ≤ E.stepExperience theta0 theta1 c :=
      le_trans E.tauStar_pos.le ((E.stepExperience_ge_tauStar_iff h0 h1).mpr hcut)
    apply Real.rpow_le_rpow he0 _ ha.le
    by_cases hpre : c ≤ -E.Tj
    · rw [E.stepExperience_pre theta0 theta1 c hpre]
    · rw [step_experience_on_straddle E theta0 theta1 c (le_of_not_ge hpre) (by linarith)]
      have hp := mul_nonneg (show 0 ≤ theta1 - theta0 by linarith)
        (show 0 ≤ c + E.Tj by linarith)
      nlinarith
  have hf : Continuous (fun c => (E.stepExperience theta0 theta1 c) ^ a) :=
    (step_experience_continuous E theta0 theta1).rpow_const (fun _ => Or.inr ha.le)
  have hi := intervalIntegral.integral_mono_on hlen.le
    (hf.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const hbounded
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  rw [step_stock_clipped, max_eq_right hlen.le]
  have hmul := mul_le_mul_of_nonneg_left hi E.nu_pos.le
  have hcap : 0 ≤ E.nu * ((1 - theta0) * E.Tj) ^ a := by
    have he : 0 < (1 - theta0) * E.Tj :=
      mul_pos (by linarith [E.thetaStar_in_unit_interval.2]) E.Tj_pos
    exact (mul_pos E.nu_pos (Real.rpow_pos_of_pos he a)).le
  have hlength := mul_le_mul_of_nonneg_left
    (show min (t - E.Tj) (-E.cStar theta0 theta1) - (t - E.T) ≤
      E.T - E.cStar theta0 theta1 - t by linarith [min_le_right (t - E.Tj) (-E.cStar theta0 theta1)]) hcap
  nlinarith [hmul, hlength]

theorem step_stock_zero_by_shrinking_bound (E : Economy) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1) (ha : 0 < a) :
    Tendsto (E.exactStepStock theta0 theta1 (fun e => e ^ a))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact step_stock_shrinking_bound E theta0 theta1 a t h0 h1 ha ht
  · have hi : Tendsto (fun t : ℝ => t)
        (𝓝[<] (E.T - E.cStar theta0 theta1)) (𝓝 (E.T - E.cStar theta0 theta1)) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := E.T - E.cStar theta0 theta1)).sub hi).const_mul
      (E.nu * ((1 - theta0) * E.Tj) ^ a)

theorem paper_step_price_exact_route (E : Economy) (P : PriceSystem E) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (h10 : 0 ≤ theta1) (h11 : theta1 ≤ 1) (ha : 0 < a) (hr : E.rho < 1) :
    (∀ t, 0 ≤ t → t < E.T - E.cStar theta0 theta1 →
      actualRatio P (E.G theta1) (E.exactStepStock theta0 theta1 (fun e => e ^ a) t) =
      priceRatio E.eta E.rho E.lam (E.G theta1) (E.exactStepStock theta0 theta1 (fun e => e ^ a) t)) ∧
    Tendsto (fun t => actualRatio P (E.G theta1)
      (E.exactStepStock theta0 theta1 (fun e => e ^ a) t))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) atTop := by
  have hv : Tendsto (E.exactStepStock theta0 theta1 (fun e => e ^ a))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨step_stock_zero_by_shrinking_bound E theta0 theta1 a h0 h1 ha, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht
  constructor
  · intro t _ ht
    exact actual_ratio_eq E P _ _ (E.G_pos h10 h11)
      (step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht)
  · apply (positive_stock_price_limit _ E.eta E.rho E.lam (E.G theta1) _
      E.eta_pos E.eta_lt_one E.lam_pos (E.G_pos h10 h11) hr hv).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (actual_ratio_eq E P _ _ (E.G_pos h10 h11)
      (step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht)).symm

theorem paper_smooth_equivalent (E : Economy) (P : PriceSystem E) (a b : ℝ) :
    Tendsto (fun theta => actualRatio P (E.G theta)
      (E.Vinf theta (E.gSmooth b) (fun e => e ^ a)) /
      ((((1 - E.eta) / E.eta) * E.lam ^ E.rho *
        (E.KAI * E.tauStar ^ b / (E.nu * E.Ts * E.Tj ^ (a + b))) ^ (1 - E.rho)) *
        (1 - theta) ^ (-((a + b) * (1 - E.rho)))))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  let C := ((1 - E.eta) / E.eta) * E.lam ^ E.rho *
    (E.KAI * E.tauStar ^ b / (E.nu * E.Ts * E.Tj ^ (a + b))) ^ (1 - E.rho)
  have hC : 0 < C := mul_pos
    (mul_pos (div_pos (sub_pos.mpr E.eta_lt_one) E.eta_pos) (Real.rpow_pos_of_pos E.lam_pos _))
    (Real.rpow_pos_of_pos (div_pos (mul_pos E.KAI_pos (Real.rpow_pos_of_pos E.tauStar_pos _))
      (mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.Tj_pos _))) _)
  have hlim := (smooth_actual_scaled_limit E P a b).div_const C
  change Tendsto _ _ (𝓝 (C / C)) at hlim
  have hlim1 : Tendsto
      (fun theta => actualRatio P (E.G theta) (E.Vinf theta (E.gSmooth b) (fun e => e ^ a)) *
        (1 - theta) ^ ((a + b) * (1 - E.rho)) / C)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [show C / C = 1 from div_self (ne_of_gt hC)] using hlim
  apply hlim1.congr'
  filter_upwards [self_mem_nhdsWithin] with theta ht
  rw [Real.rpow_neg (sub_pos.mpr ht).le]
  dsimp [C]
  field_simp

/-- Verification factor income on the smooth-promotion path in Section 7.
    The level of generation varies along this path. -/
theorem smooth_verification_income_zero (E : Economy) (P : PriceSystem E)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hrho : E.rho < 1) :
    let V := fun t => E.Vinf t (E.gSmooth b) (fun e => e ^ a)
    Tendsto (fun t => P.wV (E.G t) (V t) * V t) (𝓝[<] 1) (𝓝 0) := by
  let V := fun t => E.Vinf t (E.gSmooth b) (fun e => e ^ a)
  change Tendsto (fun t => P.wV (E.G t) (V t) * V t) (𝓝[<] 1) (𝓝 0)
  have hv : Tendsto V (𝓝[<] 1) (𝓝 0) := E.smoothStock_tendsto_zero (add_pos ha hb)
  have hg := E.G_tendsto_at_one
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < E.G t ∧ 0 < V t := by
    have hs : ∀ᶠ t in 𝓝[<] (1 : ℝ), E.thetaStar < t :=
      (eventually_gt_nhds E.thetaStar_in_unit_interval.2).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hs] with t ht h
    refine ⟨E.G_pos (le_trans E.thetaStar_in_unit_interval.1 h.le) ht.le, ?_⟩
    unfold V
    rw [E.smoothStockAbove_eq_paperClosedForm h ht]
    exact mul_pos (mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos)
      (Real.rpow_pos_of_pos E.Tj_pos _)) (Real.rpow_pos_of_pos E.tauStar_pos _))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have hlv : Tendsto (fun t => E.lam * V t) (𝓝[<] 1) (𝓝 0) := by
    simpa using hv.const_mul E.lam
  rcases lt_trichotomy E.rho 0 with hn | hz | hp
  · have hgt : Tendsto (fun t => E.lam * V t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlv, ?_⟩
      filter_upwards [hpos] with t ht
      exact mul_pos E.lam_pos ht.2
    have hq : Tendsto (fun t => E.G t / (E.lam * V t)) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv, Function.comp_def] using
        hg.pos_mul_atTop E.KAI_pos (tendsto_inv_nhdsGT_zero.comp hgt)
    have hpow : Tendsto (fun t => (E.G t / (E.lam * V t)) ^ E.rho) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr hn)).comp hq
    have hb0 : Tendsto (fun t => factoredCESBase E.eta E.rho E.lam (E.G t) (V t))
        (𝓝[<] 1) (𝓝 (1 - E.eta)) := by
      simpa [factoredCESBase] using ((hpow.const_mul E.eta).add_const 1).sub_const E.eta
    have hw := (hb0.rpow_const (p := 1 / E.rho - 1)
      (Or.inl (ne_of_gt (sub_pos.mpr E.eta_lt_one)))).const_mul (E.lam * (1 - E.eta))
    have hprod := hw.mul hv
    rw [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [hpos] with t ht
    have hm := (ces_marginals_match P.F E.eta E.rho E.lam (E.G t) (V t)
      (P.wG _ _) (P.wV _ _) (P.ces hn.ne) (P.generation _ _ ht.1 ht.2)
      (P.verification _ _ ht.1 ht.2) E.eta_pos E.eta_lt_one E.lam_pos ht.1 ht.2 hn.ne).2
    rw [hm, marginal_verification_factored _ _ _ _ _ E.eta_pos E.eta_lt_one
      E.lam_pos ht.1 ht.2 hn.ne]
  · have hl : Tendsto (fun t => (E.lam * V t) ^ (1 - E.eta)) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Real.zero_rpow (ne_of_gt (sub_pos.mpr E.eta_lt_one))] using
        hlv.rpow_const (p := 1 - E.eta) (Or.inr (sub_nonneg.mpr E.eta_lt_one.le))
    have hf := (hg.rpow_const (p := E.eta) (Or.inl E.KAI_pos.ne')).mul hl
    have hi := hf.const_mul (1 - E.eta)
    rw [mul_zero, mul_zero] at hi
    apply hi.congr'
    filter_upwards [hpos] with t ht
    rw [cobb_verification_share_derived P.F E.eta E.lam (E.G t) (V t) (P.wV _ _)
      (P.cobb hz) (P.verification _ _ ht.1 ht.2) E.lam_pos ht.1 ht.2,
      P.cobb hz _ _ ht.1 ht.2]
  · have hpow : Tendsto (fun t => V t ^ E.rho) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne'] using hv.rpow_const (p := E.rho) (Or.inr hp.le)
    have hlin : Tendsto (fun t => (E.lam * V t) ^ E.rho) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne'] using hlv.rpow_const (p := E.rho) (Or.inr hp.le)
    have hbase := ((hg.rpow_const (p := E.rho) (Or.inl E.KAI_pos.ne')).const_mul
      E.eta).add (hlin.const_mul (1 - E.eta))
    rw [mul_zero, add_zero] at hbase
    have hF := hbase.rpow_const (p := 1 / E.rho)
      (Or.inl (mul_pos E.eta_pos (Real.rpow_pos_of_pos E.KAI_pos _)).ne')
    have hpF := hF.rpow_const (p := 1 - E.rho) (Or.inr (sub_nonneg.mpr hrho.le))
    have hi := (hpow.const_mul ((1 - E.eta) * E.lam ^ E.rho)).mul hpF
    rw [mul_zero, zero_mul] at hi
    apply hi.congr'
    filter_upwards [hpos] with t ht
    rw [ces_verification_marginal P.F E.eta E.rho E.lam (E.G t) (V t) (P.wV _ _)
      (P.ces hp.ne') (P.verification _ _ ht.1 ht.2) E.eta_pos E.eta_lt_one E.lam_pos
      ht.1 ht.2 hp.ne', P.ces hp.ne' _ _ ht.1 ht.2, Real.rpow_sub_one ht.2.ne']
    field_simp [ht.2.ne']

/-- Absolute apprenticeship value, in units of discounted output per entrant. -/
theorem paper_smooth_residual_limit (E : Economy) (P : PriceSystem E)
    (r a b : ℝ) (_hr : 0 < r) (ha : 0 < a) (_ha1 : a ≤ 1) (hb : 0 < b)
    (hrho : E.rho < 1) :
    Tendsto (fun t => Economy.externalityResidual
      (P.wV (E.G t) (E.Vinf t (E.gSmooth b) (fun e => e ^ a)))
      (E.gSmooth b (E.eBar t)) (E.eBar t ^ a) (E.Lambda r)) (𝓝[<] 1) (𝓝 0) := by
  have hs := (smooth_verification_income_zero E P a b ha hb hrho).const_mul
    (E.Lambda r / (E.nu * E.Ts))
  rw [mul_zero] at hs
  apply hs.congr'
  filter_upwards with t
  unfold Economy.externalityResidual Economy.Vinf
  have hnu := E.nu_pos
  have hTs := E.Ts_pos
  field_simp

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.step_stock_shrinking_bound
#print axioms VerificationAsymmetry.Revision.step_stock_zero_by_shrinking_bound
#print axioms VerificationAsymmetry.Revision.paper_step_price_exact_route
#print axioms VerificationAsymmetry.Revision.paper_smooth_equivalent
#print axioms VerificationAsymmetry.Revision.smooth_verification_income_zero
#print axioms VerificationAsymmetry.Revision.paper_smooth_residual_limit
