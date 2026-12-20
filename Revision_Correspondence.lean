import Revision_Paper

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

theorem hard_stock_branch (E : Economy) (a theta : ℝ) (ht : theta ≤ E.thetaStar) :
    E.VinfHard a theta = branchStock (E.nu * E.Ts * E.Tj ^ a) a theta := by
  rw [E.thm_collapse_below_threshold a theta ht]
  have hx : 0 ≤ 1 - theta := by linarith [E.thetaStar_in_unit_interval.2]
  unfold Economy.eBar branchStock
  rw [Real.mul_rpow hx E.Tj_pos.le]
  ring

theorem paper_stationary_branches_strict (E : Economy) (P : PriceSystem E) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : E.LG ≤ E.KAI) (hr : E.rho < 1) :
    StrictMonoOn (fun t => actualRatio P (E.G t) (E.VinfHard a t)) (Icc 0 E.thetaStar) ∧
    StrictMonoOn (fun t => actualRatio P (E.G t)
      (E.Vinf t (E.gSmooth b) (fun e => e ^ a))) (Icc 0 E.thetaStar) ∧
    StrictMonoOn (fun t => actualRatio P (E.G t)
      (E.Vinf t (E.gSmooth b) (fun e => e ^ a))) (Ioo E.thetaStar 1) := by
  have hC : 0 < E.nu * E.Ts * E.Tj ^ a :=
    mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.Tj_pos a)
  have hhard : StrictMonoOn (fun t => actualRatio P (E.G t) (E.VinfHard a t)) (Icc 0 E.thetaStar) := by
    intro x hx y hy hxy
    dsimp only
    rw [hard_stock_branch E a x hx.2, hard_stock_branch E a y hy.2]
    exact paper_branch_ratio_strict E P _ a hC ha hk hr
      ⟨hx.1, lt_of_le_of_lt hx.2 E.thetaStar_in_unit_interval.2⟩
      ⟨hy.1, lt_of_le_of_lt hy.2 E.thetaStar_in_unit_interval.2⟩ hxy
  refine ⟨hhard, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    rw [E.prop_smooth_collapse_below a b x hx.2, E.prop_smooth_collapse_below a b y hy.2,
      ← E.thm_collapse_below_threshold a x hx.2, ← E.thm_collapse_below_threshold a y hy.2]
    exact hhard hx hy hxy
  · intro x hx y hy hxy
    dsimp only
    rw [E.smoothStockAbove_eq_paperClosedForm hx.1 hx.2,
      E.smoothStockAbove_eq_paperClosedForm hy.1 hy.2]
    have hCs : 0 < E.nu * E.Ts * E.Tj ^ (a + b) * E.tauStar ^ (-b) :=
      mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.Tj_pos _))
        (Real.rpow_pos_of_pos E.tauStar_pos _)
    exact paper_branch_ratio_strict E P _ (a + b) hCs (add_pos ha hb) hk hr
      ⟨le_trans E.thetaStar_in_unit_interval.1 hx.1.le, hx.2⟩
      ⟨le_trans E.thetaStar_in_unit_interval.1 hy.1.le, hy.2⟩ hxy

theorem hard_actual_left_limit (E : Economy) (P : PriceSystem E) (a : ℝ) :
    Tendsto (fun theta => actualRatio P (E.G theta) (E.VinfHard a theta))
      (𝓝[≤] E.thetaStar)
      (𝓝 (priceRatio E.eta E.rho E.lam (E.G E.thetaStar) (E.nu * E.Ts * E.tauStar ^ a))) ∧
    actualRatio P (E.G E.thetaStar) (E.VinfHard a E.thetaStar) =
      priceRatio E.eta E.rho E.lam (E.G E.thetaStar) (E.nu * E.Ts * E.tauStar ^ a) := by
  have hG : 0 < E.G E.thetaStar :=
    E.G_pos E.thetaStar_in_unit_interval.1 E.thetaStar_in_unit_interval.2.le
  have hV : 0 < E.VinfHard a E.thetaStar := by
    rw [E.thm_collapse_jump_magnitude a]
    exact mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.tauStar_pos a)
  constructor
  · apply (hard_ratio_left_limit E a).congr'
    have hgcont : Continuous E.G := by unfold Economy.G; fun_prop
    have hgpos : ∀ᶠ theta in 𝓝[≤] E.thetaStar, 0 < E.G theta :=
      ((hgcont.continuousAt (x := E.thetaStar)).eventually (Ioi_mem_nhds hG)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hgpos] with theta ht hg
    have he := (E.eBar_ge_tauStar_iff_theta_le_thetaStar theta).mpr ht
    have hv : 0 < E.VinfHard a theta := by
      rw [E.thm_collapse_below_threshold a theta ht]
      exact mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos (lt_of_lt_of_le E.tauStar_pos he) a)
    exact (actual_ratio_eq E P _ _ hg hv).symm
  · rw [actual_ratio_eq E P _ _ hG hV, hard_ratio_at_threshold E a]

theorem smooth_actual_scaled_limit (E : Economy) (P : PriceSystem E) (a b : ℝ) :
    Tendsto (fun theta => actualRatio P (E.G theta)
      (E.Vinf theta (E.gSmooth b) (fun e => e ^ a)) *
      (1 - theta) ^ ((a + b) * (1 - E.rho)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((1 - E.eta) / E.eta) * E.lam ^ E.rho *
        (E.KAI * E.tauStar ^ b / (E.nu * E.Ts * E.Tj ^ (a + b))) ^ (1 - E.rho))) := by
  apply (smooth_ratio_scaled_limit E a b).congr'
  have hs : ∀ᶠ theta in 𝓝[<] (1 : ℝ), E.thetaStar < theta :=
    (eventually_gt_nhds E.thetaStar_in_unit_interval.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs] with theta ht hs
  have hv : 0 < E.Vinf theta (E.gSmooth b) (fun e => e ^ a) := by
    rw [E.smoothStockAbove_eq_paperClosedForm hs ht]
    exact mul_pos (mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos)
      (Real.rpow_pos_of_pos E.Tj_pos _)) (Real.rpow_pos_of_pos E.tauStar_pos _))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  rw [actual_ratio_eq E P _ _ (E.G_pos (le_trans E.thetaStar_in_unit_interval.1 hs.le) ht.le) hv]

theorem paper_extinction_exact (E : Economy) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1) (ha : 0 < a) :
    (∀ t, 0 ≤ t → t < E.T - E.cStar theta0 theta1 →
      0 < E.exactStepStock theta0 theta1 (fun e => e ^ a) t) ∧
    (∀ t, E.T - E.cStar theta0 theta1 ≤ t →
      E.exactStepStock theta0 theta1 (fun e => e ^ a) t = 0) := by
  exact ⟨fun t _ ht => step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht,
    fun t ht => E.exactStepStock_zero_after_last_straddle theta0 theta1 _ ht⟩

theorem paper_output_boundary (E : Economy) (P : PriceSystem E) (G : ℝ) (hG : 0 < G) :
    (E.rho ≤ 0 → Tendsto (P.F G) (𝓝[>] 0) (𝓝 0)) ∧
    (0 < E.rho → Tendsto (P.F G) (𝓝[>] 0) (𝓝 (E.eta ^ (1 / E.rho) * G))) := by
  constructor
  · intro hr
    rcases lt_or_eq_of_le hr with hr | hr
    · apply (ces_negative_output_limit E.eta E.rho E.lam G E.eta_pos E.eta_lt_one E.lam_pos hG hr).congr'
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact (P.ces (ne_of_lt hr) G V hG hV).symm
    · apply (cobb_output_limit E.eta E.lam G E.eta_lt_one).congr'
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact (P.cobb hr G V hG hV).symm
  · intro hr
    apply (ces_positive_output_limit E.eta E.rho E.lam G E.eta_pos E.lam_pos hG hr).congr'
    filter_upwards [self_mem_nhdsWithin] with V hV
    exact (P.ces (ne_of_gt hr) G V hG hV).symm

theorem paper_learning_hard_threshold (E : Economy) (chi a : ℝ)
    (hchi0 : 0 ≤ chi) (hchi : chi < E.tauStar / E.Tj) :
    learningCutoff E chi ∈ Ioo (0 : ℝ) 1 ∧
    ∀ theta, learningHardStock E chi theta a = 0 ↔ learningCutoff E chi < theta := by
  have hc : chi < 1 := lt_trans hchi ((div_lt_one E.Tj_pos).mpr E.tauStar_lt_Tj)
  exact ⟨learning_cutoff_interior E chi hchi, fun theta => learning_hard_stock_zero_iff E chi theta a hc⟩

theorem paper_learning_all_qualify (E : Economy) (chi : ℝ)
    (hchi : E.tauStar / E.Tj ≤ chi) (hc1 : chi ≤ 1) :
    ∀ theta ∈ Icc (0 : ℝ) 1, E.tauStar ≤ learningExperience E chi theta := by
  intro theta ht
  exact learning_all_qualify E chi theta hc1 ht.2 hchi

theorem paper_share_identity_and_order (generationIncome verificationIncome x y : ℝ)
    (hg : 0 < generationIncome) (hv : 0 ≤ verificationIncome) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    verificationIncome / (generationIncome + verificationIncome) =
      (verificationIncome / generationIncome) / (1 + verificationIncome / generationIncome) ∧
    (x / (1 + x) < y / (1 + y) ↔ x < y) := by
  exact ⟨factor_share_from_income_ratio _ _ hg hv, share_transform_strict x y hx hy⟩

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.paper_stationary_branches_strict
#print axioms VerificationAsymmetry.Revision.hard_actual_left_limit
#print axioms VerificationAsymmetry.Revision.smooth_actual_scaled_limit
#print axioms VerificationAsymmetry.Revision.paper_extinction_exact
#print axioms VerificationAsymmetry.Revision.paper_output_boundary
#print axioms VerificationAsymmetry.Revision.paper_learning_hard_threshold
#print axioms VerificationAsymmetry.Revision.paper_learning_all_qualify
#print axioms VerificationAsymmetry.Revision.paper_share_identity_and_order
