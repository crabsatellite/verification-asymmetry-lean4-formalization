import Revision_Joint
import Revision_Transition

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

theorem step_price_diverges (E : Economy) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (h10 : 0 ≤ theta1) (h11 : theta1 ≤ 1) (ha : 0 < a) (hr : E.rho < 1) :
    Tendsto (fun t => priceRatio E.eta E.rho E.lam (E.G theta1)
      (E.exactStepStock theta0 theta1 (fun e => e ^ a) t))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) atTop := by
  have hv : Tendsto (E.exactStepStock theta0 theta1 (fun e => e ^ a))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact step_stock_limit_at_extinction E theta0 theta1 a ha
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht
  exact positive_stock_price_limit _ E.eta E.rho E.lam (E.G theta1) _
    E.eta_pos E.eta_lt_one E.lam_pos (E.G_pos h10 h11) hr hv

theorem extinction_delay (E : Economy) (theta0 theta1 : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1) :
    (E.T - E.cStar theta0 theta1) - E.Ts = E.Tj - E.cStar theta0 theta1 ∧
    E.Tj - E.cStar theta0 theta1 ∈ Ioo (0 : ℝ) E.Tj := by
  obtain ⟨hc0, hc1⟩ := E.cStar_mem_open_interval h0 h1
  constructor
  · unfold Economy.Ts
    ring
  · constructor <;> linarith

theorem hard_ratio_left_limit (E : Economy) (a : ℝ) :
    Tendsto (fun theta => priceRatio E.eta E.rho E.lam (E.G theta) (E.VinfHard a theta))
      (𝓝[≤] E.thetaStar)
      (𝓝 (priceRatio E.eta E.rho E.lam (E.G E.thetaStar) (E.nu * E.Ts * E.tauStar ^ a))) := by
  have hg : Continuous E.G := by unfold Economy.G; fun_prop
  have hgl := (hg.continuousAt (x := E.thetaStar)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iic E.thetaStar))
  have hv0 : 0 < E.nu * E.Ts * E.tauStar ^ a :=
    mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.tauStar_pos a)
  have hx := hgl.div (E.VinfHard_tendsto_left_at_thetaStar a) (ne_of_gt hv0)
  have hx0 : 0 < E.G E.thetaStar / (E.nu * E.Ts * E.tauStar ^ a) :=
    div_pos (E.G_pos E.thetaStar_in_unit_interval.1 E.thetaStar_in_unit_interval.2.le) hv0
  exact (hx.rpow_const (p := 1 - E.rho) (Or.inl (ne_of_gt hx0))).const_mul
    (((1 - E.eta) / E.eta) * E.lam ^ E.rho)

theorem hard_ratio_at_threshold (E : Economy) (a : ℝ) :
    priceRatio E.eta E.rho E.lam (E.G E.thetaStar) (E.VinfHard a E.thetaStar) =
      priceRatio E.eta E.rho E.lam (E.G E.thetaStar) (E.nu * E.Ts * E.tauStar ^ a) := by
  rw [E.thm_collapse_jump_magnitude a]

theorem branch_ratio_scaled (E : Economy) (C p theta : ℝ)
    (hC : 0 < C) (hg : 0 < E.G theta) (ht : theta < 1) :
    priceRatio E.eta E.rho E.lam (E.G theta) (branchStock C p theta) *
      (1 - theta) ^ (p * (1 - E.rho)) =
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho * (E.G theta / C) ^ (1 - E.rho) := by
  have hx := sub_pos.mpr ht
  have hxp := Real.rpow_pos_of_pos hx p
  unfold priceRatio branchStock
  rw [Real.div_rpow hg.le (mul_pos hC hxp).le,
    Real.mul_rpow hC.le hxp.le, ← Real.rpow_mul hx.le,
    Real.div_rpow hg.le hC.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hC (1 - E.rho)),
    ne_of_gt (Real.rpow_pos_of_pos hx (p * (1 - E.rho)))]

theorem branch_ratio_asymptotic (E : Economy) (C p : ℝ) (hC : 0 < C) :
    Tendsto
      (fun theta => priceRatio E.eta E.rho E.lam (E.G theta) (branchStock C p theta) *
        (1 - theta) ^ (p * (1 - E.rho)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((1 - E.eta) / E.eta) * E.lam ^ E.rho * (E.KAI / C) ^ (1 - E.rho))) := by
  have hx := E.G_tendsto_at_one.div_const C
  have hp := (hx.rpow_const (p := 1 - E.rho)
    (Or.inl (ne_of_gt (div_pos E.KAI_pos hC)))).const_mul
      (((1 - E.eta) / E.eta) * E.lam ^ E.rho)
  apply hp.congr'
  have hpos : ∀ᶠ theta : ℝ in 𝓝[<] (1 : ℝ), 0 < theta :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpos] with theta ht h0
  exact (branch_ratio_scaled E C p theta hC (E.G_pos h0.le ht.le) ht).symm

theorem smooth_ratio_scaled_limit (E : Economy) (a b : ℝ) :
    Tendsto
      (fun theta => priceRatio E.eta E.rho E.lam (E.G theta)
        (E.Vinf theta (E.gSmooth b) (fun e => e ^ a)) *
        (1 - theta) ^ ((a + b) * (1 - E.rho)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((1 - E.eta) / E.eta) * E.lam ^ E.rho *
        (E.KAI * E.tauStar ^ b / (E.nu * E.Ts * E.Tj ^ (a + b))) ^ (1 - E.rho))) := by
  let C := E.nu * E.Ts * E.Tj ^ (a + b) * E.tauStar ^ (-b)
  have hC : 0 < C := mul_pos
    (mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos E.Tj_pos _))
    (Real.rpow_pos_of_pos E.tauStar_pos _)
  have hcoef : E.KAI / C = E.KAI * E.tauStar ^ b / (E.nu * E.Ts * E.Tj ^ (a + b)) := by
    dsimp [C]
    rw [Real.rpow_neg E.tauStar_pos.le]
    field_simp
  have hlim := branch_ratio_asymptotic E C (a + b) hC
  rw [hcoef] at hlim
  apply hlim.congr'
  have hstar : ∀ᶠ theta : ℝ in 𝓝[<] (1 : ℝ), E.thetaStar < theta :=
    (eventually_gt_nhds E.thetaStar_in_unit_interval.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hstar] with theta ht hs
  rw [E.smoothStockAbove_eq_paperClosedForm hs ht]
  rfl

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.step_price_diverges
#print axioms VerificationAsymmetry.Revision.extinction_delay
#print axioms VerificationAsymmetry.Revision.hard_ratio_left_limit
#print axioms VerificationAsymmetry.Revision.hard_ratio_at_threshold
#print axioms VerificationAsymmetry.Revision.smooth_ratio_scaled_limit
