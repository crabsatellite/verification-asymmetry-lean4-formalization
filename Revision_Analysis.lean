import Revision_Formal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

noncomputable def priceRatio (eta rho lam generation stock : ℝ) : ℝ :=
  ((1 - eta) / eta) * lam ^ rho * (generation / stock) ^ (1 - rho)

theorem price_ratio_pos
    (eta rho lam generation stock : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hlam : 0 < lam)
    (hG : 0 < generation) (hV : 0 < stock) :
    0 < priceRatio eta rho lam generation stock := by
  exact mul_pos
    (mul_pos (div_pos (sub_pos.mpr heta1) heta) (Real.rpow_pos_of_pos hlam _))
    (Real.rpow_pos_of_pos (div_pos hG hV) _)

theorem factor_income_ratio
    (eta rho lam generation stock : ℝ)
    (hG : 0 < generation) (hV : 0 < stock) :
    priceRatio eta rho lam generation stock * stock / generation =
      ((1 - eta) / eta) * lam ^ rho * (generation / stock) ^ (-rho) := by
  have hx : 0 < generation / stock := div_pos hG hV
  unfold priceRatio
  rw [Real.rpow_sub hx 1 rho, Real.rpow_one, Real.rpow_neg hx.le rho]
  field_simp [ne_of_gt hG, ne_of_gt hV,
    ne_of_gt (Real.rpow_pos_of_pos hx rho)]

theorem factor_share_from_income_ratio
    (generationIncome verificationIncome : ℝ)
    (hG : 0 < generationIncome) (hV : 0 ≤ verificationIncome) :
    verificationIncome / (generationIncome + verificationIncome) =
      (verificationIncome / generationIncome) /
        (1 + verificationIncome / generationIncome) := by
  have htotal : 0 < generationIncome + verificationIncome := add_pos_of_pos_of_nonneg hG hV
  have hr : 0 < 1 + verificationIncome / generationIncome :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hV hG.le)
  field_simp [ne_of_gt hG, ne_of_gt htotal, ne_of_gt hr]

theorem share_transform_strict (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (1 + x) < y / (1 + y) ↔ x < y := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 1 + x) (by positivity : 0 < 1 + y)]
  constructor <;> intro h <;> nlinarith

theorem price_ratio_log_derivative
    (eta rho t lam' generation' stock' : ℝ)
    (lam generation stock : ℝ → ℝ)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hl : HasDerivAt lam lam' t)
    (hg : HasDerivAt generation generation' t)
    (hv : HasDerivAt stock stock' t)
    (hl0 : 0 < lam t) (hg0 : 0 < generation t) (hv0 : 0 < stock t) :
    HasDerivAt (fun x => Real.log (priceRatio eta rho (lam x) (generation x) (stock x)))
      (rho * (lam' / lam t) +
        (1 - rho) * (generation' / generation t - stock' / stock t)) t := by
  let coefficient := (1 - eta) / eta
  have hc : 0 < coefficient := div_pos (sub_pos.mpr heta1) heta
  have hx : 0 < generation t / stock t := div_pos hg0 hv0
  have hlp := hl.rpow_const (p := rho) (Or.inl (ne_of_gt hl0))
  have hxp := (hg.div hv (ne_of_gt hv0)).rpow_const
    (p := 1 - rho) (Or.inl (ne_of_gt hx))
  have hpositive : 0 < coefficient * ((lam t) ^ rho *
      (generation t / stock t) ^ (1 - rho)) :=
    mul_pos hc (mul_pos (Real.rpow_pos_of_pos hl0 _) (Real.rpow_pos_of_pos hx _))
  have hlog := ((hlp.mul hxp).const_mul coefficient).log (ne_of_gt hpositive)
  simp only [Pi.mul_apply, Pi.div_apply] at hlog
  convert hlog using 1
  · funext x
    simp only [priceRatio, coefficient, mul_assoc]
  · rw [Real.rpow_sub_one (ne_of_gt hl0) rho,
      Real.rpow_sub_one (ne_of_gt hx) (1 - rho)]
    dsimp [coefficient]
    field_simp [ne_of_gt hl0, ne_of_gt hg0, ne_of_gt hv0,
      ne_of_gt heta, ne_of_gt (sub_pos.mpr heta1),
      ne_of_gt (Real.rpow_pos_of_pos hl0 rho),
      ne_of_gt (Real.rpow_pos_of_pos hx (1 - rho))]
    <;> ring

theorem efficiency_offset_condition (rho efficiencyGrowth inputRatioGrowth : ℝ)
    (hrho : rho < 0)
    (h : (1 - rho) / (-rho) * inputRatioGrowth ≤ efficiencyGrowth) :
    rho * efficiencyGrowth + (1 - rho) * inputRatioGrowth ≤ 0 := by
  have hn : 0 < -rho := neg_pos.mpr hrho
  have hm := mul_le_mul_of_nonneg_left h hn.le
  have he : (-rho) * ((1 - rho) / (-rho) * inputRatioGrowth) =
      (1 - rho) * inputRatioGrowth := by
    field_simp [ne_of_lt hrho]
  nlinarith [hm, he]

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.factor_income_ratio
#print axioms VerificationAsymmetry.Revision.factor_share_from_income_ratio
#print axioms VerificationAsymmetry.Revision.share_transform_strict
#print axioms VerificationAsymmetry.Revision.price_ratio_log_derivative
#print axioms VerificationAsymmetry.Revision.efficiency_offset_condition
