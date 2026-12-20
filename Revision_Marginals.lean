import Revision_Boundaries

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

noncomputable def cesMarginalG (eta rho lam G V : ℝ) : ℝ :=
  eta * G ^ (rho - 1) * (cesExpression eta rho lam G V) ^ (1 - rho)

noncomputable def cesMarginalV (eta rho lam G V : ℝ) : ℝ :=
  (1 - eta) * lam ^ rho * V ^ (rho - 1) *
    (cesExpression eta rho lam G V) ^ (1 - rho)

theorem ces_marginals_match (F : ℝ → ℝ → ℝ) (eta rho lam G V wG wV : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (hwG : HasDerivAt (fun x => F x V) wG G)
    (hwV : HasDerivAt (fun x => F G x) wV V)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hV : 0 < V) (hr : rho ≠ 0) :
    wG = cesMarginalG eta rho lam G V ∧ wV = cesMarginalV eta rho lam G V := by
  constructor
  · rw [ces_generation_marginal F eta rho lam G V wG hCES hwG heta heta1 hl hG hV hr]
    simp only [cesMarginalG, cesExpression, hCES G V hG hV]
  · rw [ces_verification_marginal F eta rho lam G V wV hCES hwV heta heta1 hl hG hV hr]
    simp only [cesMarginalV, cesExpression, hCES G V hG hV]

theorem marginal_verification_factored (eta rho lam G V : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hV : 0 < V) (hr : rho ≠ 0) :
    cesMarginalV eta rho lam G V =
      lam * (1 - eta) * factoredCESBase eta rho lam G V ^ (1 / rho - 1) := by
  have hb : 0 < factoredCESBase eta rho lam G V := by
    unfold factoredCESBase
    have := mul_pos heta (Real.rpow_pos_of_pos (div_pos hG (mul_pos hl hV)) rho)
    linarith
  have he : (1 / rho) * (1 - rho) = 1 / rho - 1 := by field_simp <;> ring
  unfold cesMarginalV
  rw [ces_factorization eta rho lam G V heta heta1 hl hG hV hr,
    Real.mul_rpow (mul_pos hl hV).le (Real.rpow_pos_of_pos hb _).le,
    ← Real.rpow_mul hb.le, he, Real.mul_rpow hl.le hV.le]
  calc
    _ = (1 - eta) * (lam ^ rho * lam ^ (1 - rho)) *
        (V ^ (rho - 1) * V ^ (1 - rho)) *
        factoredCESBase eta rho lam G V ^ (1 / rho - 1) := by ring
    _ = _ := by
      rw [← Real.rpow_add hl, ← Real.rpow_add hV]
      rw [show rho + (1 - rho) = 1 by ring, show rho - 1 + (1 - rho) = 0 by ring]
      simp only [Real.rpow_one, Real.rpow_zero]
      ring

theorem negative_marginal_verification_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hr : rho < 0) :
    Tendsto (cesMarginalV eta rho lam G) (𝓝[>] 0)
      (𝓝 (lam * (1 - eta) ^ (1 / rho))) := by
  have hb := (factored_base_limit eta rho lam G hl hG hr).rpow_const
    (p := 1 / rho - 1) (Or.inl (ne_of_gt (sub_pos.mpr heta1)))
  have hlim := hb.const_mul (lam * (1 - eta))
  have hval : lam * (1 - eta) * (1 - eta) ^ (1 / rho - 1) =
      lam * (1 - eta) ^ (1 / rho) := by
    rw [Real.rpow_sub_one (ne_of_gt (sub_pos.mpr heta1))]
    field_simp [ne_of_gt (sub_pos.mpr heta1)]
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  exact (marginal_verification_factored eta rho lam G V heta heta1 hl hG hV (ne_of_lt hr)).symm

theorem negative_marginal_generation_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hr : rho < 0) :
    Tendsto (cesMarginalG eta rho lam G) (𝓝[>] 0) (𝓝 0) := by
  have hp := (ces_negative_output_limit eta rho lam G heta heta1 hl hG hr).rpow_const
    (p := 1 - rho) (Or.inr (by linarith : 0 ≤ 1 - rho))
  simpa [cesMarginalG, Real.zero_rpow (show 1 - rho ≠ 0 by linarith)] using
    (tendsto_const_nhds.mul hp : Tendsto
      (fun V => eta * G ^ (rho - 1) * cesExpression eta rho lam G V ^ (1 - rho))
      (𝓝[>] 0) (𝓝 (eta * G ^ (rho - 1) * 0 ^ (1 - rho))))

theorem positive_marginal_verification_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hr0 : 0 < rho) (hr1 : rho < 1) :
    Tendsto (cesMarginalV eta rho lam G) (𝓝[>] 0) atTop := by
  have hp := (ces_positive_output_limit eta rho lam G heta hl hG hr0).rpow_const
    (p := 1 - rho) (Or.inr (sub_nonneg.mpr hr1.le))
  have hcoef : 0 < (1 - eta) * lam ^ rho *
      (eta ^ (1 / rho) * G) ^ (1 - rho) :=
    mul_pos (mul_pos (sub_pos.mpr heta1) (Real.rpow_pos_of_pos hl _))
      (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos heta _) hG) _)
  have hc := hp.const_mul ((1 - eta) * lam ^ rho)
  have hlim := hc.pos_mul_atTop hcoef (tendsto_rpow_neg_nhdsGT_zero (by linarith : rho - 1 < 0))
  convert hlim using 1
  funext V
  unfold cesMarginalV
  ring

theorem positive_marginal_generation_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (hl : 0 < lam) (hG : 0 < G) (hr0 : 0 < rho) (hr1 : rho < 1) :
    Tendsto (cesMarginalG eta rho lam G) (𝓝[>] 0) (𝓝 (eta ^ (1 / rho))) := by
  have hp := (ces_positive_output_limit eta rho lam G heta hl hG hr0).rpow_const
    (p := 1 - rho) (Or.inr (sub_nonneg.mpr hr1.le))
  have he : (1 / rho) * (1 - rho) = 1 / rho - 1 := by field_simp <;> ring
  have hvalue : eta * G ^ (rho - 1) * (eta ^ (1 / rho) * G) ^ (1 - rho) =
      eta ^ (1 / rho) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos heta _).le hG.le,
      ← Real.rpow_mul heta.le, he,
      Real.rpow_sub_one (ne_of_gt heta) (1 / rho)]
    calc
      _ = eta * (eta ^ (1 / rho) / eta) * (G ^ (rho - 1) * G ^ (1 - rho)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hG]
        rw [show rho - 1 + (1 - rho) = 0 by ring, Real.rpow_zero, mul_one]
        field_simp
  simpa only [cesMarginalG, hvalue] using
    (tendsto_const_nhds.mul hp : Tendsto
      (fun V => eta * G ^ (rho - 1) * cesExpression eta rho lam G V ^ (1 - rho))
      (𝓝[>] 0) (𝓝 (eta * G ^ (rho - 1) * (eta ^ (1 / rho) * G) ^ (1 - rho))))

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.ces_marginals_match
#print axioms VerificationAsymmetry.Revision.negative_marginal_verification_limit
#print axioms VerificationAsymmetry.Revision.negative_marginal_generation_limit
#print axioms VerificationAsymmetry.Revision.positive_marginal_verification_limit
#print axioms VerificationAsymmetry.Revision.positive_marginal_generation_limit
