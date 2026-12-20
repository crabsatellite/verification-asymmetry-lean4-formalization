import Revision_Analysis

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

theorem ces_value_pos
    (F : ℝ → ℝ → ℝ) (eta rho lam G V : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) :
    0 < F G V := by
  rw [hCES G V hG hV]
  apply Real.rpow_pos_of_pos
  exact add_pos (mul_pos heta (Real.rpow_pos_of_pos hG _))
    (mul_pos (sub_pos.mpr heta1) (Real.rpow_pos_of_pos (mul_pos hlam hV) _))

theorem ces_power_identity
    (F : ℝ → ℝ → ℝ) (eta rho lam G V : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) (hrho : rho ≠ 0) :
    F G V ^ rho = eta * G ^ rho + (1 - eta) * (lam * V) ^ rho := by
  have hs : 0 < eta * G ^ rho + (1 - eta) * (lam * V) ^ rho :=
    add_pos (mul_pos heta (Real.rpow_pos_of_pos hG _))
      (mul_pos (sub_pos.mpr heta1) (Real.rpow_pos_of_pos (mul_pos hlam hV) _))
  rw [hCES G V hG hV, ← Real.rpow_mul hs.le, one_div_mul_cancel hrho, Real.rpow_one]

theorem ces_generation_marginal
    (F : ℝ → ℝ → ℝ) (eta rho lam G V wG : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (hwG : HasDerivAt (fun x => F x V) wG G)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) (hrho : rho ≠ 0) :
    wG = eta * G ^ (rho - 1) * F G V ^ (1 - rho) := by
  have hf := ces_value_pos F eta rho lam G V hCES heta heta1 hlam hG hV
  have hleft := hwG.rpow_const (p := rho) (Or.inl (ne_of_gt hf))
  have hright := ((Real.hasDerivAt_rpow_const (x := G) (p := rho)
    (Or.inl (ne_of_gt hG))).const_mul eta).add_const ((1 - eta) * (lam * V) ^ rho)
  have heq : (fun x => F x V ^ rho) =ᶠ[𝓝 G]
      (fun x => eta * x ^ rho + (1 - eta) * (lam * V) ^ rho) := by
    filter_upwards [eventually_gt_nhds hG] with x hx
    exact ces_power_identity F eta rho lam x V hCES heta heta1 hlam hx hV hrho
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hcancel : wG * F G V ^ (rho - 1) = eta * G ^ (rho - 1) := by
    apply mul_left_cancel₀ hrho
    calc
      rho * (wG * F G V ^ (rho - 1)) = wG * rho * F G V ^ (rho - 1) := by ring
      _ = eta * (rho * G ^ (rho - 1)) := hd
      _ = rho * (eta * G ^ (rho - 1)) := by ring
  rw [show 1 - rho = -(rho - 1) by ring, Real.rpow_neg hf.le (rho - 1)]
  simpa only [div_eq_mul_inv] using
    (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hf (rho - 1)))).mpr hcancel

theorem ces_verification_marginal
    (F : ℝ → ℝ → ℝ) (eta rho lam G V wV : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (hwV : HasDerivAt (fun x => F G x) wV V)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) (hrho : rho ≠ 0) :
    wV = (1 - eta) * lam ^ rho * V ^ (rho - 1) * F G V ^ (1 - rho) := by
  have hf := ces_value_pos F eta rho lam G V hCES heta heta1 hlam hG hV
  have hleft := hwV.rpow_const (p := rho) (Or.inl (ne_of_gt hf))
  have hlin : HasDerivAt (fun x : ℝ => lam * x) lam V := by
    simpa using (hasDerivAt_id V).const_mul lam
  have hright := ((hlin.rpow_const (p := rho)
    (Or.inl (ne_of_gt (mul_pos hlam hV)))).const_mul (1 - eta)).const_add (eta * G ^ rho)
  have heq : (fun x => F G x ^ rho) =ᶠ[𝓝 V]
      (fun x => eta * G ^ rho + (1 - eta) * (lam * x) ^ rho) := by
    filter_upwards [eventually_gt_nhds hV] with x hx
    exact ces_power_identity F eta rho lam G x hCES heta heta1 hlam hG hx hrho
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hcancel : wV * F G V ^ (rho - 1) =
      (1 - eta) * lam * (lam * V) ^ (rho - 1) := by
    apply mul_left_cancel₀ hrho
    calc
      rho * (wV * F G V ^ (rho - 1)) = wV * rho * F G V ^ (rho - 1) := by ring
      _ = (1 - eta) * (lam * rho * (lam * V) ^ (rho - 1)) := hd
      _ = rho * ((1 - eta) * lam * (lam * V) ^ (rho - 1)) := by ring
  have hscale : lam * (lam * V) ^ (rho - 1) = lam ^ rho * V ^ (rho - 1) := by
    rw [Real.mul_rpow hlam.le hV.le, Real.rpow_sub_one (ne_of_gt hlam) rho]
    field_simp [ne_of_gt hlam]
  have hcancel' : wV * F G V ^ (rho - 1) =
      (1 - eta) * lam ^ rho * V ^ (rho - 1) := by
    calc
      _ = (1 - eta) * (lam * (lam * V) ^ (rho - 1)) := by rw [hcancel]; ring
      _ = (1 - eta) * (lam ^ rho * V ^ (rho - 1)) := by rw [hscale]
      _ = _ := by ring
  rw [show 1 - rho = -(rho - 1) by ring, Real.rpow_neg hf.le (rho - 1)]
  simpa only [div_eq_mul_inv] using
    (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hf (rho - 1)))).mpr hcancel'

theorem ces_price_ratio_derived
    (F : ℝ → ℝ → ℝ) (eta rho lam G V wG wV : ℝ)
    (hCES : Economy.IsCES F eta rho lam)
    (hwG : HasDerivAt (fun x => F x V) wG G)
    (hwV : HasDerivAt (fun x => F G x) wV V)
    (heta : 0 < eta) (heta1 : eta < 1)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) (hrho : rho ≠ 0) :
    wV / wG = priceRatio eta rho lam G V := by
  have hf := ces_value_pos F eta rho lam G V hCES heta heta1 hlam hG hV
  rw [ces_generation_marginal F eta rho lam G V wG hCES hwG heta heta1 hlam hG hV hrho,
    ces_verification_marginal F eta rho lam G V wV hCES hwV heta heta1 hlam hG hV hrho]
  unfold priceRatio
  rw [Real.div_rpow hG.le hV.le (1 - rho),
    Real.rpow_sub hG 1 rho, Real.rpow_sub hV 1 rho]
  simp only [Real.rpow_one]
  rw [Real.rpow_sub_one (ne_of_gt hG) rho, Real.rpow_sub_one (ne_of_gt hV) rho]
  field_simp [ne_of_gt heta, ne_of_gt hG, ne_of_gt hV,
    ne_of_gt (Real.rpow_pos_of_pos hG rho),
    ne_of_gt (Real.rpow_pos_of_pos hV rho),
    ne_of_gt (Real.rpow_pos_of_pos hf (1 - rho))]
  <;> ring

theorem cobb_verification_share_derived
    (F : ℝ → ℝ → ℝ) (eta lam G V wV : ℝ)
    (hCD : Economy.IsCobbDouglas F eta lam)
    (hwV : HasDerivAt (fun x => F G x) wV V)
    (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) :
    wV * V = (1 - eta) * F G V := by
  have hlin : HasDerivAt (fun x : ℝ => lam * x) lam V := by
    simpa using (hasDerivAt_id V).const_mul lam
  have hformula := (hlin.rpow_const (p := 1 - eta)
    (Or.inl (ne_of_gt (mul_pos hlam hV)))).const_mul (G ^ eta)
  have heq : (fun x => F G x) =ᶠ[𝓝 V]
      (fun x => G ^ eta * (lam * x) ^ (1 - eta)) := by
    filter_upwards [eventually_gt_nhds hV] with x hx
    exact hCD G x hG hx
  have hw := hwV.unique (hformula.congr_of_eventuallyEq heq)
  rw [hw, hCD G V hG hV, Real.rpow_sub_one (ne_of_gt (mul_pos hlam hV)) (1 - eta)]
  field_simp [ne_of_gt hlam, ne_of_gt hV] <;> ring

theorem cobb_generation_share_derived
    (F : ℝ → ℝ → ℝ) (eta lam G V wG : ℝ)
    (hCD : Economy.IsCobbDouglas F eta lam)
    (hwG : HasDerivAt (fun x => F x V) wG G)
    (hG : 0 < G) (hV : 0 < V) :
    wG * G = eta * F G V := by
  have hformula := (Real.hasDerivAt_rpow_const (x := G) (p := eta)
    (Or.inl (ne_of_gt hG))).mul_const ((lam * V) ^ (1 - eta))
  have heq : (fun x => F x V) =ᶠ[𝓝 G]
      (fun x => x ^ eta * (lam * V) ^ (1 - eta)) := by
    filter_upwards [eventually_gt_nhds hG] with x hx
    exact hCD x V hx hV
  have hw := hwG.unique (hformula.congr_of_eventuallyEq heq)
  rw [hw, hCD G V hG hV, Real.rpow_sub_one (ne_of_gt hG) eta]
  field_simp [ne_of_gt hG] <;> ring

theorem cobb_price_ratio_derived
    (F : ℝ → ℝ → ℝ) (eta lam G V wG wV : ℝ)
    (hCD : Economy.IsCobbDouglas F eta lam)
    (hwG : HasDerivAt (fun x => F x V) wG G)
    (hwV : HasDerivAt (fun x => F G x) wV V)
    (heta : 0 < eta) (hlam : 0 < lam) (hG : 0 < G) (hV : 0 < V) :
    wV / wG = priceRatio eta 0 lam G V := by
  have hf : 0 < F G V := by
    rw [hCD G V hG hV]
    exact mul_pos (Real.rpow_pos_of_pos hG _) (Real.rpow_pos_of_pos (mul_pos hlam hV) _)
  have hgs := cobb_generation_share_derived F eta lam G V wG hCD hwG hG hV
  have hvs := cobb_verification_share_derived F eta lam G V wV hCD hwV hlam hG hV
  have hgeq : wG = eta * F G V / G := (eq_div_iff (ne_of_gt hG)).mpr hgs
  have hveq : wV = (1 - eta) * F G V / V := (eq_div_iff (ne_of_gt hV)).mpr hvs
  rw [hgeq, hveq]
  simp only [priceRatio, Real.rpow_zero, sub_zero, Real.rpow_one, mul_one]
  field_simp [ne_of_gt heta, ne_of_gt hf, ne_of_gt hG, ne_of_gt hV] <;> ring

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.ces_power_identity
#print axioms VerificationAsymmetry.Revision.ces_generation_marginal
#print axioms VerificationAsymmetry.Revision.ces_verification_marginal
#print axioms VerificationAsymmetry.Revision.ces_price_ratio_derived
#print axioms VerificationAsymmetry.Revision.cobb_generation_share_derived
#print axioms VerificationAsymmetry.Revision.cobb_verification_share_derived
#print axioms VerificationAsymmetry.Revision.cobb_price_ratio_derived
