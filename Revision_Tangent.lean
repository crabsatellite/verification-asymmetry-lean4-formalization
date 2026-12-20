import Revision_Coverage
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
namespace VerificationAsymmetry.Revision
open Set
noncomputable section

/-- The article's continuous extension at zero review capacity (positive drafting). -/
def delivery (E : Economy) (G V : ℝ) : ℝ :=
  if E.rho = 0 then G ^ E.eta * (E.lam * V) ^ (1 - E.eta)
  else if E.rho < 0 ∧ V = 0 then 0 else cesExpression E.eta E.rho E.lam G V

theorem delivery_eq (E : Economy) (P : PriceSystem E) {G V : ℝ}
    (hg : 0 < G) (hv : 0 < V) : delivery E G V = P.F G V := by
  unfold delivery
  split_ifs with h h'
  · exact (P.cobb h G V hg hv).symm
  · exact (hv.ne' h'.2).elim
  · exact (P.ces h G V hg hv).symm

theorem delivery_nonneg (E : Economy) {G V : ℝ}
    (hg : 0 < G) (hv : 0 ≤ V) : 0 ≤ delivery E G V := by
  have hl := E.lam_pos
  have he := E.eta_pos
  have hf := sub_pos.mpr E.eta_lt_one
  unfold delivery cesExpression
  split_ifs <;> positivity

/-- Weighted power mean compared with its arithmetic mean, including negative powers. -/
theorem relative_mean_le (a b x y p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hx : 0 < x) (hy : 0 ≤ y) (hp : p < 1) (hne : p ≠ 0)
    (hpneg : p < 0 → 0 < y) :
    (a*x^p + b*y^p)^(1/p) ≤ a*x+b*y := by
  rcases lt_or_gt_of_ne hne with hn | hp0
  · have hy' := hpneg hn
    have hgm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.le hy hab
    have hgm' := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
      (Real.rpow_pos_of_pos hx p).le (Real.rpow_pos_of_pos hy' p).le hab
    have he : (x^a*y^b)^p = (x^p)^a*(y^p)^b := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy _),
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hy, ← Real.rpow_mul hx.le,
        ← Real.rpow_mul hy, mul_comm a p, mul_comm b p]
    rw [← he] at hgm'
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (x^a*y^b)^p)
      hgm' (show 1/p ≤ 0 by exact (div_nonpos_of_nonneg_of_nonpos one_pos.le hn.le))
    rw [← Real.rpow_mul (by positivity : 0 ≤ x^a*y^b), mul_one_div_cancel hne, Real.rpow_one] at h
    exact h.trans hgm
  · have h := (Real.concaveOn_rpow hp0.le hp.le).2 (show x ∈ Ici (0:ℝ) from hx.le)
      (show y ∈ Ici (0:ℝ) from hy) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    have h' := Real.rpow_le_rpow (by positivity : 0 ≤ a*x^p+b*y^p) h
      (show 0 ≤ 1/p by positivity)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ a*x+b*y), mul_one_div_cancel hne,
      Real.rpow_one] at h'

theorem paper_ces_support (E : Economy) (P : PriceSystem E) (G V X Y : ℝ)
    (hg : 0 < G) (hv : 0 < V) (hx : 0 < X) (hy : 0 ≤ Y) (hp : E.rho < 1) :
    delivery E X Y ≤ P.F G V + P.wG G V * (X-G) + P.wV G V * (Y-V) := by
  have he := E.eta_pos
  have hf := sub_pos.mpr E.eta_lt_one
  have hl := E.lam_pos
  by_cases hz : E.rho = 0
  · have hc := P.cobb hz G V hg hv
    have ha := cobb_generation_share_derived P.F E.eta E.lam G V (P.wG _ _)
      (P.cobb hz) (P.generation _ _ hg hv) hg hv
    have hb := cobb_verification_share_derived P.F E.eta E.lam G V (P.wV _ _)
      (P.cobb hz) (P.verification _ _ hg hv) hl hg hv
    have hF : 0 < P.F G V := by rw [hc]; positivity
    have h := Real.geom_mean_le_arith_mean2_weighted he.le hf.le
      (div_pos hx hg).le (div_nonneg hy hv.le) (by ring)
    have hnorm : delivery E X Y / P.F G V =
        (X/G)^E.eta * (Y/V)^(1-E.eta) := by
      rw [delivery, if_pos hz, hc, Real.mul_rpow hl.le hy, Real.mul_rpow hl.le hv.le,
        Real.div_rpow hx.le hg.le, Real.div_rpow hy hv.le]
      have hlam := Real.rpow_pos_of_pos hl (1-E.eta)
      field_simp
    rw [← hnorm] at h
    have hp1 := (div_le_iff₀ hF).mp h
    apply hp1.trans
    rw [show P.wG G V = E.eta * P.F G V / G from (eq_div_iff hg.ne').mpr ha,
        show P.wV G V = (1-E.eta) * P.F G V / V from (eq_div_iff hv.ne').mpr hb]
    field_simp
    <;> linarith
  · have hF := ces_value_pos P.F E.eta E.rho E.lam G V (P.ces hz)
      he E.eta_lt_one hl hg hv
    have hb := ces_power_identity P.F E.eta E.rho E.lam G V (P.ces hz)
      he E.eta_lt_one hl hg hv hz
    let a := E.eta * G^E.rho / (P.F G V)^E.rho
    let b := (1-E.eta) * (E.lam*V)^E.rho / (P.F G V)^E.rho
    have ha : 0 < a := by unfold a; positivity
    have hbp : 0 < b := by unfold b; positivity
    have hab : a+b=1 := by
      unfold a b
      rw [← add_div, ← hb, div_self (Real.rpow_pos_of_pos hF _).ne']
    have heG : P.wG G V * G = a * P.F G V := by
      rw [ces_generation_marginal P.F E.eta E.rho E.lam G V _ (P.ces hz)
        (P.generation _ _ hg hv) he E.eta_lt_one hl hg hv hz,
        Real.rpow_sub_one hg.ne', Real.rpow_sub hF, Real.rpow_one]
      unfold a
      field_simp
    have heV : P.wV G V * V = b * P.F G V := by
      rw [ces_verification_marginal P.F E.eta E.rho E.lam G V _ (P.ces hz)
        (P.verification _ _ hg hv) he E.eta_lt_one hl hg hv hz,
        Real.rpow_sub_one hv.ne', Real.rpow_sub hF, Real.rpow_one]
      unfold b
      rw [Real.mul_rpow hl.le hv.le]
      field_simp
    have hlin : P.F G V + P.wG G V * (X-G) + P.wV G V * (Y-V) =
        (a*(X/G)+b*(Y/V))*P.F G V := by
      rw [show P.wG G V = a * P.F G V / G from (eq_div_iff hg.ne').mpr heG,
          show P.wV G V = b * P.F G V / V from (eq_div_iff hv.ne').mpr heV]
      have h : b=1-a := by linarith
      rw [h]
      field_simp
      <;> ring
    rw [hlin, ← div_le_iff₀ hF, delivery, if_neg hz]
    by_cases h0 : E.rho < 0 ∧ Y = 0
    · rw [if_pos h0, zero_div]
      positivity
    rw [if_neg h0]
    have hbase : 0 < E.eta * X ^ E.rho + (1 - E.eta) * (E.lam * Y) ^ E.rho := by positivity
    have hn : cesExpression E.eta E.rho E.lam X Y / P.F G V =
        (a*(X/G)^E.rho + b*(Y/V)^E.rho)^(1/E.rho) := by
      have iden : a*(X/G)^E.rho + b*(Y/V)^E.rho =
          (E.eta * X ^ E.rho + (1 - E.eta) * (E.lam * Y) ^ E.rho) / (P.F G V)^E.rho := by
        unfold a b
        rw [Real.div_rpow hx.le hg.le, Real.div_rpow hy hv.le, Real.mul_rpow hl.le hv.le,
          Real.mul_rpow hl.le hy]
        have hgp := Real.rpow_pos_of_pos hg E.rho
        have hvp := Real.rpow_pos_of_pos hv E.rho
        have hfp := Real.rpow_pos_of_pos hF E.rho
        field_simp
      rw [iden, Real.div_rpow hbase.le (Real.rpow_nonneg hF.le _),
        ← Real.rpow_mul hF.le, mul_one_div_cancel hz, Real.rpow_one, cesExpression]
    rw [hn]
    apply relative_mean_le _ _ _ _ _ ha hbp hab (div_pos hx hg) (div_nonneg hy hv.le) hp hz
    intro hneg
    exact div_pos (lt_of_le_of_ne hy (fun h => h0 ⟨hneg,h.symm⟩)) hv
end
end VerificationAsymmetry.Revision
#print axioms VerificationAsymmetry.Revision.paper_ces_support

