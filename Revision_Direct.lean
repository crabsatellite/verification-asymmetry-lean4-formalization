import Revision_Coverage

/- Price and valuation results for this edition. The archived release stays intact.
   The two formula identities are proved from marginal products in Revision_Production. -/
namespace VerificationAsymmetry.Economy
open Filter Set VerificationAsymmetry.Revision
open scoped Topology
variable (E : Economy)

theorem direct_ratio_path {F : ℝ → ℝ → ℝ} {S wG wV : ℝ → ℝ} {d : Set ℝ}
    (P : E.CESPricePathOn F S wG wV d) {t : ℝ} (ht : t ∈ d) :
    wV t / wG t = E.wageRatio (S t) t := by
  simpa [priceRatio, wageRatio] using ces_price_ratio_derived F E.eta E.rho E.lam
    (E.G t) (S t) (wG t) (wV t) P.hCES (P.h_wG t ht) (P.h_wV t ht)
    E.eta_pos E.eta_lt_one E.lam_pos (P.hG_pos t ht) (P.hV_pos t ht) P.hrho_ne

theorem direct_ratio_capacity {F : ℝ → ℝ → ℝ} {V : ℝ} {wG wV : ℝ → ℝ → ℝ}
    (P : E.CESCapacityPriceFamily F V wG wV) {K t : ℝ} (hK : 0 < K) (ht : t ∈ Icc (0:ℝ) 1) :
    wV K t / wG K t = wageRatioAtCapacity E.eta E.rho E.lam E.LG V t K := by
  simpa [priceRatio, wageRatioAtCapacity] using ces_price_ratio_derived F E.eta E.rho E.lam
    (generationAtCapacity E.LG t K) V (wG K t) (wV K t)
    P.hCES (P.h_wG K t hK ht) (P.h_wV K t hK ht) E.eta_pos E.eta_lt_one E.lam_pos
    (E.generationAtCapacity_pos hK ht.1 ht.2) P.hV_pos P.hrho_ne

theorem direct_marginalProductWageRatioAtCapacity_tendsto_atTop
{F : ℝ → ℝ → ℝ} {V : ℝ} {wG wV : ℝ → ℝ → ℝ}
    (P : E.CESCapacityPriceFamily F V wG wV)
    {theta : ℝ} (htheta_pos : 0 < theta) (htheta_one : theta ≤ 1) :
    Tendsto (fun K : ℝ => wV K theta / wG K theta) atTop atTop := by
  have hclosed := wageRatioAtCapacity_tendsto_atTop
    (eta := E.eta) (rho := E.rho) (lam := E.lam) (LG := E.LG)
    (V := V) (theta := theta) E.eta_pos E.eta_lt_one E.lam_pos
    P.hV_pos htheta_pos P.hrho_lt
  have heq :
      (fun K : ℝ => wV K theta / wG K theta) =ᶠ[atTop]
        (fun K : ℝ => wageRatioAtCapacity E.eta E.rho E.lam E.LG V theta K) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    exact direct_ratio_capacity E P hK ⟨htheta_pos.le, htheta_one⟩
  exact hclosed.congr' heq.symm

theorem direct_thetaInvMarginalProductInfAtCapacity_eq_closedForm
{F : ℝ → ℝ → ℝ} {V : ℝ} {wG wV : ℝ → ℝ → ℝ}
    (P : E.CESCapacityPriceFamily F V wG wV)
    (rBar K : ℝ) (hrBar_pos : 0 < rBar)
    (hGstar_lo : E.LG < E.Gstar V rBar)
    (hGstar_hi : E.Gstar V rBar < K) :
    thetaInvMarginalProductInfAtCapacity wG wV rBar K =
      thetaInvAtCapacity E.LG (E.Gstar V rBar) K := by
  have hK_pos : 0 < K := lt_trans E.LG_pos hGstar_lo |>.trans hGstar_hi
  have hwage : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      wV K theta / wG K theta =
        wageRatioAtCapacity E.eta E.rho E.lam E.LG V theta K :=
    fun theta htheta => direct_ratio_capacity E P hK_pos htheta
  unfold thetaInvMarginalProductInfAtCapacity
  rw [capacityMarginalProductCrossingSet_eq_capacityRatioCrossingSet E
    wG wV V rBar K hwage]
  exact E.thetaInvRatioInfAtCapacity_eq_closedForm V rBar K P.hV_pos
    hrBar_pos P.hrho_lt hGstar_lo hGstar_hi

theorem direct_thetaInvMarginalProductInfAtCapacity_eventually_interior
{F : ℝ → ℝ → ℝ} {V : ℝ} {wG wV : ℝ → ℝ → ℝ}
    (P : E.CESCapacityPriceFamily F V wG wV)
    (rBar : ℝ) (hrBar_pos : 0 < rBar)
    (hGstar_lo : E.LG < E.Gstar V rBar) :
    ∀ᶠ K : ℝ in atTop,
      thetaInvMarginalProductInfAtCapacity wG wV rBar K =
          thetaInvAtCapacity E.LG (E.Gstar V rBar) K ∧
        thetaInvMarginalProductInfAtCapacity wG wV rBar K ∈
          Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [eventually_ge_atTop (E.Gstar V rBar + 1)] with K hK
  have hGstar_hi : E.Gstar V rBar < K := by linarith
  have heq := E.direct_thetaInvMarginalProductInfAtCapacity_eq_closedForm P rBar K
    hrBar_pos hGstar_lo hGstar_hi
  have hrange : thetaInvAtCapacity E.LG (E.Gstar V rBar) K ∈
      Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith) (by linarith)
    · unfold thetaInvAtCapacity
      rw [div_lt_one (by linarith)]
      linarith
  exact ⟨heq, by simpa [heq] using hrange⟩

theorem direct_thetaInvMarginalProductInfAtCapacity_tendsto_zero_right
{F : ℝ → ℝ → ℝ} {V : ℝ} {wG wV : ℝ → ℝ → ℝ}
    (P : E.CESCapacityPriceFamily F V wG wV)
    (rBar : ℝ) (hrBar_pos : 0 < rBar)
    (hGstar_lo : E.LG < E.Gstar V rBar) :
    Tendsto
      (fun K => thetaInvMarginalProductInfAtCapacity wG wV rBar K)
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  have heventual := E.direct_thetaInvMarginalProductInfAtCapacity_eventually_interior
    P rBar hrBar_pos hGstar_lo
  have heq :
      (fun K => thetaInvMarginalProductInfAtCapacity wG wV rBar K) =ᶠ[atTop]
        (fun K => thetaInvAtCapacity E.LG (E.Gstar V rBar) K) := by
    filter_upwards [heventual] with K hK
    exact hK.1
  exact (thetaInvAtCapacity_tendsto_zero_right hGstar_lo).congr' heq.symm

theorem direct_paper_equation7_wage_ratio_exact
(F : ℝ → ℝ → ℝ) (V : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) 1) :
    wV theta / wG theta =
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho *
        (E.G theta / V) ^ (1 - E.rho) := by
  simpa [wageRatio] using direct_ratio_path E P htheta

theorem direct_paper_theorem9_wage_ratio_monotone_atomic
(F : ℝ → ℝ → ℝ) (V : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    (hKAI : E.LG ≤ E.KAI) {theta1 theta2 : ℝ}
    (h0 : 0 ≤ theta1) (h1 : theta2 ≤ 1) (h12 : theta1 ≤ theta2) :
    wV theta1 / wG theta1 ≤ wV theta2 / wG theta2 := by
  rw [direct_ratio_path E P ⟨h0, h12.trans h1⟩,
    direct_ratio_path E P ⟨h0.trans h12, h1⟩]
  exact E.thm_inversion_wage_ratio_monotone V
    (P.hV_pos 0 ⟨le_rfl, zero_le_one⟩) hKAI P.hrho_lt h0 h1 h12

theorem direct_paper_theorem9_wage_ratio_strict_atomic
(F : ℝ → ℝ → ℝ) (V : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    (hKAI : E.LG < E.KAI) {theta1 theta2 : ℝ}
    (h0 : 0 ≤ theta1) (h1 : theta2 ≤ 1) (h12 : theta1 < theta2) :
    wV theta1 / wG theta1 < wV theta2 / wG theta2 := by
  rw [direct_ratio_path E P ⟨h0, h12.le.trans h1⟩,
    direct_ratio_path E P ⟨h0.trans h12.le, h1⟩]
  exact E.thm_inversion_wage_ratio_strict V
    (P.hV_pos 0 ⟨le_rfl, zero_le_one⟩) hKAI P.hrho_lt h0 h1 h12

theorem direct_paper_theorem9_wage_ratio_large_capacity_atomic
(F : ℝ → ℝ → ℝ) (V : ℝ) (wG wV : ℝ → ℝ → ℝ)
    (P : E.CESCapacityPriceFamily F V wG wV)
    (theta : ℝ) (htheta : theta ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun K => wV K theta / wG K theta) atTop atTop :=
  E.direct_marginalProductWageRatioAtCapacity_tendsto_atTop P htheta.1 htheta.2

theorem direct_paper_equation8_inversion_threshold_exact
(F : ℝ → ℝ → ℝ) (V rBar : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    (hrBar_pos : 0 < rBar) (hKAI_gt : E.LG < E.KAI)
    (hGstar_lo : E.LG < E.Gstar V rBar)
    (hGstar_hi : E.Gstar V rBar < E.KAI) :
    thetaInvMarginalProductInf wG wV rBar =
        (E.Gstar V rBar - E.LG) / (E.KAI - E.LG) ∧
      thetaInvMarginalProductInf wG wV rBar ∈ Ioo (0 : ℝ) 1 := by
  have hwage : ∀ theta ∈ Icc (0 : ℝ) 1,
      wV theta / wG theta = E.wageRatio V theta := by
    intro theta htheta
    exact direct_ratio_path E P htheta
  have hactual := E.thetaInvMarginalProductInf_eq_thetaInv V rBar wG wV
    (P.hV_pos 0 ⟨le_rfl, zero_le_one⟩) hrBar_pos hKAI_gt P.hrho_lt
    hGstar_lo hGstar_hi hwage
  have hrange := E.thm_inversion_threshold_in_unit_interval V rBar hKAI_gt
    hGstar_lo hGstar_hi
  constructor
  · exact hactual
  · rw [hactual]
    exact hrange

theorem direct_paper_theorem9_target_strict_atomic
(F : ℝ → ℝ → ℝ) (V : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    {rBar1 rBar2 : ℝ} (hr1 : 0 < rBar1) (hr12 : rBar1 < rBar2)
    (hlo : E.LG < E.Gstar V rBar1) (hhi : E.Gstar V rBar2 < E.KAI) :
    thetaInvMarginalProductInf wG wV rBar1 <
      thetaInvMarginalProductInf wG wV rBar2 := by
  have hV := P.hV_pos 0 ⟨le_rfl, zero_le_one⟩
  have hG12 := E.Gstar_strict_in_rBar V hV hr1 hr12 P.hrho_lt
  have hwage : ∀ theta ∈ Icc (0 : ℝ) 1,
      wV theta / wG theta = E.wageRatio V theta := fun theta htheta =>
    direct_ratio_path E P htheta
  rw [E.thetaInvMarginalProductInf_eq_thetaInv V rBar1 wG wV hV hr1
      (hlo.trans (hG12.trans hhi)) P.hrho_lt hlo (hG12.trans hhi) hwage,
    E.thetaInvMarginalProductInf_eq_thetaInv V rBar2 wG wV hV
      (hr1.trans hr12) ((hlo.trans hG12).trans hhi) P.hrho_lt
      (hlo.trans hG12) hhi hwage]
  exact E.thm_inversion_threshold_strict_in_rBar V hV hr1 hr12
    (hlo.trans (hG12.trans hhi)) P.hrho_lt

theorem direct_paper_theorem9_eventual_actual_threshold_atomic
(F : ℝ → ℝ → ℝ) (V rBar : ℝ) (wG wV : ℝ → ℝ → ℝ)
    (P : E.CESCapacityPriceFamily F V wG wV)
    (hrBar : 0 < rBar) (hbaseline : E.LG < E.Gstar V rBar) :
    ∀ᶠ K : ℝ in atTop,
      thetaInvMarginalProductInfAtCapacity wG wV rBar K =
          thetaInvAtCapacity E.LG (E.Gstar V rBar) K ∧
        thetaInvMarginalProductInfAtCapacity wG wV rBar K ∈
          Ioo (0 : ℝ) 1 :=
  E.direct_thetaInvMarginalProductInfAtCapacity_eventually_interior P rBar hrBar
    hbaseline

theorem direct_paper_theorem9_actual_threshold_limit_atomic
(F : ℝ → ℝ → ℝ) (V rBar : ℝ) (wG wV : ℝ → ℝ → ℝ)
    (P : E.CESCapacityPriceFamily F V wG wV)
    (hrBar : 0 < rBar) (hbaseline : E.LG < E.Gstar V rBar) :
    Tendsto
      (fun K => thetaInvMarginalProductInfAtCapacity wG wV rBar K)
      atTop (nhdsWithin 0 (Ioi 0)) :=
  E.direct_thetaInvMarginalProductInfAtCapacity_tendsto_zero_right P rBar hrBar
    hbaseline

theorem direct_paper_theorem13_cobb_douglas_transfer_atomic
(F : ℝ → ℝ → ℝ) (g h : ℝ → ℝ)
    (theta G Y wV r : ℝ) (_htheta : theta ∈ Ico (0 : ℝ) 1)
    (_hr : 0 < r)
    (hCD : IsCobbDouglas F E.eta E.lam)
    (h_wV : HasDerivAt (fun y => F G y) wV (E.Vinf theta g h))
    (hY : Y = F G (E.Vinf theta g h))
    (hG : 0 < G)
    (hgh : 0 < g (E.eBar theta) * h (E.eBar theta)) :
    wV * E.Vinf theta g h = (1 - E.eta) * Y ∧
      wV = (1 - E.eta) * Y / E.Vinf theta g h ∧
      externalityResidual wV (g (E.eBar theta)) (h (E.eBar theta))
          (E.Lambda r) =
        (1 - E.eta) * Y * E.Lambda r / (E.nu * E.Ts) := by
  have hV : 0 < E.Vinf theta g h := by
    rw [E.steady_state_stock_identity]
    rw [show E.nu * E.Ts * g (E.eBar theta) * h (E.eBar theta) =
      (E.nu * E.Ts) * (g (E.eBar theta) * h (E.eBar theta)) by ring]
    exact mul_pos (mul_pos E.nu_pos E.Ts_pos) hgh
  have hshare : wV * E.Vinf theta g h = (1 - E.eta) * Y := by
    rw [hY]
    exact cobb_verification_share_derived F E.eta E.lam G (E.Vinf theta g h) wV
      hCD h_wV E.lam_pos hG hV
  have hwV : wV = (1 - E.eta) * Y / E.Vinf theta g h :=
    (eq_div_iff hV.ne').2 hshare
  have hsteady := E.cobb_douglas_steady_state_identity Y wV g h theta hshare
  have hresidual := E.thm_externality_pigouvian_cobb_douglas
    Y wV (g (E.eBar theta)) (h (E.eBar theta)) (E.Lambda r) hsteady
  exact ⟨hshare, hwV, by simpa [pigouvianSubsidy_CD] using hresidual⟩

theorem hardWedge_closed_domain
{r a theta : ℝ} (hr : 0 < r)
    (htheta0 : 0 ≤ theta) (hthetaStar : theta ≤ E.thetaStar) :
    E.hardPaperWedge r a theta = E.wedgeExplicit r a theta := by
  have htheta1 : theta < 1 := lt_of_le_of_lt hthetaStar E.thetaStar_in_unit_interval.2
  have hx : 0 < 1 - theta := by linarith
  have he : 0 < E.eBar theta := by
    unfold eBar
    exact mul_pos hx E.Tj_pos
  have hG : 0 < E.G theta := E.G_pos htheta0 htheta1.le
  have hM : 0 < E.nu * E.Ts := mul_pos E.nu_pos E.Ts_pos
  have hLJ : 0 < E.LambdaJ r := E.LambdaJ_pos hr
  have hg : E.gHard (E.eBar theta) = 1 := by
    exact E.gHard_of_ge ((E.eBar_ge_tauStar_iff_theta_le_thetaStar theta).2
      hthetaStar)
  have hstock : E.VinfHard a theta =
      (E.nu * E.Ts) * (E.eBar theta) ^ a := by
    rw [E.thm_collapse_below_threshold a theta hthetaStar]
  have hdenpow :
      ((E.nu * E.Ts) * (E.eBar theta) ^ a) ^ (1 - E.rho) =
        (E.nu * E.Ts) ^ (1 - E.rho) *
          (E.eBar theta) ^ (a * (1 - E.rho)) := by
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg he.le _)]
    rw [← Real.rpow_mul he.le]
  have hecancel :
      (E.eBar theta) ^ a / (E.eBar theta) ^ (a * (1 - E.rho)) =
        (E.eBar theta) ^ (a * E.rho) := by
    rw [← Real.rpow_sub he]
    congr 1
    ring
  have hesplit :
      (E.eBar theta) ^ (a * E.rho) =
        (1 - theta) ^ (a * E.rho) * E.Tj ^ (a * E.rho) := by
    unfold eBar
    exact Real.mul_rpow hx.le E.Tj_pos.le
  have hxdiv :
      (1 - theta) ^ (a * E.rho) / (1 - theta) =
        (1 - theta) ^ (a * E.rho - 1) := by
    rw [Real.rpow_sub_one (ne_of_gt hx)]
  unfold hardPaperWedge wedgeExplicit wedgeGrowthCoefficient wedgeGrowthCore wageRatio
  rw [hstock, hg]
  simp only [one_mul]
  rw [Real.div_rpow hG.le (mul_nonneg hM.le (Real.rpow_nonneg he.le _))]
  rw [hdenpow]
  have hMpow : 0 < (E.nu * E.Ts) ^ (1 - E.rho) :=
    Real.rpow_pos_of_pos hM _
  have hepow : 0 < (E.eBar theta) ^ (a * (1 - E.rho)) :=
    Real.rpow_pos_of_pos he _
  have h_eta : E.eta ≠ 0 := ne_of_gt E.eta_pos
  have hLJ_ne : E.LambdaJ r ≠ 0 := ne_of_gt hLJ
  have hx_ne : 1 - theta ≠ 0 := ne_of_gt hx
  calc
    ((1 - E.eta) / E.eta * E.lam ^ E.rho *
          (E.G theta ^ (1 - E.rho) /
            ((E.nu * E.Ts) ^ (1 - E.rho) *
              E.eBar theta ^ (a * (1 - E.rho)))) *
        (E.eBar theta ^ a * E.Lambda r) /
          ((1 - theta) * E.LambdaJ r)) =
        (((1 - E.eta) * E.lam ^ E.rho * E.Lambda r) /
            (E.eta * E.LambdaJ r * (E.nu * E.Ts) ^ (1 - E.rho))) *
          E.G theta ^ (1 - E.rho) *
          ((E.eBar theta ^ a /
            E.eBar theta ^ (a * (1 - E.rho))) / (1 - theta)) := by
              field_simp
    _ = (((1 - E.eta) * E.lam ^ E.rho * E.Lambda r) /
            (E.eta * E.LambdaJ r * (E.nu * E.Ts) ^ (1 - E.rho))) *
          E.G theta ^ (1 - E.rho) *
          (E.eBar theta ^ (a * E.rho) / (1 - theta)) := by rw [hecancel]
    _ = (((1 - E.eta) * E.lam ^ E.rho * E.Lambda r *
            E.Tj ^ (a * E.rho)) /
            (E.eta * E.LambdaJ r * (E.nu * E.Ts) ^ (1 - E.rho))) *
          (E.G theta ^ (1 - E.rho) *
            (1 - theta) ^ (a * E.rho - 1)) := by
              rw [hesplit]
              rw [show
                (1 - theta) ^ (a * E.rho) * E.Tj ^ (a * E.rho) /
                    (1 - theta) =
                  ((1 - theta) ^ (a * E.rho) / (1 - theta)) *
                    E.Tj ^ (a * E.rho) by
                    field_simp]
              rw [hxdiv]
              ring

end VerificationAsymmetry.Economy

namespace VerificationAsymmetry.Revision
open Set
theorem paper_inclusive_wedge (E : Economy) (P : PriceSystem E)
    (r a theta : ℝ) (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hrho : E.rho < 1) (ht : theta ∈ Icc (0 : ℝ) E.thetaStar) :
    Economy.wedge (P.wG (E.G theta) (E.VinfHard a theta))
      (P.wV (E.G theta) (E.VinfHard a theta))
      (E.gHard (E.eBar theta)) (E.eBar theta ^ a) (E.LambdaJ r) (E.Lambda r) theta =
        E.wedgeExplicit r a theta := by
  have hg := E.G_pos ht.1 (lt_of_le_of_lt ht.2 E.thetaStar_in_unit_interval.2).le
  have hv : 0 < E.VinfHard a theta := by
    rw [E.thm_collapse_below_threshold a theta ht.2]
    exact mul_pos (mul_pos E.nu_pos E.Ts_pos)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le E.tauStar_pos
        ((E.eBar_ge_tauStar_iff_theta_le_thetaStar theta).mpr ht.2)) a)
  have hratio : P.wV (E.G theta) (E.VinfHard a theta) /
      P.wG (E.G theta) (E.VinfHard a theta) = E.wageRatio (E.VinfHard a theta) theta := by
    simpa [actualRatio, priceRatio, Economy.wageRatio] using actual_ratio_eq E P _ _ hg hv
  rw [E.wedge_eq_hardPaperWedge hr (lt_of_le_of_lt ht.2 E.thetaStar_in_unit_interval.2)
    (generation_price_positive E P _ _ hg hv) hratio]
  exact E.hardWedge_closed_domain hr ht.1 ht.2

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Economy.direct_paper_equation7_wage_ratio_exact
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_wage_ratio_monotone_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_wage_ratio_strict_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_wage_ratio_large_capacity_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_equation8_inversion_threshold_exact
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_target_strict_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_eventual_actual_threshold_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem9_actual_threshold_limit_atomic
#print axioms VerificationAsymmetry.Economy.direct_paper_theorem13_cobb_douglas_transfer_atomic
#print axioms VerificationAsymmetry.Revision.paper_inclusive_wedge
