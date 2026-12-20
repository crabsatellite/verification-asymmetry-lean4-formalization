import Revision_Direct
import Revision_Variation

namespace VerificationAsymmetry.Revision
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Discount actual future review services, in years from entry. -/
def careerReview (E : Economy) (theta g h price : ℝ → ℝ) (r c u : ℝ) : ℝ :=
  ∫ s in E.Tj..u, (flow r s * price (c+s)) *
    (g (E.cumulativeExperience theta c) * h (E.cumulativeExperience theta c))

theorem paper_transition_valuation (E : Economy) (theta g h price : ℝ → ℝ)
    (r c ζ : ℝ) (hi : IntervalIntegrable (fun s => flow r s * price (c+s)) volume E.Tj E.T) :
    let e := E.cumulativeExperience theta c
    let B := careerReview E theta g h price r c
    B E.T = g e * h e * (∫ s in E.Tj..E.T, Real.exp (-r*s) * price (c+s)) ∧
    Tendsto B (𝓝[<] E.T) (𝓝 (B E.T)) ∧
    (g e = 0 → B E.T = 0) ∧ B E.T - ζ * B E.T = (1-ζ) * B E.T := by
  intro e B
  have he (u : ℝ) : B u = g e * h e * (∫ s in E.Tj..u, flow r s * price (c+s)) := by
    unfold B careerReview e
    rw [intervalIntegral.integral_mul_const, mul_comm]
  refine ⟨he _, ?_, fun hz => by rw [he,hz,zero_mul,zero_mul], by ring⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := E.Tj) (b := E.T))
  have hl : Tendsto (fun u => ∫ s in E.Tj..u, flow r s * price (c+s)) (𝓝[<] E.T)
      (𝓝 (∫ s in E.Tj..E.T, flow r s * price (c+s))) := by
    apply (hc E.T right_mem_uIcc).tendsto.mono_left
    apply nhdsWithin_le_of_mem
    rw [uIcc_of_le E.Tj_lt_T.le]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds E.Tj_lt_T)] with u hu hl
    exact ⟨le_of_lt hl, le_of_lt hu⟩
  rw [he E.T]
  exact (hl.const_mul (g e * h e)).congr' (Eventually.of_forall (fun u => (he u).symm))

theorem paper_constant_valuation (E : Economy) (g h : ℝ → ℝ)
    (r c θ w : ℝ) (hr : 0 < r) :
    careerReview E (fun _ => θ) g h (fun _ => w) r c E.T =
      Economy.externalityResidual w (g (E.eBar θ)) (h (E.eBar θ)) (E.Lambda r) := by
  unfold careerReview flow
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    E.intervalIntegral_exp_neg_eq_Lambda hr, E.cumulativeExperience_const]
  unfold Economy.externalityResidual Economy.eBar
  ring

/-- Split each cohort before applying promotion. The full-deployment term vanishes. -/
def reviewFromChoice (E : Economy) (M : ExposureModel) (m : ℝ → ℝ) (c : ℝ) : ℝ :=
  let e := fun θ => E.cumulativeExperience (fun _ => θ) c
  m c * (E.gHard (e M.thetaL) * e M.thetaL ^ M.a) +
  (1-m c) * (E.gHard (e M.thetaBar) * e M.thetaBar ^ M.a)

theorem paper_choice_to_stock (E : Economy) (M : ExposureModel)
    (hJ : E.Tj = M.Tj) (hT : E.T = M.T) (hn : E.nu = M.nu)
    (hL : M.thetaL ≤ E.thetaStar) (hB : E.thetaStar < M.thetaBar) (m : ℝ → ℝ) (t : ℝ) :
    (∀ c, reviewFromChoice E M m c = m c * M.eL ^ M.a) ∧
    E.nu * (∫ c in t-E.T..t-E.Tj, reviewFromChoice E M m c) = M.stock m t := by
  have eL (c : ℝ) : E.cumulativeExperience (fun _ => M.thetaL) c = M.eL := by
    rw [E.cumulativeExperience_const, hJ]
    rfl
  have h1 : E.gHard M.eL = 1 := by
    apply E.gHard_of_ge
    have h := (E.eBar_ge_tauStar_iff_theta_le_thetaStar _).mpr hL
    simpa [ExposureModel.eL,Economy.eBar,hJ] using h
  have h2 (c : ℝ) : E.gHard (E.cumulativeExperience (fun _ => M.thetaBar) c) = 0 := by
    rw [E.cumulativeExperience_const]
    exact E.gHard_of_lt (lt_of_not_ge (fun h => (not_le_of_gt hB)
      ((E.eBar_ge_tauStar_iff_theta_le_thetaStar _).mp h)))
  have hv (c : ℝ) : reviewFromChoice E M m c = m c * M.eL ^ M.a := by
    simp only [reviewFromChoice, eL, h1, h2, one_mul, zero_mul, mul_zero, add_zero]
  refine ⟨hv, ?_⟩
  rw [funext hv, hT,hJ,hn,intervalIntegral.integral_of_le (sub_le_sub_left M.Tj_lt_T.le _),
    integral_mul_const, ← integral_Ico_eq_integral_Ioc]
  unfold ExposureModel.stock ExposureModel.VL window
  have hs := sub_pos.mpr M.Tj_lt_T
  field_simp

theorem paper_draft_cost (M : ExposureModel) (m : ℝ → ℝ) (t : ℝ) :
    M.drafts m t = M.Gtheta M.thetaBar - M.nu *
      (∫ c in Ico (t-M.Tj) t, m c * (M.deltaG/(M.nu*M.Tj))) := by
  unfold ExposureModel.drafts window
  rw [sub_zero, integral_mul_const]
  have hn := M.nu_pos
  have hj := M.Tj_pos
  field_simp

open VerificationAsymmetry.Economy in
theorem paper_last_target (E : Economy) (F : ℝ → ℝ → ℝ) (V b : ℝ) (wG wV : ℝ → ℝ)
    (P : E.CESPricePathOn F (fun _ => V) wG wV (Icc (0 : ℝ) 1))
    (hK : E.LG < E.KAI) (hb : 0 < b) (he : E.Gstar V b = E.KAI) :
    thetaInvMarginalProductInf wG wV b = 1 ∧
    ∀ r > b, marginalProductCrossingSet wG wV r = ∅ := by
  have ht : E.thetaInv V b = 1 := by
    unfold Economy.thetaInv
    rw [he, div_self (sub_pos.mpr hK).ne']
  have h1 := E.wageRatio_thetaInv_eq_target V b (P.hV_pos 0 ⟨le_rfl, zero_le_one⟩) hb hK P.hrho_lt
  rw [ht, ← E.direct_ratio_path P (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)] at h1
  have least : IsLeast (marginalProductCrossingSet wG wV b) 1 := by
    refine ⟨⟨⟨zero_le_one,le_rfl⟩,h1.ge⟩,?_⟩
    rintro t ⟨h,hb'⟩
    by_contra! hlt
    exact (not_lt_of_ge (h1.le.trans hb'))
      (E.direct_paper_theorem9_wage_ratio_strict_atomic F V wG wV P hK h.1 le_rfl hlt)
  refine ⟨least.csInf_eq,?_⟩
  intro r hr
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨h,hc⟩
  have hf := E.direct_paper_theorem9_wage_ratio_monotone_atomic F V wG wV P hK.le h.1 le_rfl h.2
  exact (not_lt_of_ge ((hc.trans hf).trans h1.le)) hr

end
end VerificationAsymmetry.Revision
#print axioms VerificationAsymmetry.Revision.paper_transition_valuation
#print axioms VerificationAsymmetry.Revision.paper_constant_valuation
#print axioms VerificationAsymmetry.Revision.paper_choice_to_stock
#print axioms VerificationAsymmetry.Revision.paper_draft_cost
#print axioms VerificationAsymmetry.Revision.paper_last_target
