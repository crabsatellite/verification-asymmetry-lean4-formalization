import Revision_Incidence

namespace VerificationAsymmetry.Revision
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem paper_practice_hours (E : Economy) (theta : ℝ → ℝ) (c : ℝ)
    (hm : Measurable theta) (hb : ∀ s, theta s ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun s => 1 - theta s) (Ioc c (c+E.Tj)) ∧
      E.cumulativeExperience theta c ∈ Icc 0 E.Tj := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioc c (c+E.Tj)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hf : IntegrableOn (fun s => 1 - theta s) (Ioc c (c+E.Tj)) := by
    apply hi.mono' (measurable_const.sub hm).aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hb s).2)]
    exact sub_le_self 1 (hb s).1
  have h := E.Tj_pos
  refine ⟨hf, ?_⟩
  unfold Economy.cumulativeExperience
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine ⟨integral_nonneg (fun s => sub_nonneg.mpr (hb s).2), ?_⟩
  have hh := integral_mono hf hi (fun s => sub_le_self 1 (hb s).1)
  simpa [setIntegral_const,Real.volume_real_Ioc,max_eq_left h.le] using hh

theorem paper_capacity_before_count (E : Economy) (q p a t : ℝ)
    (hq : q < E.thetaStar) (hp : E.thetaStar < p) (ha : 0 < a)
    (ht : 0 < t) (hS : t < E.Ts) (hJ : t < E.Tj - E.cStar q p) :
    let d := E.nu * ((((1-q)*E.Tj - (p-q)*t) ^ a) - ((1-q)*E.Tj)^a)
    E.exactStepStock q p (fun _ => 1) t = E.nu * E.Ts ∧
    HasDerivAt (E.exactStepStock q p (fun e => e ^ a)) d t ∧ d < 0 := by
  intro d
  have hT := E.Tj_lt_T
  have hL : t - E.T ≤ -E.Tj := by unfold Economy.Ts at hS; linarith
  have hr : t - E.Tj ≤ -E.cStar q p := by linarith
  have hc := (E.cStar_mem_open_interval hq hp).1
  have he : E.stepExperience q p (t-E.Tj) = (1-q)*E.Tj - (p-q)*t := by
    rw [step_experience_on_straddle E q p _ (by linarith) (by linarith)]
    ring
  have hu : 0 < (1-q)*E.Tj - (p-q)*t := by
    rw [← he]
    exact lt_of_lt_of_le E.tauStar_pos ((E.stepExperience_ge_tauStar_iff hq hp).mpr hr)
  have hd : d < 0 := by
    exact mul_neg_of_pos_of_neg E.nu_pos (sub_neg.mpr
      (Real.rpow_lt_rpow hu.le (sub_lt_self _ (mul_pos (hq.trans hp |> sub_pos.mpr) ht)) ha))
  refine ⟨?_, ?_, hd⟩
  · unfold Economy.exactStepStock
    rw [integral_cutoff _ _ _ _ (by linarith), min_eq_left hr,
        max_eq_right (by linarith),intervalIntegral.integral_const]
    simp [Economy.Ts,smul_eq_mul]
    <;> ring
  let f : ℝ → ℝ := fun c => (E.stepExperience q p c)^a
  have hf : Continuous f :=
    (step_experience_continuous E q p).rpow_const (fun _ => Or.inr ha.le)
  let H := fun u => ∫ c in (0:ℝ)..u, f c
  have hder (b : ℝ) : HasDerivAt (fun u => H (u-b)) (f (t-b)) t := by
    have hh : HasDerivAt H (f (t-b)) (t-b) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa only [mul_one, Function.comp_def] using hh.comp t ((hasDerivAt_id' t).sub_const b)
  have hraw := ((hder E.Tj).sub (hder E.T)).const_mul E.nu
  have heq : d = E.nu * (f (t-E.Tj)-f (t-E.T)) := by
    unfold f
    rw [he, E.stepExperience_pre q p _ hL]
  rw [heq]
  apply hraw.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hJ] with u hu'
  change u < E.Tj - E.cStar q p at hu'
  rw [step_stock_clipped, min_eq_left (by linarith), max_eq_right (by linarith)]
  change E.nu * (∫ c in u-E.T..u-E.Tj, f c) = E.nu * (H (u-E.Tj) - H (u-E.T))
  unfold H
  have ha' := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (u-E.T)) (hf.intervalIntegrable (μ := volume) (u-E.T) (u-E.Tj))
  congr 1
  linarith

theorem paper_training_gain (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (heta : M.eta = E.eta) (hr : M.rho = E.rho) (hl : M.lam = E.lam)
    (x ζ : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (he : ζ * M.R x = M.Rhat)
    (f : ℝ → ℝ) (hm : Measurable f) (hb : ∀ c, |f c| ≤ 1) (hz : ∀ c < 0, f c = 0) :
    HasDerivAt (fun u => M.pv E (fun c => x + u * f c))
      (M.nu * (∫ c in Ici (0:ℝ), flow M.r c * f c) *
       ((1 - ζ) * (P.wV (M.Gm x) (M.Vm x) * M.eL ^ M.a * M.Lam))) 0 := by
  have h := paper_output_variation M E P hr x hx f hm hb hz
  dsimp only at h
  rw [paper_interior_value M E P heta hr hl x ζ hx he] at h
  exact h

end
end VerificationAsymmetry.Revision
#print axioms VerificationAsymmetry.Revision.paper_practice_hours
#print axioms VerificationAsymmetry.Revision.paper_capacity_before_count
#print axioms VerificationAsymmetry.Revision.paper_training_gain
