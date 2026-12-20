import Revision_Boundaries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace VerificationAsymmetry.Revision

open Filter Set MeasureTheory
open scoped Topology

theorem step_experience_continuous (E : Economy) (theta0 theta1 : ℝ) :
    Continuous (E.stepExperience theta0 theta1) := by
  have hmiddle : Continuous (fun c : ℝ =>
      (1 - theta0) * (-c) + (1 - theta1) * (c + E.Tj)) := by fun_prop
  have htail : Continuous (fun c : ℝ => if c ≤ 0 then
      (1 - theta0) * (-c) + (1 - theta1) * (c + E.Tj)
      else (1 - theta1) * E.Tj) := by
    apply hmiddle.if_le continuous_const continuous_id continuous_const
    intro c hc
    change c = 0 at hc
    simp [hc]
  unfold Economy.stepExperience
  apply continuous_const.if_le htail continuous_id continuous_const
  intro c hc
  change c = -E.Tj at hc
  have hc0 : c ≤ 0 := by linarith [E.Tj_pos]
  simp only [if_pos hc0]
  rw [hc]
  ring

theorem integral_cutoff (f : ℝ → ℝ) (a b cutoff : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, if x ≤ cutoff then f x else 0) =
      ∫ x in a..max a (min b cutoff), f x := by
  by_cases hac : a ≤ cutoff
  · rw [max_eq_right (le_min hab hac)]
    by_cases hbc : b ≤ cutoff
    · rw [min_eq_left hbc]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      simp [le_trans hx.2 hbc]
    · rw [min_eq_right (le_of_not_ge hbc)]
      exact intervalIntegral.integral_indicator (f := f) ⟨hac, le_of_not_ge hbc⟩
  · rw [max_eq_left (le_trans (min_le_right b cutoff) (le_of_not_ge hac))]
    simp only [intervalIntegral.integral_same]
    apply intervalIntegral.integral_zero_ae
    filter_upwards with x
    intro hx
    rw [uIoc_of_le hab] at hx
    simp [show ¬ x ≤ cutoff by linarith [hx.1]]

theorem step_stock_clipped (E : Economy) (theta0 theta1 a t : ℝ) :
    E.exactStepStock theta0 theta1 (fun e => e ^ a) t =
      E.nu * ∫ c in t - E.T..max (t - E.T) (min (t - E.Tj) (-E.cStar theta0 theta1)),
        (E.stepExperience theta0 theta1 c) ^ a := by
  unfold Economy.exactStepStock
  rw [integral_cutoff _ _ _ _ (by linarith [E.Tj_lt_T])]

theorem step_stock_positive_before (E : Economy) (theta0 theta1 a t : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1) (ha : 0 < a)
    (ht : t < E.T - E.cStar theta0 theta1) :
    0 < E.exactStepStock theta0 theta1 (fun e => e ^ a) t := by
  have hl : t - E.T < min (t - E.Tj) (-E.cStar theta0 theta1) :=
    lt_min (by linarith [E.Tj_lt_T]) (by linarith)
  have hf : Continuous (fun c => (E.stepExperience theta0 theta1 c) ^ a) :=
    (step_experience_continuous E theta0 theta1).rpow_const (fun _ => Or.inr ha.le)
  have hp : ∀ c ∈ Icc (t - E.T) (min (t - E.Tj) (-E.cStar theta0 theta1)),
      0 < (E.stepExperience theta0 theta1 c) ^ a := by
    intro c hc
    have hcut := le_trans hc.2 (min_le_right _ _)
    exact Real.rpow_pos_of_pos
      (lt_of_lt_of_le E.tauStar_pos ((E.stepExperience_ge_tauStar_iff h0 h1).mpr hcut)) a
  rw [step_stock_clipped, max_eq_right hl.le]
  exact mul_pos E.nu_pos (intervalIntegral.integral_pos hl hf.continuousOn
    (fun c hc => (hp c ⟨hc.1.le, hc.2⟩).le)
    ⟨t - E.T, ⟨le_rfl, hl.le⟩, hp _ ⟨le_rfl, hl.le⟩⟩)

theorem continuous_integral_endpoints (f lo hi : ℝ → ℝ)
    (hf : Continuous f) (hlo : Continuous lo) (hhi : Continuous hi) :
    Continuous (fun t => ∫ x in lo t..hi t, f x) := by
  have hprim : Continuous (fun y => ∫ x in (0 : ℝ)..y, f x) :=
    (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have heq : (fun t => ∫ x in lo t..hi t, f x) =
      (fun t => (∫ x in (0 : ℝ)..hi t, f x) - ∫ x in (0 : ℝ)..lo t, f x) := by
    funext t
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (lo t))
      (hf.intervalIntegrable (μ := volume) (lo t) (hi t))
    linarith
  rw [heq]
  exact (hprim.comp hhi).sub (hprim.comp hlo)

theorem step_stock_continuous (E : Economy) (theta0 theta1 a : ℝ) (ha : 0 < a) :
    Continuous (E.exactStepStock theta0 theta1 (fun e => e ^ a)) := by
  have hf : Continuous (fun c => (E.stepExperience theta0 theta1 c) ^ a) :=
    (step_experience_continuous E theta0 theta1).rpow_const (fun _ => Or.inr ha.le)
  have hc := continuous_integral_endpoints
    (fun c => (E.stepExperience theta0 theta1 c) ^ a)
    (fun t => t - E.T)
    (fun t => max (t - E.T) (min (t - E.Tj) (-E.cStar theta0 theta1)))
    hf (by fun_prop) (by fun_prop)
  have heq : E.exactStepStock theta0 theta1 (fun e => e ^ a) =
      (fun t => E.nu * ∫ c in t - E.T..max (t - E.T) (min (t - E.Tj) (-E.cStar theta0 theta1)),
        (E.stepExperience theta0 theta1 c) ^ a) := by
    funext t
    exact step_stock_clipped E theta0 theta1 a t
  rw [heq]
  exact continuous_const.mul hc

theorem step_stock_limit_at_extinction (E : Economy) (theta0 theta1 a : ℝ) (ha : 0 < a) :
    Tendsto (E.exactStepStock theta0 theta1 (fun e => e ^ a))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) (𝓝 0) := by
  have hc := ((step_stock_continuous E theta0 theta1 a ha).continuousAt
    (x := E.T - E.cStar theta0 theta1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (E.T - E.cStar theta0 theta1)))
  simpa only [E.exactStepStock_zero_after_last_straddle theta0 theta1 (fun e => e ^ a) le_rfl]
    using hc

theorem straddling_integral_closed (E1 d a lo hi : ℝ) (hd : 0 < d) (ha : 0 < a) :
    (∫ c in lo..hi, (E1 - d * c) ^ a) =
      ((E1 - d * lo) ^ (a + 1) - (E1 - d * hi) ^ (a + 1)) / (d * (a + 1)) := by
  rw [intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x ^ a) (ne_of_gt hd) E1,
    integral_rpow (Or.inl (by linarith : -1 < a))]
  simp only [smul_eq_mul]
  field_simp

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.step_stock_clipped
#print axioms VerificationAsymmetry.Revision.step_stock_positive_before
#print axioms VerificationAsymmetry.Revision.step_stock_continuous
#print axioms VerificationAsymmetry.Revision.step_stock_limit_at_extinction
#print axioms VerificationAsymmetry.Revision.straddling_integral_closed
