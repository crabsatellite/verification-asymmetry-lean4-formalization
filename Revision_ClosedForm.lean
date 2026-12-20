import Revision_Transition

namespace VerificationAsymmetry.Revision

open Filter Set MeasureTheory
open scoped Topology

theorem step_experience_on_straddle (E : Economy) (theta0 theta1 c : ℝ)
    (hc0 : -E.Tj ≤ c) (hc1 : c ≤ 0) :
    E.stepExperience theta0 theta1 c =
      (1 - theta1) * E.Tj - (theta1 - theta0) * c := by
  by_cases hc : c ≤ -E.Tj
  · have he : c = -E.Tj := le_antisymm hc hc0
    rw [E.stepExperience_pre theta0 theta1 c hc, he]
    ring
  · rw [E.stepExperience_straddle theta0 theta1 c hc hc1]
    ring

theorem step_integral_split (E : Economy) (theta0 theta1 a lo hi : ℝ)
    (ha : 0 < a) (hlo : lo ≤ hi) (hhi : -E.Tj ≤ hi) (hhi0 : hi ≤ 0) :
    (∫ c in lo..hi, (E.stepExperience theta0 theta1 c) ^ a) =
      ((1 - theta0) * E.Tj) ^ a * max (-E.Tj - lo) 0 +
      ∫ c in max lo (-E.Tj)..hi,
        ((1 - theta1) * E.Tj - (theta1 - theta0) * c) ^ a := by
  have hf : Continuous (fun c => (E.stepExperience theta0 theta1 c) ^ a) :=
    (step_experience_continuous E theta0 theta1).rpow_const (fun _ => Or.inr ha.le)
  have hstraddle : ∀ x y, -E.Tj ≤ x → x ≤ y → y ≤ 0 →
      (∫ c in x..y, (E.stepExperience theta0 theta1 c) ^ a) =
        ∫ c in x..y, ((1 - theta1) * E.Tj - (theta1 - theta0) * c) ^ a := by
    intro x y hx hxy hy
    apply intervalIntegral.integral_congr
    intro c hc
    rw [uIcc_of_le hxy] at hc
    dsimp only
    rw [step_experience_on_straddle E theta0 theta1 c (le_trans hx hc.1) (le_trans hc.2 hy)]
  by_cases hl : lo ≤ -E.Tj
  · rw [max_eq_right hl, max_eq_left (by linarith : 0 ≤ -E.Tj - lo)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) lo (-E.Tj))
      (hf.intervalIntegrable (μ := volume) (-E.Tj) hi)]
    rw [hstraddle (-E.Tj) hi le_rfl hhi hhi0]
    have hpre : (∫ c in lo..-E.Tj, (E.stepExperience theta0 theta1 c) ^ a) =
        ((1 - theta0) * E.Tj) ^ a * (-E.Tj - lo) := by
      have heq : (∫ c in lo..-E.Tj, (E.stepExperience theta0 theta1 c) ^ a) =
          ∫ _ in lo..-E.Tj, ((1 - theta0) * E.Tj) ^ a := by
        apply intervalIntegral.integral_congr
        intro c hc
        rw [uIcc_of_le hl] at hc
        dsimp only
        rw [E.stepExperience_pre theta0 theta1 c hc.2]
      rw [heq, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hpre]
  · rw [max_eq_left (le_of_not_ge hl), max_eq_right (by linarith : -E.Tj - lo ≤ 0),
      mul_zero, zero_add]
    exact hstraddle lo hi (le_of_not_ge hl) hlo hhi0

noncomputable def closedTransitionStock (E : Economy) (theta0 theta1 a t : ℝ) : ℝ :=
  E.nu * ((1 - theta0) * E.Tj) ^ a * max (E.Ts - t) 0 +
    if min (t - E.Tj) (-E.cStar theta0 theta1) > max (t - E.T) (-E.Tj) then
      E.nu * ((((1 - theta1) * E.Tj - (theta1 - theta0) * max (t - E.T) (-E.Tj)) ^ (a + 1)) -
        (((1 - theta1) * E.Tj - (theta1 - theta0) * min (t - E.Tj) (-E.cStar theta0 theta1)) ^ (a + 1))) /
        ((theta1 - theta0) * (a + 1))
    else 0

theorem exact_step_closed_form (E : Economy) (theta0 theta1 a t : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (ha : 0 < a) (ht0 : 0 ≤ t) :
    E.exactStepStock theta0 theta1 (fun e => e ^ a) t =
      closedTransitionStock E theta0 theta1 a t := by
  obtain ⟨hc0, hc1⟩ := E.cStar_mem_open_interval h0 h1
  have hd : 0 < theta1 - theta0 := by linarith
  have hupper : -E.Tj ≤ min (t - E.Tj) (-E.cStar theta0 theta1) :=
    le_min (by linarith) (by linarith)
  have hupper0 : min (t - E.Tj) (-E.cStar theta0 theta1) ≤ 0 :=
    le_trans (min_le_right _ _) (by linarith)
  by_cases ht : t < E.T - E.cStar theta0 theta1
  · have hlu : t - E.T < min (t - E.Tj) (-E.cStar theta0 theta1) :=
      lt_min (by linarith [E.Tj_lt_T]) (by linarith)
    have hmax : max (t - E.T) (-E.Tj) ≤ min (t - E.Tj) (-E.cStar theta0 theta1) :=
      max_le hlu.le hupper
    rw [step_stock_clipped, max_eq_right hlu.le,
      step_integral_split E theta0 theta1 a (t - E.T) _ ha hlu.le hupper hupper0]
    unfold closedTransitionStock
    rw [show -E.Tj - (t - E.T) = E.Ts - t by unfold Economy.Ts; ring]
    by_cases hu : max (t - E.T) (-E.Tj) < min (t - E.Tj) (-E.cStar theta0 theta1)
    · rw [if_pos hu, straddling_integral_closed _ _ _ _ _ hd ha]
      ring
    · have he := le_antisymm hmax (le_of_not_gt hu)
      rw [if_neg hu, he, intervalIntegral.integral_same]
      ring
  · have hlate : E.T - E.cStar theta0 theta1 ≤ t := le_of_not_gt ht
    have hTs : E.Ts ≤ t := by unfold Economy.Ts; linarith
    have hempty : ¬ min (t - E.Tj) (-E.cStar theta0 theta1) >
        max (t - E.T) (-E.Tj) := by
      have hu := min_le_right (t - E.Tj) (-E.cStar theta0 theta1)
      have hl := le_max_left (t - E.T) (-E.Tj)
      linarith
    rw [E.exactStepStock_zero_after_last_straddle theta0 theta1 (fun e => e ^ a) hlate]
    simp only [closedTransitionStock, if_neg hempty, max_eq_right (sub_nonpos.mpr hTs),
      mul_zero, add_zero]

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.step_integral_split
#print axioms VerificationAsymmetry.Revision.exact_step_closed_form
