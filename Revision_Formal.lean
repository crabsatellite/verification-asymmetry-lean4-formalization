import VerificationAsymmetry.AtomicPaperClaimBindings
import Mathlib.Tactic

/- Revision additions. The baseline public release remains unchanged.
   Every theorem below follows the displayed manuscript objects and guards. -/
namespace VerificationAsymmetry.Revision

open Filter Set MeasureTheory
open scoped Topology

variable (E : Economy)

noncomputable def learningExperience (chi theta : ℝ) : ℝ :=
  E.Tj * (1 - (1 - chi) * theta)

noncomputable def learningCutoff (chi : ℝ) : ℝ :=
  (1 - E.tauStar / E.Tj) / (1 - chi)

noncomputable def learningCumulativeExperience
    (chi : ℝ) (theta : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ s in c..c + E.Tj, ((1 - theta s) + chi * theta s)

theorem learning_cumulative_constant (chi theta c : ℝ) :
    learningCumulativeExperience E chi (fun _ => theta) c =
      learningExperience E chi theta := by
  simp only [learningCumulativeExperience, learningExperience,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

noncomputable def learningTimeStock
    (chi : ℝ) (theta : ℝ → ℝ) (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  E.nu * ∫ c in t - E.T..t - E.Tj,
    g (learningCumulativeExperience E chi theta c) *
      h (learningCumulativeExperience E chi theta c)

theorem learning_stationary_stock (chi theta t : ℝ) (g h : ℝ → ℝ) :
    learningTimeStock E chi (fun _ => theta) g h t =
      E.nu * E.Ts * g (learningExperience E chi theta) *
        h (learningExperience E chi theta) := by
  unfold learningTimeStock
  simp_rw [learning_cumulative_constant]
  simp [Economy.Ts] <;> ring

theorem learning_experience_at_one (chi : ℝ) :
    learningExperience E chi 1 = chi * E.Tj := by
  unfold learningExperience
  ring

theorem learning_qualification_iff (chi theta : ℝ) (hchi : chi < 1) :
    E.tauStar ≤ learningExperience E chi theta ↔ theta ≤ learningCutoff E chi := by
  unfold learningExperience learningCutoff
  rw [le_div_iff₀ (sub_pos.mpr hchi)]
  constructor
  · intro h
    have hf : E.tauStar / E.Tj ≤ 1 - (1 - chi) * theta := by
      apply (div_le_iff₀ E.Tj_pos).mpr
      nlinarith [h]
    nlinarith [hf]
  · intro h
    have hf : E.tauStar / E.Tj ≤ 1 - (1 - chi) * theta := by nlinarith
    have hmul := (div_le_iff₀ E.Tj_pos).mp hf
    nlinarith [hmul]

theorem learning_experience_floor (chi theta : ℝ)
    (hchi : chi ≤ 1) (htheta : theta ≤ 1) :
    chi * E.Tj ≤ learningExperience E chi theta := by
  have hprod : 0 ≤ (1 - chi) * (1 - theta) :=
    mul_nonneg (sub_nonneg.mpr hchi) (sub_nonneg.mpr htheta)
  have hscaled := mul_nonneg E.Tj_pos.le hprod
  unfold learningExperience
  nlinarith [hscaled]

theorem learning_all_qualify (chi theta : ℝ)
    (hchi_le : chi ≤ 1) (htheta : theta ≤ 1)
    (hchi_ge : E.tauStar / E.Tj ≤ chi) :
    E.tauStar ≤ learningExperience E chi theta := by
  exact le_trans ((div_le_iff₀ E.Tj_pos).mp hchi_ge)
    (learning_experience_floor E chi theta hchi_le htheta)

theorem learning_cutoff_lt_one_iff (chi : ℝ) (hchi : chi < 1) :
    learningCutoff E chi < 1 ↔ chi < E.tauStar / E.Tj := by
  unfold learningCutoff
  rw [div_lt_one (sub_pos.mpr hchi)]
  constructor <;> intro h <;> linarith

theorem learning_cutoff_interior (chi : ℝ)
    (hchi : chi < E.tauStar / E.Tj) :
    learningCutoff E chi ∈ Ioo (0 : ℝ) 1 := by
  have hfrac : E.tauStar / E.Tj < 1 :=
    (div_lt_one E.Tj_pos).mpr E.tauStar_lt_Tj
  have hc : chi < 1 := lt_trans hchi hfrac
  constructor
  · exact div_pos (sub_pos.mpr hfrac) (sub_pos.mpr hc)
  · exact (learning_cutoff_lt_one_iff E chi hc).mpr hchi

noncomputable def learningHardStock (chi theta a : ℝ) : ℝ :=
  E.nu * E.Ts * E.gHard (learningExperience E chi theta) *
    (learningExperience E chi theta) ^ a

theorem learning_hard_stock_zero_iff (chi theta a : ℝ) (hchi : chi < 1) :
    learningHardStock E chi theta a = 0 ↔ learningCutoff E chi < theta := by
  have hcoeff : 0 < E.nu * E.Ts := mul_pos E.nu_pos E.Ts_pos
  unfold learningHardStock
  by_cases hq : E.tauStar ≤ learningExperience E chi theta
  · have hpos : 0 < learningExperience E chi theta :=
      lt_of_lt_of_le E.tauStar_pos hq
    have hr : 0 < (learningExperience E chi theta) ^ a :=
      Real.rpow_pos_of_pos hpos _
    have hcut := (learning_qualification_iff E chi theta hchi).mp hq
    simp [Economy.gHard, hq, ne_of_gt (mul_pos hcoeff hr), not_lt.mpr hcut]
  · have hcut : learningCutoff E chi < theta :=
      lt_of_not_ge (fun h => hq ((learning_qualification_iff E chi theta hchi).mpr h))
    simp [Economy.gHard, hq, hcut]

theorem learning_smooth_endpoint_pos (chi a b : ℝ) (hchi : 0 < chi) :
    0 < E.nu * E.Ts * (chi * E.Tj) ^ a *
      min ((chi * E.Tj / E.tauStar) ^ b) 1 := by
  have he : 0 < chi * E.Tj := mul_pos hchi E.Tj_pos
  exact mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos he _))
    (lt_min (Real.rpow_pos_of_pos (div_pos he E.tauStar_pos) _) zero_lt_one)

theorem partial_capture_normalization
    (junior future capture : ℝ)
    (hjunior : 0 < junior) (hfuture : 0 ≤ future)
    (hcapture : 0 ≤ capture) :
    ((junior + future) - (junior + capture * future)) /
        (junior + capture * future) =
      (1 - capture) * (future / junior) / (1 + capture * (future / junior)) := by
  have htotal : 0 < junior + capture * future :=
    add_pos_of_pos_of_nonneg hjunior (mul_nonneg hcapture hfuture)
  have hratio : 0 < 1 + capture * (future / junior) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hcapture (div_nonneg hfuture hjunior.le))
  field_simp [ne_of_gt hjunior, ne_of_gt htotal, ne_of_gt hratio] <;> ring

theorem paper_partial_capture_normalization
    (junior future capture : ℝ)
    (hjunior : 0 < junior) (hfuture : 0 ≤ future)
    (hcapture : capture ∈ Icc (0 : ℝ) 1) :
    ((junior + future) - (junior + capture * future)) /
        (junior + capture * future) =
      (1 - capture) * (future / junior) / (1 + capture * (future / junior)) :=
  partial_capture_normalization junior future capture hjunior hfuture hcapture.1

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.learning_qualification_iff
#print axioms VerificationAsymmetry.Revision.learning_cumulative_constant
#print axioms VerificationAsymmetry.Revision.learning_stationary_stock
#print axioms VerificationAsymmetry.Revision.learning_hard_stock_zero_iff
#print axioms VerificationAsymmetry.Revision.learning_all_qualify
#print axioms VerificationAsymmetry.Revision.learning_smooth_endpoint_pos
#print axioms VerificationAsymmetry.Revision.partial_capture_normalization
#print axioms VerificationAsymmetry.Revision.paper_partial_capture_normalization
