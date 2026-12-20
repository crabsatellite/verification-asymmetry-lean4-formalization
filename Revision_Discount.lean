import Revision_Exposure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace VerificationAsymmetry.Revision
open MeasureTheory Set Filter
noncomputable section

def flow (r t : ℝ) := Real.exp (-r * t)
def window (f : ℝ → ℝ) (a b t : ℝ) := ∫ c in Ico (t-b) (t-a), f c

theorem flow_integrable (r : ℝ) (hr : 0 < r) :
    Integrable (flow r) (volume.restrict (Ici 0)) := by
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0)

theorem discounted_bounded (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ c, |f c| ≤ 1) (hz : ∀ c < 0, f c = 0) :
    Integrable (fun c => flow r c * f c) := by
  have hi := (integrable_indicator_iff measurableSet_Ici).mpr (flow_integrable r hr)
  apply hi.mono' (by unfold flow; fun_prop)
  filter_upwards with c
  by_cases hc : 0 ≤ c
  · rw [indicator_of_mem (show c ∈ Ici (0:ℝ) from hc), Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < flow r c from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hb c)
  · rw [indicator_of_notMem (show c ∉ Ici (0:ℝ) from hc), hz c (lt_of_not_ge hc)]
    simp

def active (a b : ℝ) : Set (ℝ × ℝ) := {z | z.1 + a < z.2 ∧ z.2 ≤ z.1 + b}

theorem active_measurable (a b : ℝ) : MeasurableSet (active a b) :=
  (measurableSet_lt (measurable_fst.add_const a) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const b))

theorem window_measurable (f : ℝ → ℝ) (hf : Measurable f) (a b : ℝ) :
    Measurable (window f a b) := by
  have h : Measurable (fun p : ℝ × ℝ => (Ico (p.2-b) (p.2-a)).indicator f p.1) := by
    have hq : (fun p : ℝ × ℝ => (Ico (p.2-b) (p.2-a)).indicator f p.1) =
        (active a b).indicator (fun p => f p.1) := by
      funext p
      simp [indicator, active, lt_sub_iff_add_lt, and_comm]
    rw [hq]
    exact (hf.comp measurable_fst).indicator (active_measurable a b)
  have he : window f a b =
      fun t => ∫ c, (Ico (t-b) (t-a)).indicator f c := by
    funext t
    rw [integral_indicator measurableSet_Ico, window]
  rw [he]
  exact (h.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable

theorem window_sub_const (m : ℝ → ℝ) (hm : Measurable m) (hb : ∀ c, m c ∈ Icc (0:ℝ) 1)
    (x a b t : ℝ) (hab : a ≤ b) :
    window (fun c => m c - x) a b t = window m a b t - (b-a)*x ∧
    window m a b t ∈ Icc 0 (b-a) := by
  have hi : IntegrableOn m (Ico (t-b) (t-a)) := by
    apply (integrableOn_const (s := Ico (t-b) (t-a)) (μ := volume)
      (C := (1:ℝ)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono' hm.aestronglyMeasurable
    filter_upwards with c
    simpa [Real.norm_eq_abs, abs_of_nonneg (hb c).1] using (hb c).2
  have hconst (z : ℝ) : (∫ _ in Ico (t-b) (t-a), z) = (b-a)*z := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, show t-a-(t-b)=b-a by ring,
      max_eq_left (sub_nonneg.mpr hab)]
  unfold window
  refine ⟨?_, integral_nonneg (fun c => (hb c).1), ?_⟩
  · rw [integral_sub hi (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)), hconst]
  · have h := integral_mono hi (integrableOn_const (s := Ico (t-b) (t-a)) (μ := volume)
      (C := (1:ℝ)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) (fun c => (hb c).2)
    simpa [hconst] using h

/-- Swap calendar time and entry time. The prehistory deviation is zero. -/
theorem paper_discounted_window (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ c, |f c| ≤ 1) (hz : ∀ c < 0, f c = 0)
    (L : ℝ) (hL : ∀ c, (∫ t in (c+a)..(c+b), Real.exp (-r*t)) = flow r c * L) :
    Integrable (fun t => flow r t * window f a b t) (volume.restrict (Ici 0)) ∧
    (∫ t in Ici (0:ℝ), flow r t * window f a b t) =
      (∫ c in Ici (0:ℝ), flow r c * f c) * L := by
  let k : ℝ → ℝ → ℝ := fun c t => (Ioc (c+a) (c+b)).indicator (flow r) t * f c
  have hmeas : Measurable (Function.uncurry k) := by
    have he : Function.uncurry k =
        fun z => (active a b).indicator (fun p => flow r p.2) z * f z.1 := by
      funext z
      simp [Function.uncurry, k, active, indicator]
    rw [he]
    exact (Measurable.indicator (by unfold flow; fun_prop) (active_measurable a b)).mul
      (hf.comp measurable_fst)
  have hinner (c : ℝ) : Integrable (k c) := by
    have hcont : Continuous (flow r) := by unfold flow; fun_prop
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mul_const _
  have hval (c : ℝ) : (∫ t, (Ioc (c+a) (c+b)).indicator (flow r) t) = flow r c * L := by
    rw [integral_indicator measurableSet_Ioc]
    simpa only [flow, intervalIntegral.integral_of_le (show c+a ≤ c+b by linarith)] using hL c
  have hnorm (c : ℝ) : (∫ t, ‖k c t‖) = flow r c * |f c| * L := by
    have hn (t : ℝ) : ‖k c t‖ = (Ioc (c+a) (c+b)).indicator (flow r) t * |f c| := by
      unfold k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg]
      exact indicator_nonneg (fun t _ => (Real.exp_pos _).le) _
    simp_rw [hn]
    rw [integral_mul_const, hval]
    ring
  have hk : Integrable (Function.uncurry k) (volume.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨Eventually.of_forall hinner, ?_⟩
    have hi := (discounted_bounded r hr (fun c => |f c|) (by simpa only [Real.norm_eq_abs] using hf.norm)
      (fun c => by simpa using hb c) (fun c hc => by simp [hz c hc])).mul_const L
    exact hi.congr (Eventually.of_forall (fun c => (hnorm c).symm))
  have hwin (t : ℝ) : (∫ c, k c t) = flow r t * window f a b t := by
    have hw (c : ℝ) : k c t = flow r t * (Ico (t-b) (t-a)).indicator f c := by
      simp only [k, indicator, mem_Ioc, mem_Ico, sub_le_iff_le_add, lt_sub_iff_add_lt]
      by_cases h : c+a<t ∧ t≤c+b
      · simp [h.1,h.2]
      · have h' : ¬(t≤c+b ∧ c+a<t) := fun q => h ⟨q.2,q.1⟩
        simp [h,h']
    simp_rw [hw]
    rw [integral_const_mul, integral_indicator measurableSet_Ico, window]
  constructor
  · exact (hk.integral_prod_right.congr (Eventually.of_forall hwin)).restrict
  · have hneg (t : ℝ) (ht : t ∉ Ici (0:ℝ)) : flow r t * window f a b t = 0 := by
      have hn : t < 0 := lt_of_not_ge ht
      have hw : window f a b t = 0 := by
        unfold window
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro c hc
        exact hz c (lt_of_lt_of_le hc.2 (by linarith))
      rw [hw, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hneg,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (show ∀ c, c ∉ Ici (0:ℝ) → flow r c * f c = 0 from
          fun c hc => by rw [hz c (lt_of_not_ge hc), mul_zero])]
    simp_rw [← hwin]
    rw [← integral_integral_swap (f := k) hk, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with c
    unfold k
    rw [integral_mul_const, hval]
    ring
end
end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.paper_discounted_window
#print axioms VerificationAsymmetry.Revision.window_sub_const
#print axioms VerificationAsymmetry.Revision.window_measurable

