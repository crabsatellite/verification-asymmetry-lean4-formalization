import Revision_Benchmark
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace VerificationAsymmetry.Revision
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def along (E : Economy) (G V g v u : ℝ) :=
  delivery E (G + u*g) (V + u*v)
def slopeValue {E : Economy} (P : PriceSystem E) (G V g v u : ℝ) :=
  P.wG (G+u*g) (V+u*v) * g + P.wV (G+u*g) (V+u*v) * v

lemma along_support (E : Economy) (P : PriceSystem E) (hr : E.rho < 1)
    (G V g v u w : ℝ) (h : 0 < G+u*g ∧ 0 < V+u*v) (k : 0 < G+w*g ∧ 0 < V+w*v) :
    along E G V g v w ≤ along E G V g v u + slopeValue P G V g v u * (w-u) := by
  have H := paper_ces_support E P _ _ _ _ h.1 h.2 k.1 k.2.le hr
  unfold along slopeValue
  rw [delivery_eq E P h.1 h.2]
  exact H.trans_eq (by ring)

lemma along_deriv (E : Economy) (P : PriceSystem E) (hr : E.rho < 1)
    (G V g v u : ℝ) (h : 0 < G+u*g ∧ 0 < V+u*v) :
    HasDerivAt (along E G V g v) (slopeValue P G V g v u) u := by
  have hn : ∀ᶠ w in 𝓝 u, 0 < G+w*g ∧ 0 < V+w*v :=
    ((show Continuous (fun w => G+w*g) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds h.1)).and ((show Continuous (fun w => V+w*v) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds h.2))
  have hd : DifferentiableAt ℝ (along E G V g v) u := by
    have hg := h.1
    have hv := h.2
    have hl := E.lam_pos
    have he := E.eta_pos
    have hf := sub_pos.mpr E.eta_lt_one
    by_cases hz : E.rho = 0
    · unfold along
      simp only [delivery,hz,↓reduceIte]
      fun_prop (disch := first | positivity | exact Or.inl (by positivity))
    · have hh : (along E G V g v) =ᶠ[𝓝 u]
          fun w => cesExpression E.eta E.rho E.lam (G+w*g) (V+w*v) := by
        filter_upwards [hn] with w hw
        simp [along, delivery, hz, hw.2.ne']
      apply DifferentiableAt.congr_of_eventuallyEq _ hh
      unfold cesExpression
      fun_prop (disch := first | positivity | exact Or.inl (by positivity))
  let B := fun w => along E G V g v u + slopeValue P G V g v u * (w-u)
  have hm : IsLocalMin (fun w => B w - along E G V g v w) u := by
    filter_upwards [hn] with w hw
    change B u - along E G V g v u ≤ B w - along E G V g v w
    have hi := along_support E P hr G V g v u w h hw
    unfold B
    linarith
  have hb : HasDerivAt B (slopeValue P G V g v u) u := by
    simpa only [mul_one] using (((hasDerivAt_id' u).sub_const u).const_mul
      (slopeValue P G V g v u)).const_add (along E G V g v u)
  have he := hm.hasDerivAt_eq_zero (hb.sub hd.hasDerivAt)
  rw [sub_eq_zero.mp he]
  exact hd.hasDerivAt

lemma slope_bound (E : Economy) (P : PriceSystem E) (hr : E.rho < 1)
    (G V g v d : ℝ) (hd : 0 < d)
    (h : ∀ u ∈ Ioo (-2*d) (2*d), 0 < G+u*g ∧ 0 < V+u*v)
    (u : ℝ) (hu : u ∈ Ioo (-d) d) :
    |slopeValue P G V g v u| ≤ 2 * delivery E G V / d := by
  have ht (w : ℝ) (hw : w ∈ Ioo (-2*d) (2*d)) := h w hw
  have hu' := ht u ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h0 := ht 0 ⟨by linarith,by linarith⟩
  have hs (w : ℝ) (hw : w ∈ Ioo (-2*d) (2*d)) : 0 ≤ along E G V g v w :=
    delivery_nonneg E (ht w hw).1 (ht w hw).2.le
  have hm : -u ∈ Ioo (-2*d) (2*d) := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have ha := (hs _ hm).trans (along_support E P hr G V g v 0 _ h0 (ht _ hm))
  have hb := along_support E P hr G V g v 0 u h0 hu'
  have hc : along E G V g v 0 = delivery E G V := by simp [along]
  have hp : u+d ∈ Ioo (-2*d) (2*d) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hq : u-d ∈ Ioo (-2*d) (2*d) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have he := (hs _ hp).trans (along_support E P hr G V g v u _ hu' (ht _ hp))
  have hf := (hs _ hq).trans (along_support E P hr G V g v u _ hu' (ht _ hq))
  rw [le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩



lemma bounded_window_change (f : ℝ → ℝ) (hm : Measurable f) (hb : ∀ c, |f c| ≤ 1)
    (a b t : ℝ) (hab : a ≤ b) :
    |window f a b t| ≤ b-a ∧
    ∀ x u : ℝ, window (fun c => x + u * f c) a b t = (b-a)*x + u * window f a b t := by
  have hi (x : ℝ) : IntegrableOn (fun _ => x) (Ico (t-b) (t-a)) :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hf : IntegrableOn f (Ico (t-b) (t-a)) := by
    apply (hi 1).mono' hm.aestronglyMeasurable
    filter_upwards with c
    simpa using hb c
  have he (z : ℝ) : (∫ _ in Ico (t-b) (t-a), z) = (b-a)*z := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, show t-a-(t-b)=b-a by ring,
      max_eq_left (sub_nonneg.mpr hab)]
  unfold window
  constructor
  · have h1 := integral_mono hf (hi 1) (fun c => (abs_le.mp (hb c)).2)
    have h2 := integral_mono (hi (-1)) hf (fun c => (abs_le.mp (hb c)).1)
    rw [he,mul_one] at h1
    rw [he,mul_neg_one] at h2
    exact abs_le.mpr ⟨h2,h1⟩
  · intro x u
    rw [integral_add (hi x) (hf.const_mul u), he,integral_const_mul]

theorem paper_output_variation (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (hr : M.rho = E.rho) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ) (hm : Measurable f) (hb : ∀ c, |f c| ≤ 1) (hz : ∀ c < 0, f c = 0) :
    let wg := P.wG (M.Gm x) (M.Vm x)
    let wv := P.wV (M.Gm x) (M.Vm x)
    HasDerivAt (fun u => M.pv E (fun c => x + u * f c))
      (M.nu * (∫ c in Ici (0:ℝ), flow M.r c * f c) * M.bracket wg wv) 0 := by
  intro wg wv
  let g := fun t => -(M.deltaG / M.Tj) * window f 0 M.Tj t
  let v := fun t => M.VL / (M.T-M.Tj) * window f M.Tj M.T t
  let F := fun u t => flow M.r t * along E (M.Gm x) (M.Vm x) (g t) (v t) u
  let D := fun u t => flow M.r t * slopeValue P (M.Gm x) (M.Vm x) (g t) (v t) u
  let d := min x (1-x) / 4
  have hd : 0 < d := div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hdx : 2*d < x := by unfold d; linarith [min_le_left x (1-x),hx.1]
  have hdy : 2*d < 1-x := by unfold d; linarith [min_le_right x (1-x),hx.2]
  have hj := M.Tj_pos
  have hs := sub_pos.mpr M.Tj_lt_T
  have hdg := exposure_deltaG_pos M
  have hvl := exposure_VL_pos M
  have hp := hr ▸ M.rho_lt_one
  have hjw (t : ℝ) := bounded_window_change f hm hb 0 M.Tj t hj.le
  have hsw (t : ℝ) := bounded_window_change f hm hb M.Tj M.T t M.Tj_lt_T.le
  have he (u t : ℝ) : F u t =
      flow M.r t * delivery E (M.drafts (fun c => x + u * f c) t)
        (M.stock (fun c => x + u * f c) t) := by
    have hg : M.drafts (fun c => x + u * f c) t = M.Gm x + u * g t := by
      unfold ExposureModel.drafts ExposureModel.Gm g
      rw [(hjw t).2]
      field_simp
      ring
    have hv : M.stock (fun c => x + u * f c) t = M.Vm x + u * v t := by
      unfold ExposureModel.stock ExposureModel.Vm v
      rw [(hsw t).2]
      field_simp
    rw [hg,hv]
    rfl
  have hpos (t : ℝ) (u : ℝ) (hu : u ∈ Ioo (-2*d) (2*d)) :
      0 < M.Gm x+u*g t ∧ 0 < M.Vm x+u*v t := by
    have hu' : |u| < 2*d := abs_lt.mpr ⟨by linarith [hu.1],hu.2⟩
    have hg : |g t| ≤ M.deltaG := by
      unfold g
      rw [abs_mul, abs_neg, abs_of_pos (div_pos hdg hj)]
      have h := mul_le_mul_of_nonneg_left (hjw t).1 (div_pos hdg hj).le
      rwa [sub_zero,div_mul_cancel₀ _ hj.ne'] at h
    have hv : |v t| ≤ M.VL := by
      unfold v
      rw [abs_mul, abs_of_pos (div_pos hvl hs)]
      have h := mul_le_mul_of_nonneg_left (hsw t).1 (div_pos hvl hs).le
      rwa [div_mul_cancel₀ _ hs.ne'] at h
    have ha : |u * g t| < (1-x)*M.deltaG := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hu'.trans hdy) hdg)
    have hq : |u * v t| < x*M.VL := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hu'.trans hdx) hvl)
    constructor
    · unfold ExposureModel.Gm
      have H := (abs_lt.mp ha).1
      unfold ExposureModel.deltaG at H ⊢
      linarith [exposure_GthetaL_pos M]
    · unfold ExposureModel.Vm
      linarith [(abs_lt.mp hq).1]
  have hN : Ioo (-d) d ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hd) hd
  have hI (u : ℝ) (hu : u ∈ Ioo (-d) d) : Integrable (F u) (volume.restrict (Ici 0)) := by
    have H : ∀ c, x+u*f c ∈ Icc (0:ℝ) 1 := by
      intro c
      have h : |u * f c| < d := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb c)).trans_lt (abs_lt.mpr hu)
      exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    rw [funext (he u)]
    exact (paper_output_bound M E P hr _ (measurable_const.add (measurable_const.mul hm))
      H x ⟨hx.1,hx.2.le⟩ (fun c hc => by simp [hz c hc])).1
  let J := fun t => flow M.r t * window f 0 M.Tj t
  let S := fun t => flow M.r t * window f M.Tj M.T t
  obtain ⟨hiJ,ej⟩ := paper_discounted_window M.r 0 M.Tj M.r_pos le_rfl hj.le f hm hb hz
    M.LamJ (fun c => by simpa [flow] using exposure_junior_discount M c)
  obtain ⟨hiS,es⟩ := paper_discounted_window M.r M.Tj M.T M.r_pos hj.le M.Tj_lt_T.le
    f hm hb hz M.Lam (fun c => exposure_senior_discount M c)
  have hD : D 0 = fun t => J t * (-(wg * (M.deltaG/M.Tj))) +
      S t * (wv * (M.VL / (M.T-M.Tj))) := by
    funext t
    unfold D slopeValue g v wg wv J S
    simp only [zero_mul,add_zero]
    ring
  have hA : Integrable (fun t => J t * (-(wg * (M.deltaG/M.Tj)))) (volume.restrict (Ici 0)) :=
    hiJ.mul_const _
  have hB : Integrable (fun t => S t * (wv * (M.VL / (M.T-M.Tj)))) (volume.restrict (Ici 0)) :=
    hiS.mul_const _
  have hdiff : HasDerivAt (fun u => ∫ t in Ici (0:ℝ), F u t)
      (∫ t in Ici (0:ℝ), D 0 t) 0 := by
    let L := 2 * delivery E (M.Gm x) (M.Vm x) / d
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun t => flow M.r t * L)
      (μ := volume.restrict (Ici (0:ℝ))) hN ?_ (hI 0 (mem_of_mem_nhds hN)) ?_ ?_
      ((flow_integrable M.r M.r_pos).mul_const L) ?_).2
    · filter_upwards [hN] with u hu
      exact (hI u hu).aestronglyMeasurable
    · rw [hD]
      exact (hA.add hB).aestronglyMeasurable
    · filter_upwards with t
      intro u hu
      unfold D
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < flow M.r t from Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (slope_bound E P hp _ _ _ _ d hd (hpos t) u hu)
        (Real.exp_pos _).le
    · filter_upwards with t
      intro u hu
      exact (along_deriv E P hp _ _ _ _ u (hpos t u
        ⟨by linarith [hu.1],by linarith [hu.2]⟩)).const_mul (flow M.r t)
  have hfun : (fun u => ∫ t in Ici (0:ℝ), F u t) =
      (fun u => M.pv E (fun c => x + u * f c)) := by
    funext u
    rw [funext (he u)]
    rfl
  rw [hfun,hD,integral_add hA hB,integral_mul_const,integral_mul_const] at hdiff
  unfold J S at hdiff
  rw [ej,es] at hdiff
  convert hdiff using 1
  unfold ExposureModel.bracket ExposureModel.VL
  have hn := M.nu_pos
  field_simp
  ring

end
end VerificationAsymmetry.Revision
#print axioms VerificationAsymmetry.Revision.paper_output_variation
