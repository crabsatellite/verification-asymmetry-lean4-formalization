import Revision_Tangent
import Revision_Discount

namespace VerificationAsymmetry.Revision
open MeasureTheory Set Filter
noncomputable section
namespace ExposureModel
variable (M : ExposureModel)
def flexShare : ℝ := if M.Rhat ≤ M.R 1 then 1 else M.mZeta 1
def drafts (m : ℝ → ℝ) (t : ℝ) :=
  M.Gtheta M.thetaBar - M.deltaG / M.Tj * window m 0 M.Tj t
def stock (m : ℝ → ℝ) (t : ℝ) :=
  M.VL / (M.T-M.Tj) * window m M.Tj M.T t
def pv (E : Economy) (m : ℝ → ℝ) : ℝ :=
  ∫ t in Ici (0:ℝ), flow M.r t * delivery E (M.drafts m t) (M.stock m t)
def bracket (wg wv : ℝ) := wv * M.eL ^ M.a * M.Lam - wg * (M.deltaG/(M.nu*M.Tj)) * M.LamJ
end ExposureModel

theorem flex_conditions (M : ExposureModel) :
    M.flexShare ∈ Ioc (0:ℝ) 1 ∧
    ((M.flexShare = 1 ∧ M.Rhat ≤ M.R M.flexShare) ∨ M.R M.flexShare = M.Rhat) := by
  unfold ExposureModel.flexShare
  split_ifs with h
  · exact ⟨⟨one_pos,le_rfl⟩, Or.inl ⟨rfl,h⟩⟩
  · obtain ⟨⟨h0,h1⟩,he,_⟩ := (paper_r4_interior M 1).2 one_pos
      (by simpa using lt_of_not_ge h)
    exact ⟨⟨h0,h1.le⟩, Or.inr (by simpa using he)⟩

theorem bracket_eq (M : ExposureModel) (wg wv : ℝ) (hg : 0 < wg) :
    M.bracket wg wv = wg * M.eL ^ M.a * M.Lam * (wv / wg - M.Rhat) := by
  simpa [ExposureModel.bracket] using (paper_r4_payoff_gap M 0 wg wv hg).2

theorem paper_output_bound (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (hrho : M.rho = E.rho) (m : ℝ → ℝ) (hm : Measurable m)
    (hb : ∀ c, m c ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1)
    (hprev : ∀ c < 0, m c = x) :
    let wg := P.wG (M.Gm x) (M.Vm x)
    let wv := P.wV (M.Gm x) (M.Vm x)
    Integrable (fun t => flow M.r t * delivery E (M.drafts m t) (M.stock m t))
      (volume.restrict (Ici 0)) ∧
    M.pv E m - M.pv E (fun _ => x) ≤
      M.nu * (∫ c in Ici (0:ℝ), flow M.r c * (m c - x)) * M.bracket wg wv := by
  let wg := P.wG (M.Gm x) (M.Vm x)
  let wv := P.wV (M.Gm x) (M.Vm x)
  let f := fun c => m c - x
  let out := fun t => flow M.r t * delivery E (M.drafts m t) (M.stock m t)
  let base := fun t => flow M.r t * P.F (M.Gm x) (M.Vm x)
  let J := fun t => flow M.r t * window f 0 M.Tj t
  let S := fun t => flow M.r t * window f M.Tj M.T t
  let B := fun t => base t + J t * (-(wg * (M.deltaG / M.Tj))) +
    S t * (wv * (M.VL / (M.T-M.Tj)))
  have hJ := M.Tj_pos
  have hS := sub_pos.mpr M.Tj_lt_T
  have hD := exposure_deltaG_pos M
  have hV := exposure_VL_pos M
  have hg := exposure_Gm_pos M x ⟨hx.1.le,hx.2⟩
  have hv := exposure_Vm_pos M x hx.1
  have hfb (c) : |f c| ≤ 1 := by
    have q := hb c
    unfold f
    exact abs_le.mpr ⟨by linarith [q.1,hx.2],by linarith [q.2,hx.1]⟩
  have hf : Measurable f := hm.sub_const x
  have hf0 : ∀ c < 0, f c = 0 := fun c hc => sub_eq_zero.mpr (hprev c hc)
  obtain ⟨hj,ej⟩ := paper_discounted_window M.r 0 M.Tj M.r_pos le_rfl hJ.le f hf hfb hf0
    M.LamJ (fun c => by simpa [flow] using exposure_junior_discount M c)
  obtain ⟨hs,es⟩ := paper_discounted_window M.r M.Tj M.T M.r_pos hJ.le M.Tj_lt_T.le
    f hf hfb hf0 M.Lam (fun c => exposure_senior_discount M c)
  have hi : Integrable base (volume.restrict (Ici 0)) :=
    (flow_integrable M.r M.r_pos).mul_const _
  have hiB : Integrable B (volume.restrict (Ici 0)) :=
    (hi.add (hj.mul_const _)).add (hs.mul_const _)
  have heq (a b t : ℝ) (hab : a ≤ b) :
      window (fun _ => x) a b t = (b-a)*x := by
    unfold window
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, show t-a-(t-b)=b-a by ring,
      max_eq_left (sub_nonneg.mpr hab)]
  have hbase (t) : flow M.r t * delivery E (M.drafts (fun _ => x) t)
      (M.stock (fun _ => x) t) = base t := by
    have ge : M.drafts (fun _ => x) t = M.Gm x := by
      unfold ExposureModel.drafts ExposureModel.Gm
      rw [heq _ _ _ hJ.le]
      field_simp
      ring
    have ve : M.stock (fun _ => x) t = M.Vm x := by
      unfold ExposureModel.stock ExposureModel.Vm
      rw [heq _ _ _ M.Tj_lt_T.le]
      field_simp
    rw [ge,ve,delivery_eq E P hg hv]
  have gpos (t) : 0 < M.drafts m t := by
    have hw := (window_sub_const m hm hb x 0 M.Tj t hJ.le).2.2
    have hh := mul_le_mul_of_nonneg_left hw (div_pos hD hJ).le
    rw [sub_zero,div_mul_cancel₀ _ hJ.ne'] at hh
    unfold ExposureModel.drafts
    unfold ExposureModel.deltaG at *
    linarith [exposure_GthetaL_pos M]
  have vpos (t) : 0 ≤ M.stock m t := mul_nonneg (div_pos hV hS).le
    (window_sub_const m hm hb x M.Tj M.T t M.Tj_lt_T.le).2.1
  have hupper (t) : out t ≤ B t := by
    have hg' : M.drafts m t - M.Gm x = -(M.deltaG / M.Tj) * window f 0 M.Tj t := by
      unfold ExposureModel.drafts ExposureModel.Gm f
      rw [(window_sub_const m hm hb x 0 M.Tj t hJ.le).1]
      field_simp
      ring
    have hv' : M.stock m t - M.Vm x = M.VL / (M.T - M.Tj) * window f M.Tj M.T t := by
      unfold ExposureModel.stock ExposureModel.Vm f
      rw [(window_sub_const m hm hb x M.Tj M.T t M.Tj_lt_T.le).1]
      field_simp

    have hp := paper_ces_support E P _ _ _ _ hg hv (gpos t) (vpos t)
      (hrho ▸ M.rho_lt_one)
    rw [hg',hv'] at hp
    apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ flow M.r t from (Real.exp_pos _).le)).trans_eq
    unfold B base J S wg wv
    ring
  have hout : Integrable out (volume.restrict (Ici 0)) := by
    apply hiB.mono'
    · have gmeas : Measurable (M.drafts m) := by
        unfold ExposureModel.drafts
        exact measurable_const.sub (measurable_const.mul (window_measurable m hm _ _))
      have vmeas : Measurable (M.stock m) :=
        measurable_const.mul (window_measurable m hm _ _)
      refine Measurable.aestronglyMeasurable ?_
      apply Measurable.mul (by unfold flow; fun_prop)
      by_cases e0 : E.rho = 0
      · simp only [delivery, e0, ↓reduceIte]
        fun_prop
      · simp only [delivery, e0, ↓reduceIte]
        have hset : MeasurableSet {t | E.rho < 0 ∧ M.stock m t = 0} := by
          by_cases hneg : E.rho < 0
          · simp only [hneg, true_and]
            exact measurableSet_eq_fun vmeas measurable_const
          · simp [hneg]
        apply Measurable.ite hset
        · exact measurable_const
        · unfold cesExpression
          fun_prop
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ out t from
        mul_nonneg (Real.exp_pos _).le (delivery_nonneg E (gpos t) (vpos t)))]
      exact hupper t
  refine ⟨hout, ?_⟩
  have hcomp := integral_mono hout hiB hupper
  have hcalc : (∫ t in Ici (0:ℝ), B t) = M.pv E (fun _ => x) +
      M.nu * (∫ c in Ici (0:ℝ), flow M.r c * f c) * M.bracket wg wv := by
    unfold B ExposureModel.pv
    simp_rw [hbase]
    have h1 : Integrable (fun t => J t * (-(wg * (M.deltaG / M.Tj)))) (volume.restrict (Ici 0)) := hj.mul_const _
    have h2 : Integrable (fun t => S t * (wv * (M.VL / (M.T-M.Tj)))) (volume.restrict (Ici 0)) := hs.mul_const _
    have h3 : Integrable (fun t => base t + J t * (-(wg * (M.deltaG / M.Tj)))) (volume.restrict (Ici 0)) := hi.add h1
    rw [integral_add h3 h2, integral_add hi h1, integral_mul_const, integral_mul_const, integral_mul_const]
    change (∫ t in Ici (0:ℝ), J t) = _ at ej
    change (∫ t in Ici (0:ℝ), S t) = _ at es
    rw [ej, es]
    have hn := M.nu_pos
    unfold ExposureModel.bracket ExposureModel.VL
    field_simp
    ring
  rw [hcalc] at hcomp
  exact (sub_le_iff_le_add'.mpr hcomp)

theorem paper_output_benchmark (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (heta : M.eta = E.eta) (hrho : M.rho = E.rho) (hlam : M.lam = E.lam)
    (m : ℝ → ℝ) (hm : Measurable m) (hb : ∀ c, m c ∈ Icc (0:ℝ) 1)
    (hprev : ∀ c < 0, m c = M.flexShare) :
    M.pv E m ≤ M.pv E (fun _ => M.flexShare) := by
  obtain ⟨hx, hchoice⟩ := flex_conditions M
  have h := (paper_output_bound M E P hrho m hm hb M.flexShare hx hprev).2
  have hG := exposure_Gm_pos M M.flexShare ⟨hx.1.le,hx.2⟩
  have hV := exposure_Vm_pos M M.flexShare hx.1
  have hw := generation_price_positive E P _ _ hG hV
  have hd := exposure_R_actual_ratio M E P heta hrho hlam M.flexShare hx.1 hx.2
  unfold actualRatio at hd
  rw [bracket_eq _ _ _ hw,hd] at h
  apply sub_nonpos.mp
  apply h.trans
  rcases hchoice with ⟨he,hle⟩ | he
  · apply mul_nonpos_of_nonpos_of_nonneg
    · apply mul_nonpos_of_nonneg_of_nonpos M.nu_pos.le
      apply integral_nonpos
      intro c
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (he.symm ▸ (hb c).2))
    · exact mul_nonneg (mul_pos (mul_pos hw (Real.rpow_pos_of_pos (exposure_eL_pos M) _))
        (exposure_Lam_pos M)).le (sub_nonneg.mpr hle)
  · rw [he,sub_self,mul_zero,mul_zero]
theorem paper_interior_value (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (heta : M.eta = E.eta) (hrho : M.rho = E.rho) (hlam : M.lam = E.lam)
    (m ζ : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) (he : ζ * M.R m = M.Rhat) :
    let wg := P.wG (M.Gm m) (M.Vm m)
    let wv := P.wV (M.Gm m) (M.Vm m)
    M.bracket wg wv = (1 - ζ) * (wv * M.eL ^ M.a * M.Lam) := by
  have hw := generation_price_positive E P _ _
    (exposure_Gm_pos M m ⟨hm.1.le,hm.2.le⟩) (exposure_Vm_pos M m hm.1)
  have hd := exposure_R_actual_ratio M E P heta hrho hlam m hm.1 hm.2.le
  unfold actualRatio at hd
  dsimp only
  rw [bracket_eq _ _ _ hw, ← he, ← hd]
  field_simp

theorem paper_payment_support (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (heta : M.eta = E.eta) (hrho : M.rho = E.rho) (hlam : M.lam = E.lam) (ζ : ℝ) :
    let wg := P.wG (M.Gm M.flexShare) (M.Vm M.flexShare)
    let wv := P.wV (M.Gm M.flexShare) (M.Vm M.flexShare)
    let v := wv * M.eL ^ M.a * M.Lam
    let net := ζ * v + (1 - ζ) * v - wg * (M.deltaG/(M.nu*M.Tj)) * M.LamJ
    net = M.bracket wg wv ∧ 0 ≤ net ∧ (M.flexShare < 1 → net = 0) := by
  obtain ⟨hx, hchoice⟩ := flex_conditions M
  have hw := generation_price_positive E P _ _
    (exposure_Gm_pos M M.flexShare ⟨hx.1.le,hx.2⟩) (exposure_Vm_pos M M.flexShare hx.1)
  have hd := exposure_R_actual_ratio M E P heta hrho hlam M.flexShare hx.1 hx.2
  unfold actualRatio at hd
  intro wg wv v net
  have hn : net = M.bracket wg wv := by unfold net v ExposureModel.bracket; ring
  refine ⟨hn, ?_⟩
  rw [hn, bracket_eq _ _ _ hw, hd]
  rcases hchoice with ⟨he,hle⟩ | he
  · exact ⟨mul_nonneg (mul_pos (mul_pos hw (Real.rpow_pos_of_pos (exposure_eL_pos M) _))
      (exposure_Lam_pos M)).le (sub_nonneg.mpr hle), fun h => ((ne_of_lt h) he).elim⟩
  · simp [he]
end
end VerificationAsymmetry.Revision
#print axioms VerificationAsymmetry.Revision.paper_output_bound
#print axioms VerificationAsymmetry.Revision.paper_output_benchmark
#print axioms VerificationAsymmetry.Revision.paper_interior_value
#print axioms VerificationAsymmetry.Revision.paper_payment_support
