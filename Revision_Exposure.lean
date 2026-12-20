import Revision_Paper

/- Revision addition: the algebraic core of the exposure-choice
   equilibrium. The structure fields are the paper's parameters and carry
   exactly the standing parameter restrictions; the capture share `ζ` is an
   explicit argument with its guards stated per theorem. -/
namespace VerificationAsymmetry.Revision

open Filter Set MeasureTheory
open scoped Topology

structure ExposureModel where
  rho : ℝ
  eta : ℝ
  lam : ℝ
  nu : ℝ
  T : ℝ
  Tj : ℝ
  a : ℝ
  LG : ℝ
  K : ℝ
  thetaL : ℝ
  thetaBar : ℝ
  r : ℝ
  rho_lt_one : rho < 1
  eta_pos : 0 < eta
  eta_lt_one : eta < 1
  lam_pos : 0 < lam
  nu_pos : 0 < nu
  Tj_pos : 0 < Tj
  Tj_lt_T : Tj < T
  a_pos : 0 < a
  LG_pos : 0 < LG
  LG_lt_K : LG < K
  thetaL_nonneg : 0 ≤ thetaL
  thetaL_lt_thetaBar : thetaL < thetaBar
  thetaBar_le_one : thetaBar ≤ 1
  r_pos : 0 < r

namespace ExposureModel

variable (M : ExposureModel)

/-- `G(θ) = (1 - θ) L_G + θ K`. -/
noncomputable def Gtheta (θ : ℝ) : ℝ := (1 - θ) * M.LG + θ * M.K

/-- `ΔG = G(θ̄) - G(θ_L)`. -/
noncomputable def deltaG : ℝ := M.Gtheta M.thetaBar - M.Gtheta M.thetaL

/-- `e_L = (1 - θ_L) T_j`. -/
noncomputable def eL : ℝ := (1 - M.thetaL) * M.Tj

/-- `V_L = ν (T - T_j) e_L ^ a`. -/
noncomputable def VL : ℝ := M.nu * (M.T - M.Tj) * M.eL ^ M.a

/-- `G(m) = G(θ̄) - m ΔG`. -/
noncomputable def Gm (m : ℝ) : ℝ := M.Gtheta M.thetaBar - m * M.deltaG

/-- `V(m) = m V_L`. -/
noncomputable def Vm (m : ℝ) : ℝ := m * M.VL

/-- `A = (1 - η) / η · λ ^ ρ`. -/
noncomputable def A : ℝ := (1 - M.eta) / M.eta * M.lam ^ M.rho

/-- `R(m) = A (G(m) / V(m)) ^ (1 - ρ)`. -/
noncomputable def R (m : ℝ) : ℝ := M.A * (M.Gm m / M.Vm m) ^ (1 - M.rho)

/-- `Λ_J = (1 - e^{-r T_j}) / r`. -/
noncomputable def LamJ : ℝ := (1 - Real.exp (-M.r * M.Tj)) / M.r

/-- `Λ = (e^{-r T_j} - e^{-r T}) / r`. -/
noncomputable def Lam : ℝ := (Real.exp (-M.r * M.Tj) - Real.exp (-M.r * M.T)) / M.r

/-- `R̂ = ΔG Λ_J / (ν T_j e_L ^ a Λ)`. -/
noncomputable def Rhat : ℝ := M.deltaG * M.LamJ / (M.nu * M.Tj * M.eL ^ M.a * M.Lam)

/-- `σ = 1 / (1 - ρ)`. -/
noncomputable def sigma : ℝ := 1 / (1 - M.rho)

/-- `m_ζ = G(θ̄) / (ΔG + V_L (R̂ / (ζ A)) ^ σ)`. -/
noncomputable def mZeta (ζ : ℝ) : ℝ :=
  M.Gtheta M.thetaBar / (M.deltaG + M.VL * (M.Rhat / (ζ * M.A)) ^ M.sigma)

end ExposureModel

/-! ### Item 1: positivity and the two identities. -/

theorem exposure_Gtheta_pos (M : ExposureModel) (θ : ℝ) (h0 : 0 ≤ θ) :
    0 < M.Gtheta θ := by
  have hk : 0 ≤ θ * (M.K - M.LG) := mul_nonneg h0 (sub_nonneg.mpr M.LG_lt_K.le)
  unfold ExposureModel.Gtheta
  nlinarith [M.LG_pos]

theorem exposure_GthetaL_pos (M : ExposureModel) : 0 < M.Gtheta M.thetaL :=
  exposure_Gtheta_pos M _ M.thetaL_nonneg

theorem exposure_GthetaBar_pos (M : ExposureModel) : 0 < M.Gtheta M.thetaBar :=
  exposure_Gtheta_pos M _ (M.thetaL_nonneg.trans M.thetaL_lt_thetaBar.le)

theorem exposure_deltaG_eq (M : ExposureModel) :
    M.deltaG = (M.thetaBar - M.thetaL) * (M.K - M.LG) := by
  unfold ExposureModel.deltaG ExposureModel.Gtheta
  ring

theorem exposure_deltaG_pos (M : ExposureModel) : 0 < M.deltaG := by
  rw [exposure_deltaG_eq]
  exact mul_pos (sub_pos.mpr M.thetaL_lt_thetaBar) (sub_pos.mpr M.LG_lt_K)

theorem exposure_eL_pos (M : ExposureModel) : 0 < M.eL :=
  mul_pos (sub_pos.mpr (M.thetaL_lt_thetaBar.trans_le M.thetaBar_le_one)) M.Tj_pos

theorem exposure_VL_pos (M : ExposureModel) : 0 < M.VL :=
  mul_pos (mul_pos M.nu_pos (sub_pos.mpr M.Tj_lt_T)) (Real.rpow_pos_of_pos (exposure_eL_pos M) _)

theorem exposure_LamJ_pos (M : ExposureModel) : 0 < M.LamJ := by
  have he : Real.exp (-M.r * M.Tj) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [M.r_pos, M.Tj_pos])
  exact div_pos (sub_pos.mpr he) M.r_pos

theorem exposure_Lam_pos (M : ExposureModel) : 0 < M.Lam := by
  have he : Real.exp (-M.r * M.T) < Real.exp (-M.r * M.Tj) :=
    Real.exp_lt_exp.mpr (by nlinarith [M.r_pos, M.Tj_lt_T])
  exact div_pos (sub_pos.mpr he) M.r_pos

theorem exposure_Rhat_pos (M : ExposureModel) : 0 < M.Rhat :=
  div_pos (mul_pos (exposure_deltaG_pos M) (exposure_LamJ_pos M))
    (mul_pos (mul_pos (mul_pos M.nu_pos M.Tj_pos)
      (Real.rpow_pos_of_pos (exposure_eL_pos M) _)) (exposure_Lam_pos M))

theorem exposure_A_pos (M : ExposureModel) : 0 < M.A :=
  mul_pos (div_pos (sub_pos.mpr M.eta_lt_one) M.eta_pos) (Real.rpow_pos_of_pos M.lam_pos _)

theorem exposure_Gm_eq (M : ExposureModel) (m : ℝ) :
    M.Gm m = M.Gtheta M.thetaL + (1 - m) * M.deltaG := by
  unfold ExposureModel.Gm ExposureModel.deltaG
  ring

theorem exposure_Gm_ge (M : ExposureModel) (m : ℝ) (hm : m ≤ 1) :
    M.Gtheta M.thetaL ≤ M.Gm m := by
  rw [exposure_Gm_eq]
  have := mul_nonneg (sub_nonneg.mpr hm) (exposure_deltaG_pos M).le
  linarith

theorem exposure_Gm_pos (M : ExposureModel) (m : ℝ) (hm : m ∈ Icc (0 : ℝ) 1) :
    0 < M.Gm m :=
  lt_of_lt_of_le (exposure_GthetaL_pos M) (exposure_Gm_ge M m hm.2)

theorem exposure_Gm_one (M : ExposureModel) : M.Gm 1 = M.Gtheta M.thetaL := by
  rw [exposure_Gm_eq]
  ring

theorem exposure_Vm_pos (M : ExposureModel) (m : ℝ) (hm : 0 < m) : 0 < M.Vm m :=
  mul_pos hm (exposure_VL_pos M)

theorem exposure_R_pos (M : ExposureModel) (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    0 < M.R m :=
  mul_pos (exposure_A_pos M) (Real.rpow_pos_of_pos
    (div_pos (exposure_Gm_pos M m ⟨hm0.le, hm1⟩) (exposure_Vm_pos M m hm0)) _)

/-! ### Item 2: monotonicity of `R` and its value at full exposure. -/

theorem exposure_input_ratio_strict (M : ExposureModel) (m₁ m₂ : ℝ)
    (h1 : 0 < m₁) (h12 : m₁ < m₂) (h2 : m₂ ≤ 1) :
    M.Gm m₂ / M.Vm m₂ < M.Gm m₁ / M.Vm m₁ := by
  have hG2 : 0 < M.Gm m₂ := exposure_Gm_pos M m₂ ⟨(h1.trans h12).le, h2⟩
  have hG : M.Gm m₂ < M.Gm m₁ := by
    rw [exposure_Gm_eq, exposure_Gm_eq]
    nlinarith [exposure_deltaG_pos M]
  have hlt : M.Gm m₂ * m₁ < M.Gm m₁ * m₂ := mul_lt_mul'' hG h12 hG2.le h1.le
  have hV := mul_lt_mul_of_pos_right hlt (exposure_VL_pos M)
  rw [div_lt_div_iff₀ (exposure_Vm_pos M m₂ (h1.trans h12)) (exposure_Vm_pos M m₁ h1)]
  unfold ExposureModel.Vm
  linarith

theorem exposure_R_strict_anti (M : ExposureModel) (m₁ m₂ : ℝ)
    (h1 : 0 < m₁) (h12 : m₁ < m₂) (h2 : m₂ ≤ 1) :
    M.R m₂ < M.R m₁ := by
  have hx : 0 < M.Gm m₂ / M.Vm m₂ :=
    div_pos (exposure_Gm_pos M m₂ ⟨(h1.trans h12).le, h2⟩) (exposure_Vm_pos M m₂ (h1.trans h12))
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le (exposure_input_ratio_strict M m₁ m₂ h1 h12 h2)
      (sub_pos.mpr M.rho_lt_one)) (exposure_A_pos M)

theorem exposure_R_one (M : ExposureModel) :
    M.R 1 = M.A * (M.Gtheta M.thetaL / M.VL) ^ (1 - M.rho) := by
  unfold ExposureModel.R ExposureModel.Vm
  rw [exposure_Gm_one, one_mul]

/-! ### Item 3: divergence of `R` as exposure vanishes. -/

theorem exposure_R_tendsto_atTop (M : ExposureModel) :
    Tendsto M.R (𝓝[>] 0) atTop := by
  have hc : 0 < M.Gtheta M.thetaL / M.VL := div_pos (exposure_GthetaL_pos M) (exposure_VL_pos M)
  have hlow : Tendsto (fun m : ℝ => M.Gtheta M.thetaL / M.VL * m⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have hratio : Tendsto (fun m : ℝ => M.Gm m / M.Vm m) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with m hm
    have hV : 0 < M.Vm m := exposure_Vm_pos M m hm.1
    have heq : M.Gtheta M.thetaL / M.VL * m⁻¹ = M.Gtheta M.thetaL / M.Vm m := by
      unfold ExposureModel.Vm
      field_simp [ne_of_gt hm.1, ne_of_gt (exposure_VL_pos M)]
    rw [heq]
    exact (div_le_div_iff_of_pos_right hV).mpr (exposure_Gm_ge M m hm.2.le)
  show Tendsto (fun m => M.A * (M.Gm m / M.Vm m) ^ (1 - M.rho)) (𝓝[>] 0) atTop
  exact ((tendsto_rpow_atTop (sub_pos.mpr M.rho_lt_one)).comp hratio).const_mul_atTop
    (exposure_A_pos M)

/-! ### Item 4: the employer's choice in price terms. -/

theorem exposure_employer_choice_iff (M : ExposureModel) (ζ wG wV : ℝ) (hwG : 0 < wG) :
    ζ * (wV * M.eL ^ M.a * M.Lam) ≥ wG * (M.deltaG / (M.nu * M.Tj)) * M.LamJ ↔
      ζ * (wV / wG) ≥ M.Rhat := by
  have he : 0 < M.eL ^ M.a := Real.rpow_pos_of_pos (exposure_eL_pos M) _
  have hc : 0 < wG * (M.eL ^ M.a * M.Lam) := mul_pos hwG (mul_pos he (exposure_Lam_pos M))
  have h1 : ζ * (wV * M.eL ^ M.a * M.Lam) = wG * (M.eL ^ M.a * M.Lam) * (ζ * (wV / wG)) := by
    field_simp [ne_of_gt hwG]
  have h2 : wG * (M.deltaG / (M.nu * M.Tj)) * M.LamJ =
      wG * (M.eL ^ M.a * M.Lam) * M.Rhat := by
    unfold ExposureModel.Rhat
    field_simp [ne_of_gt M.nu_pos, ne_of_gt M.Tj_pos, ne_of_gt he,
      ne_of_gt (exposure_Lam_pos M)]
  rw [ge_iff_le, ge_iff_le, h1, h2]
  exact mul_le_mul_iff_of_pos_left hc

/-! ### Powers with exponent `σ = 1 / (1 - ρ)`. -/

theorem exposure_rpow_inverse (p y : ℝ) (hp : 0 < p) (hy : 0 < y) :
    (y ^ (1 / p)) ^ p = y := by
  rw [← Real.rpow_mul hy.le, one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]

theorem exposure_rpow_lt_iff (p u y : ℝ) (hp : 0 < p) (hu : 0 ≤ u) (hy : 0 < y) :
    u ^ p < y ↔ u < y ^ (1 / p) := by
  have h := Real.rpow_lt_rpow_iff hu (Real.rpow_nonneg hy.le (1 / p)) hp
  rw [exposure_rpow_inverse p y hp hy] at h
  exact h

theorem exposure_R_one_lt_iff (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    ζ * M.R 1 < M.Rhat ↔
      M.Gtheta M.thetaL / M.VL < (M.Rhat / (ζ * M.A)) ^ M.sigma := by
  have hzA : 0 < ζ * M.A := mul_pos hζ (exposure_A_pos M)
  rw [exposure_R_one, ← mul_assoc, ← lt_div_iff₀' hzA]
  exact exposure_rpow_lt_iff (1 - M.rho) _ _ (sub_pos.mpr M.rho_lt_one)
    (div_pos (exposure_GthetaL_pos M) (exposure_VL_pos M)).le (div_pos (exposure_Rhat_pos M) hzA)

theorem exposure_R_one_ge_iff (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    M.Rhat ≤ ζ * M.R 1 ↔
      (M.Rhat / (ζ * M.A)) ^ M.sigma ≤ M.Gtheta M.thetaL / M.VL := by
  simpa only [not_lt] using (exposure_R_one_lt_iff M ζ hζ).not

theorem exposure_dual_power (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    (ζ * M.A / M.Rhat) ^ M.sigma = ((M.Rhat / (ζ * M.A)) ^ M.sigma)⁻¹ := by
  rw [← Real.inv_rpow (div_pos (exposure_Rhat_pos M) (mul_pos hζ (exposure_A_pos M))).le, inv_div]

/-! ### Item 5: full preservation under high capture. -/

theorem exposure_full_preservation (M : ExposureModel) (ζ : ℝ)
    (h : M.Rhat ≤ ζ * M.R 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    M.Rhat < ζ * M.R m := by
  have hR1 : 0 < M.R 1 := exposure_R_pos M 1 one_pos le_rfl
  have hζ : 0 < ζ := by
    by_contra hz
    have hz' : ζ ≤ 0 := not_lt.mp hz
    nlinarith [exposure_Rhat_pos M]
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_left (exposure_R_strict_anti M m 1 hm0 hm1 le_rfl) hζ)

/-! ### Item 6: the interior equilibrium. -/

theorem exposure_mZeta_ratio (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    M.Gm (M.mZeta ζ) / M.Vm (M.mZeta ζ) = (M.Rhat / (ζ * M.A)) ^ M.sigma := by
  have hx : 0 < (M.Rhat / (ζ * M.A)) ^ M.sigma :=
    Real.rpow_pos_of_pos (div_pos (exposure_Rhat_pos M) (mul_pos hζ (exposure_A_pos M))) _
  have hD : 0 < M.deltaG + M.VL * (M.Rhat / (ζ * M.A)) ^ M.sigma :=
    add_pos (exposure_deltaG_pos M) (mul_pos (exposure_VL_pos M) hx)
  have hGbar := exposure_GthetaBar_pos M
  have hVL := exposure_VL_pos M
  unfold ExposureModel.Gm ExposureModel.Vm ExposureModel.mZeta
  generalize (M.Rhat / (ζ * M.A)) ^ M.sigma = x at hD ⊢
  field_simp [ne_of_gt hD, ne_of_gt hGbar, ne_of_gt hVL]
  ring

theorem exposure_mZeta_bounds (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ)
    (h : ζ * M.R 1 < M.Rhat) :
    0 < M.mZeta ζ ∧ M.mZeta ζ < 1 := by
  have hx : 0 < (M.Rhat / (ζ * M.A)) ^ M.sigma :=
    Real.rpow_pos_of_pos (div_pos (exposure_Rhat_pos M) (mul_pos hζ (exposure_A_pos M))) _
  have hD : 0 < M.deltaG + M.VL * (M.Rhat / (ζ * M.A)) ^ M.sigma :=
    add_pos (exposure_deltaG_pos M) (mul_pos (exposure_VL_pos M) hx)
  refine ⟨div_pos (exposure_GthetaBar_pos M) hD, ?_⟩
  have hl := (exposure_R_one_lt_iff M ζ hζ).mp h
  rw [div_lt_iff₀ (exposure_VL_pos M)] at hl
  have hbar : M.Gtheta M.thetaBar = M.Gtheta M.thetaL + M.deltaG := by
    unfold ExposureModel.deltaG
    ring
  unfold ExposureModel.mZeta
  rw [div_lt_one hD, hbar]
  linarith

theorem exposure_mZeta_solves (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    ζ * M.R (M.mZeta ζ) = M.Rhat := by
  have hzA : 0 < ζ * M.A := mul_pos hζ (exposure_A_pos M)
  have hp : 0 < 1 - M.rho := sub_pos.mpr M.rho_lt_one
  have hk := exposure_rpow_inverse (1 - M.rho) (M.Rhat / (ζ * M.A)) hp
    (div_pos (exposure_Rhat_pos M) hzA)
  unfold ExposureModel.R
  rw [exposure_mZeta_ratio M ζ hζ]
  unfold ExposureModel.sigma
  rw [hk]
  field_simp [ne_of_gt hζ, ne_of_gt (exposure_A_pos M)]

theorem exposure_mZeta_unique (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ)
    (h : ζ * M.R 1 < M.Rhat) (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hm : ζ * M.R m = M.Rhat) :
    m = M.mZeta ζ := by
  obtain ⟨hz0, hz1⟩ := exposure_mZeta_bounds M ζ hζ h
  have hs := exposure_mZeta_solves M ζ hζ
  rcases lt_trichotomy m (M.mZeta ζ) with hlt | heq | hgt
  · have := mul_lt_mul_of_pos_left (exposure_R_strict_anti M m (M.mZeta ζ) hm0 hlt hz1.le) hζ
    linarith
  · exact heq
  · have := mul_lt_mul_of_pos_left (exposure_R_strict_anti M (M.mZeta ζ) m hz0 hgt hm1) hζ
    linarith

theorem exposure_mZeta_exposure_ratio (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    M.Vm (M.mZeta ζ) / M.Gm (M.mZeta ζ) = (ζ * M.A / M.Rhat) ^ M.sigma := by
  rw [exposure_dual_power M ζ hζ, ← exposure_mZeta_ratio M ζ hζ, inv_div]

/-! ### Item 7: zero capture. -/

theorem exposure_zero_capture (M : ExposureModel) (ζ : ℝ) (hζ : ζ = 0) :
    ∀ m ∈ Ioc (0 : ℝ) 1, ζ * M.R m < M.Rhat := by
  intro m _
  rw [hζ, zero_mul]
  exact exposure_Rhat_pos M

/-! ### Item 8: capture scaling. -/

theorem exposure_capture_scaling (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    (ζ * M.A / M.Rhat) ^ M.sigma = ζ ^ M.sigma * (M.A / M.Rhat) ^ M.sigma := by
  rw [mul_div_assoc, Real.mul_rpow hζ.le (div_pos (exposure_A_pos M) (exposure_Rhat_pos M)).le]

/-! ### Item 9: the unified equilibrium exposure ratio. -/

theorem exposure_unified_ratio (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    let mEq := if M.Rhat ≤ ζ * M.R 1 then 1 else M.mZeta ζ
    M.Vm mEq / M.Gm mEq = min (M.VL / M.Gtheta M.thetaL) ((ζ * M.A / M.Rhat) ^ M.sigma) := by
  intro mEq
  have hx : 0 < (M.Rhat / (ζ * M.A)) ^ M.sigma :=
    Real.rpow_pos_of_pos (div_pos (exposure_Rhat_pos M) (mul_pos hζ (exposure_A_pos M))) _
  have hu : 0 < M.Gtheta M.thetaL / M.VL :=
    div_pos (exposure_GthetaL_pos M) (exposure_VL_pos M)
  by_cases h : M.Rhat ≤ ζ * M.R 1
  · have hm : mEq = 1 := if_pos h
    rw [hm]
    unfold ExposureModel.Vm
    rw [exposure_Gm_one, one_mul, min_eq_left]
    rw [exposure_dual_power M ζ hζ, ← inv_div (M.Gtheta M.thetaL) M.VL]
    exact (inv_le_inv₀ hu hx).mpr ((exposure_R_one_ge_iff M ζ hζ).mp h)
  · have hm : mEq = M.mZeta ζ := if_neg h
    have hlt : ζ * M.R 1 < M.Rhat := lt_of_not_ge h
    rw [hm, exposure_mZeta_exposure_ratio M ζ hζ, min_eq_right]
    rw [exposure_dual_power M ζ hζ, ← inv_div (M.Gtheta M.thetaL) M.VL]
    exact ((inv_lt_inv₀ hx hu).mpr ((exposure_R_one_lt_iff M ζ hζ).mp hlt)).le

/-! ### Item 10: discount identities. -/

theorem exposure_exp_integral (r lo hi : ℝ) (hr : r ≠ 0) :
    ∫ t in lo..hi, Real.exp (-r * t) = (Real.exp (-r * lo) - Real.exp (-r * hi)) / r := by
  have hderiv : ∀ x ∈ uIcc lo hi,
      HasDerivAt (fun t => -Real.exp (-r * t) / r) (Real.exp (-r * x)) x := by
    intro x _
    have hd := (((hasDerivAt_id' x).const_mul (-r)).exp.neg).div_const r
    convert hd using 1
    field_simp
  have hint : IntervalIntegrable (fun t => Real.exp (-r * t)) volume lo hi :=
    (by fun_prop : Continuous fun t => Real.exp (-r * t)).intervalIntegrable lo hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem exposure_junior_discount (M : ExposureModel) (c : ℝ) :
    ∫ t in c..c + M.Tj, Real.exp (-M.r * t) = Real.exp (-M.r * c) * M.LamJ := by
  rw [exposure_exp_integral M.r c (c + M.Tj) (ne_of_gt M.r_pos)]
  unfold ExposureModel.LamJ
  rw [show -M.r * (c + M.Tj) = -M.r * c + -M.r * M.Tj by ring, Real.exp_add]
  ring

theorem exposure_senior_discount (M : ExposureModel) (c : ℝ) :
    ∫ t in (c + M.Tj)..(c + M.T), Real.exp (-M.r * t) = Real.exp (-M.r * c) * M.Lam := by
  rw [exposure_exp_integral M.r (c + M.Tj) (c + M.T) (ne_of_gt M.r_pos)]
  unfold ExposureModel.Lam
  rw [show -M.r * (c + M.Tj) = -M.r * c + -M.r * M.Tj by ring,
    show -M.r * (c + M.T) = -M.r * c + -M.r * M.T by ring, Real.exp_add, Real.exp_add]
  ring

/-! ### Item 11: `R(m)` is the actual marginal-product ratio. -/

theorem exposure_R_actual_ratio (M : ExposureModel) (E : Economy) (P : PriceSystem E)
    (heta : M.eta = E.eta) (hrho : M.rho = E.rho) (hlam : M.lam = E.lam)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    actualRatio P (M.Gm m) (M.Vm m) = M.R m := by
  rw [actual_ratio_eq E P _ _ (exposure_Gm_pos M m ⟨hm0.le, hm1⟩) (exposure_Vm_pos M m hm0)]
  unfold priceRatio ExposureModel.R ExposureModel.A
  rw [heta, hrho, hlam]

/-! ### Paper-facing statements: one declaration per manuscript fragment. -/

/-- Fragment `r4-rhat`: the two displayed forms of `R̂`, with `T_s = T - T_j`. -/
theorem paper_r4_rhat (M : ExposureModel) :
    M.Rhat = M.deltaG * M.LamJ / (M.nu * M.Tj * M.eL ^ M.a * M.Lam) ∧
      M.Rhat = M.deltaG / M.VL * ((M.LamJ / M.Tj) / (M.Lam / (M.T - M.Tj))) := by
  have he : 0 < M.eL ^ M.a := Real.rpow_pos_of_pos (exposure_eL_pos M) _
  have hTs : 0 < M.T - M.Tj := sub_pos.mpr M.Tj_lt_T
  refine ⟨rfl, ?_⟩
  unfold ExposureModel.Rhat ExposureModel.VL
  field_simp [ne_of_gt M.nu_pos, ne_of_gt M.Tj_pos, ne_of_gt he,
    ne_of_gt (exposure_Lam_pos M), ne_of_gt hTs]

/-- Fragment `r4-context`: `ΔG`, `V_L` and `R̂` are positive. -/
theorem paper_r4_context (M : ExposureModel) : 0 < M.deltaG ∧ 0 < M.VL ∧ 0 < M.Rhat :=
  ⟨exposure_deltaG_pos M, exposure_VL_pos M, exposure_Rhat_pos M⟩

/-- Fragment `r4-ratio`: `R` is strictly decreasing on `(0, 1]`, diverges as `m ↓ 0`,
and `R(1)` is the full-exposure ratio. -/
theorem paper_r4_ratio (M : ExposureModel) :
    (∀ m₁ m₂ : ℝ, 0 < m₁ → m₁ < m₂ → m₂ ≤ 1 → M.R m₂ < M.R m₁) ∧
      Tendsto M.R (𝓝[>] 0) atTop ∧
      M.R 1 = M.A * (M.Gtheta M.thetaL / M.VL) ^ (1 - M.rho) :=
  ⟨fun m₁ m₂ h1 h12 h2 => exposure_R_strict_anti M m₁ m₂ h1 h12 h2,
    exposure_R_tendsto_atTop M, exposure_R_one M⟩

/-- Fragment `r4-interior`: under rigid pay, full preservation when `R̂ ≤ ζ R(1)`;
otherwise `m_ζ ∈ (0, 1)` is the unique share in `(0, 1]` with `ζ R(m) = R̂`. -/
theorem paper_r4_interior (M : ExposureModel) (ζ : ℝ) :
    (M.Rhat ≤ ζ * M.R 1 → ∀ m, 0 < m → m < 1 → M.Rhat < ζ * M.R m) ∧
      (0 < ζ → ζ * M.R 1 < M.Rhat →
        (0 < M.mZeta ζ ∧ M.mZeta ζ < 1) ∧ ζ * M.R (M.mZeta ζ) = M.Rhat ∧
          ∀ m, 0 < m → m ≤ 1 → ζ * M.R m = M.Rhat → m = M.mZeta ζ) :=
  ⟨fun h m hm0 hm1 => exposure_full_preservation M ζ h m hm0 hm1,
    fun hζ h => ⟨exposure_mZeta_bounds M ζ hζ h, exposure_mZeta_solves M ζ hζ,
      fun m hm0 hm1 hm => exposure_mZeta_unique M ζ hζ h m hm0 hm1 hm⟩⟩

/-- Fragment `r4-unified`: the equilibrium exposure ratio in both cases. -/
theorem paper_r4_unified (M : ExposureModel) (ζ : ℝ) (hζ : 0 < ζ) :
    let mEq := if M.Rhat ≤ ζ * M.R 1 then 1 else M.mZeta ζ
    M.Vm mEq / M.Gm mEq = min (M.VL / M.Gtheta M.thetaL) ((ζ * M.A / M.Rhat) ^ M.sigma) :=
  exposure_unified_ratio M ζ hζ

/-- Fragment `r4-zero-capture`: with zero capture the employer strictly prefers full
deployment at every positive share, in ratio terms and in payoff terms (its captured
gain is zero while the forgone generation has positive value at any `w_G > 0`). -/
theorem paper_r4_zero_capture (M : ExposureModel) (ζ : ℝ) (hζ : ζ = 0) :
    (∀ m ∈ Ioc (0 : ℝ) 1, ζ * M.R m < M.Rhat) ∧
      (∀ wG wV : ℝ, 0 < wG →
        ζ * (wV * M.eL ^ M.a * M.Lam) < wG * (M.deltaG / (M.nu * M.Tj)) * M.LamJ) := by
  refine ⟨exposure_zero_capture M ζ hζ, fun wG wV hwG => ?_⟩
  rw [hζ, zero_mul]
  exact mul_pos (mul_pos hwG (div_pos (exposure_deltaG_pos M) (mul_pos M.nu_pos M.Tj_pos)))
    (exposure_LamJ_pos M)

/-- Fragment `r4-flexible`: the worker's maximal pay concession covers the employer's
required compensation exactly when the price ratio is at least `R̂`. -/
theorem paper_r4_flexible (M : ExposureModel) (ζ wG wV : ℝ) (hwG : 0 < wG) :
    (1 - ζ) * (wV * M.eL ^ M.a * M.Lam) ≥
        wG * (M.deltaG / (M.nu * M.Tj)) * M.LamJ - ζ * (wV * M.eL ^ M.a * M.Lam) ↔
      wV / wG ≥ M.Rhat := by
  have h := exposure_employer_choice_iff M 1 wG wV hwG
  simp only [one_mul] at h
  constructor
  · intro hx
    exact h.mp (by linarith)
  · intro hx
    have hc := h.mpr hx
    linarith

/-- The entrant's maximum payment less the employer's required compensation.
    The positive multiplier makes equality an indifference condition. -/
theorem paper_r4_payoff_gap (M : ExposureModel) (ζ wG wV : ℝ) (hwG : 0 < wG) :
    0 < wG * M.eL ^ M.a * M.Lam ∧
    (1 - ζ) * (wV * M.eL ^ M.a * M.Lam) -
       (wG * (M.deltaG / (M.nu * M.Tj)) * M.LamJ - ζ * (wV * M.eL ^ M.a * M.Lam)) =
       wG * M.eL ^ M.a * M.Lam * (wV / wG - M.Rhat) := by
  have he := Real.rpow_pos_of_pos (exposure_eL_pos M) M.a
  have hl := exposure_Lam_pos M
  refine ⟨mul_pos (mul_pos hwG he) hl, ?_⟩
  have hn := M.nu_pos
  have hj := M.Tj_pos
  unfold ExposureModel.Rhat
  field_simp
  ring

/-- Compare the positive interior rigid-pay solution with the flexible-pay benchmark. -/
theorem paper_r4_undertraining (M : ExposureModel) (ζ m mFlex : ℝ)
    (_hζ : 0 < ζ) (hζ1 : ζ < 1) (hm : 0 < m) (hm1 : m < 1)
    (hR : ζ * M.R m = M.Rhat) (hf : 0 < mFlex)
    (hchoice : mFlex = 1 ∨ (mFlex < 1 ∧ M.R mFlex = M.Rhat)) :
    m < mFlex := by
  rcases hchoice with hone | ⟨_, heq⟩
  · rw [hone]
    exact hm1
  have hlt : M.R mFlex < M.R m := by
    rw [heq, ← hR]
    exact mul_lt_of_lt_one_left (exposure_R_pos M m hm hm1.le) hζ1
  by_contra! hle
  rcases hle.eq_or_lt with he | hlt'
  · exact (ne_of_lt hlt) (congrArg M.R he)
  · exact not_lt_of_ge (exposure_R_strict_anti M mFlex m hf hlt' hm1.le).le hlt

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.exposure_deltaG_pos
#print axioms VerificationAsymmetry.Revision.exposure_eL_pos
#print axioms VerificationAsymmetry.Revision.exposure_VL_pos
#print axioms VerificationAsymmetry.Revision.exposure_LamJ_pos
#print axioms VerificationAsymmetry.Revision.exposure_Lam_pos
#print axioms VerificationAsymmetry.Revision.exposure_Rhat_pos
#print axioms VerificationAsymmetry.Revision.exposure_A_pos
#print axioms VerificationAsymmetry.Revision.exposure_Gm_pos
#print axioms VerificationAsymmetry.Revision.exposure_deltaG_eq
#print axioms VerificationAsymmetry.Revision.exposure_Gm_one
#print axioms VerificationAsymmetry.Revision.exposure_R_strict_anti
#print axioms VerificationAsymmetry.Revision.exposure_R_one
#print axioms VerificationAsymmetry.Revision.exposure_R_tendsto_atTop
#print axioms VerificationAsymmetry.Revision.exposure_employer_choice_iff
#print axioms VerificationAsymmetry.Revision.exposure_full_preservation
#print axioms VerificationAsymmetry.Revision.exposure_mZeta_bounds
#print axioms VerificationAsymmetry.Revision.exposure_mZeta_solves
#print axioms VerificationAsymmetry.Revision.exposure_mZeta_unique
#print axioms VerificationAsymmetry.Revision.exposure_mZeta_exposure_ratio
#print axioms VerificationAsymmetry.Revision.exposure_zero_capture
#print axioms VerificationAsymmetry.Revision.exposure_capture_scaling
#print axioms VerificationAsymmetry.Revision.exposure_unified_ratio
#print axioms VerificationAsymmetry.Revision.exposure_junior_discount
#print axioms VerificationAsymmetry.Revision.exposure_senior_discount
#print axioms VerificationAsymmetry.Revision.exposure_R_actual_ratio
#print axioms VerificationAsymmetry.Revision.paper_r4_rhat
#print axioms VerificationAsymmetry.Revision.paper_r4_context
#print axioms VerificationAsymmetry.Revision.paper_r4_ratio
#print axioms VerificationAsymmetry.Revision.paper_r4_interior
#print axioms VerificationAsymmetry.Revision.paper_r4_unified
#print axioms VerificationAsymmetry.Revision.paper_r4_zero_capture
#print axioms VerificationAsymmetry.Revision.paper_r4_flexible
#print axioms VerificationAsymmetry.Revision.paper_r4_payoff_gap
#print axioms VerificationAsymmetry.Revision.paper_r4_undertraining
