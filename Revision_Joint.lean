import Revision_Boundaries

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

noncomputable def branchStock (C p theta : ℝ) : ℝ :=
  C * (1 - theta) ^ p

theorem branch_stock_derivative (C p theta : ℝ) (ht : theta < 1) :
    HasDerivAt (branchStock C p) (-C * p * (1 - theta) ^ (p - 1)) theta := by
  have hd := (((hasDerivAt_const theta (1 : ℝ)).sub (hasDerivAt_id theta)).rpow_const
    (p := p) (Or.inl (ne_of_gt (sub_pos.mpr ht)))).const_mul C
  simp only [Pi.sub_apply, id_eq] at hd
  convert hd using 1 <;> ring

theorem branch_log_derivative (E : Economy) (C p theta : ℝ)
    (hC : 0 < C) (ht0 : 0 ≤ theta) (ht1 : theta < 1) :
    HasDerivAt
      (fun t => Real.log (priceRatio E.eta E.rho E.lam (E.G t) (branchStock C p t)))
      ((1 - E.rho) * ((E.KAI - E.LG) / E.G theta + p / (1 - theta))) theta := by
  have hg : HasDerivAt E.G (E.KAI - E.LG) theta := by
    convert (((hasDerivAt_const theta (1 : ℝ)).sub (hasDerivAt_id theta)).mul_const E.LG).add
      ((hasDerivAt_id theta).mul_const E.KAI) using 1 <;> simp [Economy.G] <;> ring
  have hv0 : 0 < branchStock C p theta :=
    mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr ht1) p)
  have hd := price_ratio_log_derivative E.eta E.rho theta 0 (E.KAI - E.LG)
    (-C * p * (1 - theta) ^ (p - 1)) (fun _ => E.lam) E.G (branchStock C p)
    E.eta_pos E.eta_lt_one (hasDerivAt_const theta E.lam) hg
    (branch_stock_derivative C p theta ht1) E.lam_pos (E.G_pos ht0 ht1.le) hv0
  convert hd using 1
  unfold branchStock
  rw [Real.rpow_sub_one (ne_of_gt (sub_pos.mpr ht1)) p]
  field_simp [ne_of_gt hC, ne_of_gt (sub_pos.mpr ht1),
    ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr ht1) p)] <;> ring

theorem branch_log_derivative_pos (E : Economy) (p theta : ℝ)
    (hp : 0 < p) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (hk : E.LG ≤ E.KAI) (hr : E.rho < 1) :
    0 < (1 - E.rho) * ((E.KAI - E.LG) / E.G theta + p / (1 - theta)) := by
  exact mul_pos (sub_pos.mpr hr)
    (add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hk) (E.G_pos ht0 ht1.le).le)
      (div_pos hp (sub_pos.mpr ht1)))

theorem joint_branch_strict (E : Economy) (C p : ℝ)
    (hC : 0 < C) (hp : 0 < p) (hk : E.LG ≤ E.KAI) (hr : E.rho < 1) :
    StrictMonoOn (fun t => priceRatio E.eta E.rho E.lam (E.G t) (branchStock C p t))
      (Ico 0 1) := by
  have hlog : StrictMonoOn
      (fun t => Real.log (priceRatio E.eta E.rho E.lam (E.G t) (branchStock C p t)))
      (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · intro t ht
      exact (branch_log_derivative E C p t hC ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht
      have hm : t ∈ Ico (0 : ℝ) 1 := interior_subset ht
      rw [(branch_log_derivative E C p t hC hm.1 hm.2).deriv]
      exact branch_log_derivative_pos E p t hp hm.1 hm.2 hk hr
  intro x hx y hy hxy
  have hpy := price_ratio_pos E.eta E.rho E.lam (E.G y) (branchStock C p y)
    E.eta_pos E.eta_lt_one E.lam_pos (E.G_pos hy.1 hy.2.le)
    (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) p))
  exact (Real.log_lt_log_iff
    (price_ratio_pos E.eta E.rho E.lam (E.G x) (branchStock C p x)
      E.eta_pos E.eta_lt_one E.lam_pos (E.G_pos hx.1 hx.2.le)
      (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) p))) hpy).mp (hlog hx hy hxy)

theorem positive_stock_price_limit {α : Type*} (l : Filter α)
    (eta rho lam G : ℝ) (V : α → ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam) (hG : 0 < G)
    (hr : rho < 1) (hv : Tendsto V l (𝓝[>] 0)) :
    Tendsto (fun t => priceRatio eta rho lam G (V t)) l atTop := by
  have hi := tendsto_inv_nhdsGT_zero.comp hv
  have hg : Tendsto (fun t => G / V t) l atTop := by
    simpa only [div_eq_mul_inv] using hi.const_mul_atTop hG
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp hg
  exact hp.const_mul_atTop
    (mul_pos (div_pos (sub_pos.mpr heta1) heta) (Real.rpow_pos_of_pos hl rho))

theorem heterogeneous_stock_continuous (E : Economy) (a : ℝ)
    (experience H : ℝ → ℝ) (ha : 0 < a)
    (he : Continuous experience) (hH : Continuous H) :
    Continuous (fun t => E.nu * E.Ts * (experience t) ^ a * H (experience t)) :=
  (continuous_const.mul (he.rpow_const (fun _ => Or.inr ha.le))).mul (hH.comp he)

theorem heterogeneous_stock_positive (E : Economy) (a e : ℝ) (H : ℝ → ℝ)
    (he : 0 < e) (hH : ∀ x > 0, 0 < H x) :
    0 < E.nu * E.Ts * e ^ a * H e :=
  mul_pos (mul_pos (mul_pos E.nu_pos E.Ts_pos) (Real.rpow_pos_of_pos he a)) (hH e he)

theorem heterogeneous_stock_below_support (E : Economy) (a e minimum : ℝ)
    (H : ℝ → ℝ) (he : e < minimum) (hH : ∀ x < minimum, H x = 0) :
    E.nu * E.Ts * e ^ a * H e = 0 := by
  rw [hH e he, mul_zero]

theorem heterogeneous_extinction_before_full (E : Economy) (minimum : ℝ)
    (hm : 0 < minimum) (hmj : minimum < E.Tj) :
    1 - minimum / E.Tj ∈ Ioo (0 : ℝ) 1 ∧
      ∀ theta, 1 - minimum / E.Tj < theta →
        (1 - theta) * E.Tj < minimum := by
  constructor
  · constructor
    · have := (div_lt_one E.Tj_pos).mpr hmj
      linarith
    · have := div_pos hm E.Tj_pos
      linarith
  · intro theta ht
    have h := (lt_div_iff₀ E.Tj_pos).mp (show 1 - theta < minimum / E.Tj by linarith)
    exact h

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.branch_log_derivative
#print axioms VerificationAsymmetry.Revision.joint_branch_strict
#print axioms VerificationAsymmetry.Revision.positive_stock_price_limit
#print axioms VerificationAsymmetry.Revision.heterogeneous_stock_continuous
#print axioms VerificationAsymmetry.Revision.heterogeneous_extinction_before_full
