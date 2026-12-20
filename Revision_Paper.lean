import Revision_Endpoints
import Revision_Marginals
import Revision_ClosedForm

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

structure PriceSystem (E : Economy) where
  F : ℝ → ℝ → ℝ
  wG : ℝ → ℝ → ℝ
  wV : ℝ → ℝ → ℝ
  ces : E.rho ≠ 0 → Economy.IsCES F E.eta E.rho E.lam
  cobb : E.rho = 0 → Economy.IsCobbDouglas F E.eta E.lam
  generation : ∀ G V, 0 < G → 0 < V → HasDerivAt (fun x => F x V) (wG G V) G
  verification : ∀ G V, 0 < G → 0 < V → HasDerivAt (fun x => F G x) (wV G V) V

noncomputable def actualRatio {E : Economy} (P : PriceSystem E) (G V : ℝ) :=
  P.wV G V / P.wG G V

theorem actual_ratio_eq (E : Economy) (P : PriceSystem E) (G V : ℝ)
    (hG : 0 < G) (hV : 0 < V) :
    actualRatio P G V = priceRatio E.eta E.rho E.lam G V := by
  unfold actualRatio
  by_cases hr : E.rho = 0
  · rw [hr]
    exact cobb_price_ratio_derived P.F E.eta E.lam G V (P.wG G V) (P.wV G V)
      (P.cobb hr) (P.generation G V hG hV) (P.verification G V hG hV)
      E.eta_pos E.lam_pos hG hV
  · exact ces_price_ratio_derived P.F E.eta E.rho E.lam G V (P.wG G V) (P.wV G V)
      (P.ces hr) (P.generation G V hG hV) (P.verification G V hG hV)
      E.eta_pos E.eta_lt_one E.lam_pos hG hV hr

theorem paper_branch_ratio_strict (E : Economy) (P : PriceSystem E) (C p : ℝ)
    (hC : 0 < C) (hp : 0 < p) (hk : E.LG ≤ E.KAI) (hr : E.rho < 1) :
    StrictMonoOn (fun theta => actualRatio P (E.G theta) (branchStock C p theta)) (Ico 0 1) := by
  intro x hx y hy hxy
  change actualRatio P (E.G x) (C * (1 - x) ^ p) <
    actualRatio P (E.G y) (C * (1 - y) ^ p)
  rw [actual_ratio_eq E P (E.G x) _ (E.G_pos hx.1 hx.2.le)
      (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) p)),
    actual_ratio_eq E P (E.G y) _ (E.G_pos hy.1 hy.2.le)
      (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) p))]
  exact joint_branch_strict E C p hC hp hk hr hx hy hxy

theorem paper_step_price_limit (E : Economy) (P : PriceSystem E) (theta0 theta1 a : ℝ)
    (h0 : theta0 < E.thetaStar) (h1 : E.thetaStar < theta1)
    (h10 : 0 ≤ theta1) (h11 : theta1 ≤ 1) (ha : 0 < a) (hr : E.rho < 1) :
    Tendsto (fun t => actualRatio P (E.G theta1)
      (E.exactStepStock theta0 theta1 (fun e => e ^ a) t))
      (𝓝[<] (E.T - E.cStar theta0 theta1)) atTop := by
  apply (step_price_diverges E theta0 theta1 a h0 h1 h10 h11 ha hr).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (actual_ratio_eq E P _ _ (E.G_pos h10 h11)
    (step_stock_positive_before E theta0 theta1 a t h0 h1 ha ht)).symm

theorem paper_factor_income_ratio (E : Economy) (P : PriceSystem E) (G V : ℝ)
    (hG : 0 < G) (hV : 0 < V) :
    P.wV G V * V / (P.wG G V * G) =
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho * (G / V) ^ (-E.rho) := by
  have he := factor_income_ratio E.eta E.rho E.lam G V hG hV
  rw [← actual_ratio_eq E P G V hG hV] at he
  convert he using 1 <;> simp only [actualRatio] <;> ring

theorem factor_income_directions (E : Economy) (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    (E.rho < 0 → ((1 - E.eta) / E.eta) * E.lam ^ E.rho * x ^ (-E.rho) <
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho * y ^ (-E.rho)) ∧
    (E.rho = 0 → ((1 - E.eta) / E.eta) * E.lam ^ E.rho * x ^ (-E.rho) =
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho * y ^ (-E.rho)) ∧
    (0 < E.rho → ((1 - E.eta) / E.eta) * E.lam ^ E.rho * y ^ (-E.rho) <
      ((1 - E.eta) / E.eta) * E.lam ^ E.rho * x ^ (-E.rho)) := by
  have hc : 0 < ((1 - E.eta) / E.eta) * E.lam ^ E.rho :=
    mul_pos (div_pos (sub_pos.mpr E.eta_lt_one) E.eta_pos) (Real.rpow_pos_of_pos E.lam_pos _)
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy (neg_pos.mpr hr)) hc
  · intro hr
    simp [hr]
  · intro hr
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos hr)) hc

theorem negative_aggregate_zero_limit {ι α : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : α → ι → ℝ) (j : ι) (hj : j ∈ s) (q : ℝ) (hq : q < 0)
    (l : Filter α) (hw : ∀ i ∈ s, 0 < w i)
    (hy : ∀ᶠ t in l, ∀ i ∈ s, 0 < y t i)
    (hjlim : Tendsto (fun t => y t j) l (𝓝 0)) :
    Tendsto (fun t => (∑ i ∈ s, w i * (y t i) ^ q) ^ (1 / q)) l (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [hy] with t ht
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg (fun i hi => (mul_pos (hw i hi) (Real.rpow_pos_of_pos (ht i hi) q)).le)
  · filter_upwards [hy] with t ht
    exact negative_aggregate_bound s w (y t) j hj q hq hw ht
  · simpa using hjlim.const_mul (w j ^ (1 / q))

theorem cobb_marginal_generation_limit (eta lam G : ℝ)
    (heta1 : eta < 1) :
    Tendsto (fun V : ℝ => eta * G ^ (eta - 1) * (lam * V) ^ (1 - eta))
      (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun V : ℝ => lam * V) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun V : ℝ => V) (𝓝[>] 0) (𝓝 0)).const_mul lam
  simpa [Real.zero_rpow (ne_of_gt (sub_pos.mpr heta1))] using
    (hx.rpow_const (p := 1 - eta) (Or.inr (sub_nonneg.mpr heta1.le))).const_mul (eta * G ^ (eta - 1))

theorem cobb_marginal_verification_limit (eta lam G : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam) (hG : 0 < G) :
    Tendsto (fun V : ℝ => (1 - eta) * G ^ eta * lam ^ (1 - eta) * V ^ (-eta))
      (𝓝[>] 0) atTop := by
  exact (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos heta)).const_mul_atTop
    (mul_pos (mul_pos (sub_pos.mpr heta1) (Real.rpow_pos_of_pos hG _))
      (Real.rpow_pos_of_pos hl _))

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.actual_ratio_eq
#print axioms VerificationAsymmetry.Revision.paper_branch_ratio_strict
#print axioms VerificationAsymmetry.Revision.paper_step_price_limit
#print axioms VerificationAsymmetry.Revision.paper_factor_income_ratio
#print axioms VerificationAsymmetry.Revision.factor_income_directions
#print axioms VerificationAsymmetry.Revision.negative_aggregate_zero_limit
#print axioms VerificationAsymmetry.Revision.cobb_marginal_generation_limit
#print axioms VerificationAsymmetry.Revision.cobb_marginal_verification_limit
