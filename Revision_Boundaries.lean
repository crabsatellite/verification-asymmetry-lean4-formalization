import Revision_Production
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace VerificationAsymmetry.Revision

open Filter Set
open scoped Topology

noncomputable def cesExpression (eta rho lam G V : ℝ) : ℝ :=
  (eta * G ^ rho + (1 - eta) * (lam * V) ^ rho) ^ (1 / rho)

noncomputable def factoredCESBase (eta rho lam G V : ℝ) : ℝ :=
  eta * (G / (lam * V)) ^ rho + 1 - eta

theorem ces_factorization (eta rho lam G V : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hV : 0 < V) (hr : rho ≠ 0) :
    cesExpression eta rho lam G V =
      lam * V * (factoredCESBase eta rho lam G V) ^ (1 / rho) := by
  have hx := mul_pos hl hV
  have hb : 0 < factoredCESBase eta rho lam G V := by
    unfold factoredCESBase
    have := mul_pos heta (Real.rpow_pos_of_pos (div_pos hG hx) rho)
    linarith
  have he : eta * G ^ rho + (1 - eta) * (lam * V) ^ rho =
      (lam * V) ^ rho * factoredCESBase eta rho lam G V := by
    unfold factoredCESBase
    rw [Real.div_rpow hG.le hx.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx rho)] <;> ring
  rw [cesExpression, he, Real.mul_rpow (Real.rpow_nonneg hx.le _) hb.le,
    ← Real.rpow_mul hx.le, mul_one_div_cancel hr, Real.rpow_one]

theorem factored_base_limit (eta rho lam G : ℝ)
    (hl : 0 < lam) (hG : 0 < G) (hr : rho < 0) :
    Tendsto (factoredCESBase eta rho lam G) (𝓝[>] 0) (𝓝 (1 - eta)) := by
  have hv : Tendsto (fun V : ℝ => lam * V) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using tendsto_const_nhds.mul (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with V hV
      exact mul_pos hl hV
  have hinv := tendsto_inv_nhdsGT_zero.comp hv
  have hquot : Tendsto (fun V : ℝ => G / (lam * V)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hG
  have hp := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp hquot
  have he : - -rho = rho := neg_neg rho
  simp only [he] at hp
  simpa [factoredCESBase] using
    ((tendsto_const_nhds.mul hp).add tendsto_const_nhds).sub tendsto_const_nhds

theorem ces_negative_output_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hl : 0 < lam)
    (hG : 0 < G) (hr : rho < 0) :
    Tendsto (cesExpression eta rho lam G) (𝓝[>] 0) (𝓝 0) := by
  have hb := (factored_base_limit eta rho lam G hl hG hr).rpow_const (p := 1 / rho)
    (Or.inl (ne_of_gt (sub_pos.mpr heta1)))
  have hzero : Tendsto (fun V : ℝ => lam * V) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
  apply (show Tendsto (fun V => lam * V * factoredCESBase eta rho lam G V ^ (1 / rho))
    (𝓝[>] 0) (𝓝 0) by simpa using hzero.mul hb).congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  exact (ces_factorization eta rho lam G V heta heta1 hl hG hV (ne_of_lt hr)).symm

theorem ces_positive_output_limit (eta rho lam G : ℝ)
    (heta : 0 < eta) (hl : 0 < lam) (hG : 0 < G) (hr : 0 < rho) :
    Tendsto (cesExpression eta rho lam G) (𝓝[>] 0) (𝓝 (eta ^ (1 / rho) * G)) := by
  have hv : Tendsto (fun V : ℝ => (lam * V) ^ rho) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun V : ℝ => lam * V) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
    simpa [Real.zero_rpow (ne_of_gt hr)] using hlin.rpow_const (Or.inr hr.le)
  have hs : Tendsto (fun V : ℝ => eta * G ^ rho + (1 - eta) * (lam * V) ^ rho)
      (𝓝[>] 0) (𝓝 (eta * G ^ rho)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hv)
  have hlim := hs.rpow_const (p := 1 / rho) (Or.inl (ne_of_gt (mul_pos heta (Real.rpow_pos_of_pos hG _))))
  simpa only [cesExpression, Real.mul_rpow heta.le (Real.rpow_nonneg hG.le _),
    ← Real.rpow_mul hG.le, mul_one_div_cancel (ne_of_gt hr), Real.rpow_one] using hlim

theorem cobb_output_limit (eta lam G : ℝ) (heta1 : eta < 1) :
    Tendsto (fun V : ℝ => G ^ eta * (lam * V) ^ (1 - eta))
      (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun V : ℝ => lam * V) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
  have hp := hlin.rpow_const (p := 1 - eta) (Or.inr (sub_nonneg.mpr heta1.le))
  simpa [Real.zero_rpow (ne_of_gt (sub_pos.mpr heta1))] using tendsto_const_nhds.mul hp

theorem negative_aggregate_bound {ι : Type*} (s : Finset ι)
    (w y : ι → ℝ) (j : ι) (hj : j ∈ s) (q : ℝ) (hq : q < 0)
    (hw : ∀ i ∈ s, 0 < w i) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, w i * (y i) ^ q) ^ (1 / q) ≤
      (w j) ^ (1 / q) * y j := by
  have hjpos : 0 < w j * (y j) ^ q :=
    mul_pos (hw j hj) (Real.rpow_pos_of_pos (hy j hj) q)
  have hle : w j * (y j) ^ q ≤ ∑ i ∈ s, w i * (y i) ^ q := by
    exact Finset.single_le_sum (fun i hi => (mul_pos (hw i hi) (Real.rpow_pos_of_pos (hy i hi) q)).le) hj
  have hpow := Real.rpow_le_rpow_of_nonpos hjpos hle (one_div_nonpos.mpr hq.le)
  simpa only [Real.mul_rpow (hw j hj).le (Real.rpow_nonneg (hy j hj).le q),
    ← Real.rpow_mul (hy j hj).le, mul_one_div_cancel (ne_of_lt hq), Real.rpow_one] using hpow

end VerificationAsymmetry.Revision

#print axioms VerificationAsymmetry.Revision.ces_factorization
#print axioms VerificationAsymmetry.Revision.ces_negative_output_limit
#print axioms VerificationAsymmetry.Revision.ces_positive_output_limit
#print axioms VerificationAsymmetry.Revision.cobb_output_limit
#print axioms VerificationAsymmetry.Revision.negative_aggregate_bound
