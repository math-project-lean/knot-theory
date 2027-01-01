import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ProductNormalConnection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03 GC04
theorem affine_collar_geodesic {m : ℕ} (g : MetricCoeff m) (n : Fin m) (I : Set (Coord m))
    (coeff : ∀ q ∈ I, (∀ᶠ x in 𝓝 q, ∀ j, g x n j = (1 : Mat m) n j) ∧
      (∀ᶠ t : ℝ in 𝓝 0, g (q + t • axisVector n) = g q) ∧
      (∀ i j, DifferentiableAt ℝ (fun x => g x i j) q) ∧ (g q).det ≠ 0)
    (Y : ℝ → Phase m) (hy : ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t) :
    (∀ t ∈ Icc (0:ℝ) 1, (Y t).1 n = (1-t)*(Y 0).1 n + t*(Y 1).1 n) ∧
    (0 < (Y 0).1 n → 0 < (Y 1).1 n → ∀ t ∈ Icc (0:ℝ) 1, 0 < (Y t).1 n) := by
  have vel (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).2 n = (Y 0).2 n := by
    have H (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun r => (Y r).2 n) 0 s := by
      obtain ⟨hi,ds⟩ := hy s (uIcc_subset_Icc (by norm_num) ht hs)
      obtain ⟨row,flat,dg,nd⟩ := coeff _ hi
      have a := (product_normal_connection g n _ row flat dg nd).2 (Y s).2
      have v : HasDerivAt (fun r => (Y r).2) (acceleration g (Y s).1 (Y s).2) s := ds.snd
      simpa only [a] using hasDerivAt_pi.mp v n
    simpa [sub_eq_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt H intervalIntegrable_const).symm
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).1 n - (Y 0).1 n = t * (Y 0).2 n := by
    have H (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun r => (Y r).1 n) ((Y 0).2 n) s := by
      have hs' := uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc 0 1) ht hs
      have d : HasDerivAt (fun r => (Y r).1) (Y s).2 s := (hy s hs').2.fst
      simpa only [vel s hs'] using hasDerivAt_pi.mp d n
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt H intervalIntegrable_const).symm
  have e := pos 1 (by norm_num)
  have aff (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).1 n = (1-t)*(Y 0).1 n + t*(Y 1).1 n := by
    have ee : (Y 1).1 n = (Y 0).1 n + (Y 0).2 n := by linarith
    rw [ee]
    nlinarith [pos t ht]
  refine ⟨aff,?_⟩
  intro h0 h1 t ht
  rw [aff t ht]
  by_cases h : t = 0
  · simpa [h] using h0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h0.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) h1)
#print axioms affine_collar_geodesic
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
