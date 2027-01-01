import DR01NativeIntegralCoordinates
import DR01NativeEndpointCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex

/-!
# Cartan's integral identity for SC01's original differential

The negative Bochner integral is transported through SC01's original
nativeCoordinate and nativeRawD. Every derivative/integral interchange is
provided by the proven coordinate integral theorem. The cylinder is the
genuine closed interval, and the endpoint order is P_0^* - P_1^*.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Manifold MeasureTheory ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01 NativeWithin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

theorem nativeCoordinate_sub (k : ℕ) (a b : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k (a - b) p = nativeCoordinate I k a p - nativeCoordinate I k b p := rfl

variable [IsManifold I ∞ M] {P : ℝ × M → M}
  (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))

include hP in
/-- The spatial component is the original SC01 pullback by the actual time
slice, including at t = 0 and t = 1. -/
theorem cylinderCoefficient_spatial (k : ℕ) (a : PointForms (M := M) I k)
    (p : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    spatialComponent k (cylinderCoefficient I P k a p (t, z)) =
      nativeCoordinate I k (rawPullback I I (fun y => P (t, y)) k a) p z := by
  exact nativeWithinCoordinate_spatial I hP k a p t ht hz

variable [FiniteDimensional ℝ E]

include hP in
/-- Positive-degree Cartan identity on the original SC01 point-form carrier
with the original nativeRawD. Smoothness supplies all analytic hypotheses. -/
theorem nativeIntegralK_homotopy_succ (k : ℕ)
    (a : NativeSmooth (M := M) I (k + 1)) :
    nativeRawD I k (nativeIntegralK I P k a.val) +
        nativeIntegralK I P (k + 1) (nativeRawD I (k + 1) a.val) =
      rawPullback I I (fun y => P (0, y)) (k + 1) a.val -
        rawPullback I I (fun y => P (1, y)) (k + 1) a.val := by
  funext p
  apply nativeCoordinate_center_injective I (k + 1) p
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  let A := cylinderCoefficient I P (k + 1) a.val p
  let B : E → E [⋀^Fin k]→L[ℝ] ℂ := fun w => ∫ t in (0 : ℝ)..1, timeComponent k (A (t, w))
  have hK : EqOn (nativeCoordinate I k (nativeIntegralK I P k a.val) p)
      (fun w => -B w) e.target := fun w hw => nativeIntegralK_coordinate I hP k a p hw
  have hneg : extDerivWithin (fun w => -B w) e.target z = -extDerivWithin B e.target z := by
    simpa only [neg_one_smul] using
      (extDerivWithin_fun_smul (-1 : ℝ) B ((uniqueDiffOn_extChartAt_target p) z hz))
  have ht : e.target = range I ∩ I.symm ⁻¹' (chartAt H p).target := by
    change (extChartAt I p).target = _
    rw [extChartAt, OpenPartialHomeomorph.extend_target, inter_comm]
  have hu : IsOpen (I.symm ⁻¹' (chartAt H p).target) :=
    (chartAt H p).open_target.preimage I.continuous_symm
  have hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ e.target) :=
    (cylinderCoefficient_smooth I hP (k + 1) a p).of_le (by simp)
  have hc : extDerivWithin B e.target z +
        (∫ t in (0 : ℝ)..1,
          timeComponent (k + 1) (extDerivWithin A (Icc (0 : ℝ) 1 ×ˢ e.target) (t, z))) =
      spatialComponent (k + 1) (A (1, z)) - spatialComponent (k + 1) (A (0, z)) := by
    rw [ht] at hA hz ⊢
    exact Local.cartan_integral_inter_open I.convex_range I.uniqueDiffOn hu A hA hz
  have hd : (∫ t in (0 : ℝ)..1,
      timeComponent (k + 1) (extDerivWithin A (Icc (0 : ℝ) 1 ×ˢ e.target) (t, z))) =
        ∫ t in (0 : ℝ)..1,
          timeComponent (k + 1)
            (cylinderCoefficient I P (k + 2) (nativeRawD I (k + 1) a.val) p (t, z)) := by
    apply intervalIntegral.integral_congr
    intro t ht'
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht'
    exact congrArg (timeComponent (k + 1))
      (cylinderCoefficient_d I hP (k + 1) a p (q := (t, z)) ⟨ht', hz⟩)
  change nativeCoordinate I (k + 1)
      (nativeRawD I k (nativeIntegralK I P k a.val) +
        nativeIntegralK I P (k + 1) (nativeRawD I (k + 1) a.val)) p z =
    nativeCoordinate I (k + 1)
      (rawPullback I I (fun y => P (0, y)) (k + 1) a.val -
        rawPullback I I (fun y => P (1, y)) (k + 1) a.val) p z
  rw [nativeCoordinate_add, Pi.add_apply, nativeCoordinate_sub, Pi.sub_apply]
  rw [nativeCoordinate_rawD_center I k (nativeIntegralK I P k a.val) p,
    extDerivWithin_congr' hK hz, hneg,
    nativeIntegralK_coordinate I hP (k + 1)
      ⟨nativeRawD I (k + 1) a.val, nativeRawD_smooth I (k + 1) a⟩ p hz]
  rw [← hd, ← neg_add, hc, neg_sub]
  rw [cylinderCoefficient_spatial I hP (k + 1) a.val p 0 (by norm_num) hz,
    cylinderCoefficient_spatial I hP (k + 1) a.val p 1 (by norm_num) hz]

include hP in
/-- Degree zero is proved separately: K d equals the difference of the
two endpoint pullbacks, so the absolute constant value is retained. -/
theorem nativeIntegralK_homotopy_zero (a : NativeSmooth (M := M) I 0) :
    nativeIntegralK I P 0 (nativeRawD I 0 a.val) =
      rawPullback I I (fun y => P (0, y)) 0 a.val -
        rawPullback I I (fun y => P (1, y)) 0 a.val := by
  funext p
  apply nativeCoordinate_center_injective I 0 p
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  let A := cylinderCoefficient I P 0 a.val p
  have ht : e.target = range I ∩ I.symm ⁻¹' (chartAt H p).target := by
    change (extChartAt I p).target = _
    rw [extChartAt, OpenPartialHomeomorph.extend_target, inter_comm]
  have hu : IsOpen (I.symm ⁻¹' (chartAt H p).target) :=
    (chartAt H p).open_target.preimage I.continuous_symm
  have hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ e.target) :=
    (cylinderCoefficient_smooth I hP 0 a p).of_le (by simp)
  have hc : (∫ t in (0 : ℝ)..1,
      timeComponent 0 (extDerivWithin A (Icc (0 : ℝ) 1 ×ˢ e.target) (t, z))) =
      spatialComponent 0 (A (1, z)) - spatialComponent 0 (A (0, z)) := by
    rw [ht] at hA hz ⊢
    exact Local.cartan_integral_zero_inter_open I.uniqueDiffOn hu A hA hz
  have hd : (∫ t in (0 : ℝ)..1,
      timeComponent 0 (extDerivWithin A (Icc (0 : ℝ) 1 ×ˢ e.target) (t, z))) =
        ∫ t in (0 : ℝ)..1,
          timeComponent 0 (cylinderCoefficient I P 1 (nativeRawD I 0 a.val) p (t, z)) := by
    apply intervalIntegral.integral_congr
    intro t ht'
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht'
    exact congrArg (timeComponent 0)
      (cylinderCoefficient_d I hP 0 a p (q := (t, z)) ⟨ht', hz⟩)
  change nativeCoordinate I 0 (nativeIntegralK I P 0 (nativeRawD I 0 a.val)) p z =
    nativeCoordinate I 0
      (rawPullback I I (fun y => P (0, y)) 0 a.val -
        rawPullback I I (fun y => P (1, y)) 0 a.val) p z
  rw [nativeCoordinate_sub, Pi.sub_apply,
    nativeIntegralK_coordinate I hP 0 ⟨nativeRawD I 0 a.val, nativeRawD_smooth I 0 a⟩ p hz,
    ← hd, hc, neg_sub]
  rw [cylinderCoefficient_spatial I hP 0 a.val p 0 (by norm_num) hz,
    cylinderCoefficient_spatial I hP 0 a.val p 1 (by norm_num) hz]

include hP in
theorem nativeIntegralK_contraction_succ (b : M)
    (h0 : ∀ p, P (0, p) = p) (h1 : ∀ p, P (1, p) = b)
    (k : ℕ) (a : NativeSmooth (M := M) I (k + 1)) :
    nativeRawD I k (nativeIntegralK I P k a.val) +
        nativeIntegralK I P (k + 1) (nativeRawD I (k + 1) a.val) =
      a.val - rawPullback I I (fun _ : M => b) (k + 1) a.val := by
  have h := nativeIntegralK_homotopy_succ I hP k a
  rw [show (fun p => P (0, p)) = id from funext h0,
    show (fun p => P (1, p)) = (fun _ : M => b) from funext h1, rawPullback_id] at h
  exact h

include hP in
theorem nativeIntegralK_contraction_zero (b : M)
    (h0 : ∀ p, P (0, p) = p) (h1 : ∀ p, P (1, p) = b)
    (a : NativeSmooth (M := M) I 0) :
    nativeIntegralK I P 0 (nativeRawD I 0 a.val) =
      a.val - rawPullback I I (fun _ : M => b) 0 a.val := by
  have h := nativeIntegralK_homotopy_zero I hP a
  rw [show (fun p => P (0, p)) = id from funext h0,
    show (fun p => P (1, p)) = (fun _ : M => b) from funext h1, rawPullback_id] at h
  exact h

#print axioms cylinderCoefficient_spatial
#print axioms nativeIntegralK_homotopy_succ
#print axioms nativeIntegralK_homotopy_zero
#print axioms nativeIntegralK_contraction_succ
#print axioms nativeIntegralK_contraction_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
