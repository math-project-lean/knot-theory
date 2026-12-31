import KnotHolonomy.ProofExecution20261021.Task0304ActualCodimensionTwoNormalChart
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-!
The actual normal-coordinate transition of two admitted ambient charts.
The explicit e fixes the common ambient coordinates used in both determinants.
An actual positive tangent-coordinate transition and the actual local zero-section
identity force the normal derivative to be positive: its sign is not an input.

This is a local comparison at arbitrary overlap coordinates (a,0) and (b,0).
The actual inverse derivatives, smooth chart domains, zero-section identity and
positive actual tangent derivative are explicit inputs. A SAME-P caller must still
supply them from its one oriented surface atlas. No global normal frame, integral
meridian functional, complex winding comparison, tube, W or Gauss conclusion is
constructed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveNormalTransition

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting

/-- A literal lower-left zero block makes the product-basis matrix upper triangular. -/
private theorem determinant_tangent_normal
    (T : (Plane × Plane) →ₗ[ℝ] (Plane × Plane))
    (hzero : ∀ v : Plane, (T (v,0)).2 = 0) :
    let B := (LinearMap.fst ℝ Plane Plane).comp
      (T.comp (LinearMap.inl ℝ Plane Plane))
    let D := (LinearMap.snd ℝ Plane Plane).comp
      (T.comp (LinearMap.inr ℝ Plane Plane))
    T.det = B.det * D.det := by
  classical
  let B := (LinearMap.fst ℝ Plane Plane).comp
    (T.comp (LinearMap.inl ℝ Plane Plane))
  let U := (LinearMap.fst ℝ Plane Plane).comp
    (T.comp (LinearMap.inr ℝ Plane Plane))
  let D := (LinearMap.snd ℝ Plane Plane).comp
    (T.comp (LinearMap.inr ℝ Plane Plane))
  let b := Module.finBasis ℝ Plane
  let bp := b.prod b
  have hmatrix :
      LinearMap.toMatrix bp bp T =
        Matrix.fromBlocks (LinearMap.toMatrix b b B)
          (LinearMap.toMatrix b b U) 0 (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;>
      simp [bp, B, U, D, LinearMap.toMatrix_apply,
        Module.Basis.prod_apply, hzero]
  change T.det = B.det * D.det
  rw [← LinearMap.det_toMatrix bp, hmatrix, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- Positive ambient inverse derivatives and positive tangent transition imply
a positive normal block, using the actual transition A2 inverse after A1. -/
theorem positive_normal_block
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (A1 A2 : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (hA1 : 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap).toLinearMap)
    (hA2 : 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp A2.toContinuousLinearMap).toLinearMap)
    (hzero : ∀ v : Plane, (A2.symm (A1 (v,0))).2 = 0)
    (hB : 0 < LinearMap.det
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        ((A2.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap).comp
          (ContinuousLinearMap.inl ℝ Plane Plane))).toLinearMap) :
    0 < LinearMap.det
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp
        ((A2.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap).comp
          (ContinuousLinearMap.inr ℝ Plane Plane))).toLinearMap := by
  let T : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
    A2.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap
  have hcomp :
      (e.symm.toContinuousLinearMap.comp A2.toContinuousLinearMap).comp T =
        e.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change e.symm (A2 (A2.symm (A1 z))) = e.symm (A1 z)
    rw [A2.apply_symm_apply]
  have hdet :
      LinearMap.det (e.symm.toContinuousLinearMap.comp A2.toContinuousLinearMap).toLinearMap *
        LinearMap.det T.toLinearMap =
      LinearMap.det (e.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap).toLinearMap := by
    have h := congrArg
      (fun C : (Plane × Plane) →L[ℝ] (Plane × Plane) =>
        LinearMap.det C.toLinearMap) hcomp
    change LinearMap.det
      ((e.symm.toContinuousLinearMap.comp A2.toContinuousLinearMap).toLinearMap.comp
        T.toLinearMap) = _ at h
    rwa [LinearMap.det_comp] at h
  have hTpos : 0 < LinearMap.det T.toLinearMap := by
    by_contra hn
    have hle : LinearMap.det T.toLinearMap ≤ 0 := le_of_not_gt hn
    have hmul := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA2) hle
    rw [hdet] at hmul
    exact (not_le_of_gt hA1) hmul
  have hz : ∀ v : Plane, (T.toLinearMap (v,0)).2 = 0 := hzero
  have hblocks := determinant_tangent_normal T.toLinearMap hz
  change 0 < LinearMap.det
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp
      (T.comp (ContinuousLinearMap.inr ℝ Plane Plane))).toLinearMap
  have htri :
      LinearMap.det T.toLinearMap =
        LinearMap.det ((ContinuousLinearMap.fst ℝ Plane Plane).comp
          (T.comp (ContinuousLinearMap.inl ℝ Plane Plane))).toLinearMap *
        LinearMap.det ((ContinuousLinearMap.snd ℝ Plane Plane).comp
          (T.comp (ContinuousLinearMap.inr ℝ Plane Plane))).toLinearMap := hblocks
  rw [htri] at hTpos
  by_contra hn
  have hle :
      LinearMap.det ((ContinuousLinearMap.snd ℝ Plane Plane).comp
        (T.comp (ContinuousLinearMap.inr ℝ Plane Plane))).toLinearMap ≤ 0 :=
    le_of_not_gt hn
  exact (not_le_of_gt hTpos)
    (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB) hle)

/-- For the literal normal-coordinate transition at any admitted overlap point,
the actual normal derivative is positive. Smoothness is supplied on a genuine
open neighborhood on which both actual chart evaluations lie in their domains. -/
theorem actual_positive_normal_transition
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (E1 E2 : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a b : Plane) (x : SphereChart.E4)
    (ha : (a,0) ∈ E1.target) (hx : x ∈ E2.source)
    (hc1 : E1.symm (a,0) = x) (hc2 : E2 x = (b,0))
    (hSm1 : ContDiffOn ℝ ∞ E1.symm E1.target)
    (hSm2 : ContDiffOn ℝ ∞ E2 E2.source)
    (A1 A2 : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (hd1 : HasFDerivAt E1.symm A1.toContinuousLinearMap (a,0))
    (hd2 : HasFDerivAt E2 A2.symm.toContinuousLinearMap x)
    (hA1 : 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap).toLinearMap)
    (hA2 : 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp A2.toContinuousLinearMap).toLinearMap)
    (hzero : (fun v : Plane => (E2 (E1.symm (v,0))).2) =ᶠ[𝓝 a]
      (fun _ : Plane => (0 : Plane)))
    (hB : 0 < LinearMap.det
      (fderiv ℝ (fun v : Plane => (E2 (E1.symm (v,0))).1) a).toLinearMap) :
    let T : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
      A2.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap
    let D : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ Plane Plane).comp
      (T.comp (ContinuousLinearMap.inr ℝ Plane Plane))
    HasFDerivAt (fun z : Plane => (E2 (E1.symm (a,z))).2) D 0 ∧
      0 < LinearMap.det D.toLinearMap ∧
      (E2 (E1.symm (a,0))).2 = 0 ∧
      ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
        (∀ z ∈ V, (a,z) ∈ E1.target ∧ E1.symm (a,z) ∈ E2.source) ∧
        ContDiffOn ℝ ∞ (fun z : Plane => (E2 (E1.symm (a,z))).2) V := by
  let T : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
    A2.symm.toContinuousLinearMap.comp A1.toContinuousLinearMap
  let D : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ Plane Plane).comp
    (T.comp (ContinuousLinearMap.inr ℝ Plane Plane))
  have hd2' : HasFDerivAt E2 A2.symm.toContinuousLinearMap (E1.symm (a,0)) := by
    simpa only [hc1] using hd2
  have hDT : HasFDerivAt (fun z : Plane × Plane => E2 (E1.symm z)) T (a,0) :=
    hd2'.comp (a,0) hd1
  have hLeft : HasFDerivAt (fun v : Plane => (v,(0 : Plane)))
      (ContinuousLinearMap.inl ℝ Plane Plane) a :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) a (0 : Plane)
  have hDTLeft : HasFDerivAt (fun v : Plane => E2 (E1.symm (v,0)))
      (T.comp (ContinuousLinearMap.inl ℝ Plane Plane)) a := by
    simpa only [Function.comp_def] using hDT.comp a hLeft
  have hTang : HasFDerivAt (fun v : Plane => (E2 (E1.symm (v,0))).1)
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        (T.comp (ContinuousLinearMap.inl ℝ Plane Plane))) a := hDTLeft.fst
  have hNT : HasFDerivAt (fun v : Plane => (E2 (E1.symm (v,0))).2)
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp
        (T.comp (ContinuousLinearMap.inl ℝ Plane Plane))) a := hDTLeft.snd
  have hZ : HasFDerivAt (fun v : Plane => (E2 (E1.symm (v,0))).2) 0 a :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) a).congr_of_eventuallyEq hzero
  have hLLmap :
      (ContinuousLinearMap.snd ℝ Plane Plane).comp
        (T.comp (ContinuousLinearMap.inl ℝ Plane Plane)) = 0 := hNT.unique hZ
  have hLL (v : Plane) : (A2.symm (A1 (v,0))).2 = 0 := by
    have hv := congrArg (fun C : Plane →L[ℝ] Plane => C v) hLLmap
    simpa [T] using hv
  have hB' := hB
  rw [hTang.fderiv] at hB'
  have hDpos : 0 < LinearMap.det D.toLinearMap :=
    positive_normal_block e A1 A2 hA1 hA2 hLL hB'
  have hRight : HasFDerivAt (fun z : Plane => (a,z))
      (ContinuousLinearMap.inr ℝ Plane Plane) (0 : Plane) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) a (0 : Plane)
  have hDTRight : HasFDerivAt (fun z : Plane => E2 (E1.symm (a,z)))
      (T.comp (ContinuousLinearMap.inr ℝ Plane Plane)) (0 : Plane) := by
    simpa only [Function.comp_def] using hDT.comp (0 : Plane) hRight
  have hDN : HasFDerivAt (fun z : Plane => (E2 (E1.symm (a,z))).2) D 0 :=
    hDTRight.snd
  let S : Set (Plane × Plane) := E1.target ∩ E1.symm ⁻¹' E2.source
  have hSopen : IsOpen S :=
    E1.symm.continuousOn.isOpen_inter_preimage E1.open_target E2.open_source
  let V : Set Plane := (fun z : Plane => (a,z)) ⁻¹' S
  have hVopen : IsOpen V :=
    hSopen.preimage (continuous_const.prodMk continuous_id)
  have hV0 : (0 : Plane) ∈ V := by
    refine ⟨ha,?_⟩
    change E1.symm (a,0) ∈ E2.source
    rw [hc1]
    exact hx
  have hVsm : ContDiffOn ℝ ∞ (fun z : Plane => (E2 (E1.symm (a,z))).2) V := by
    intro z hz
    have h1 : ContDiffAt ℝ ∞ E1.symm (a,z) :=
      (hSm1 (a,z) hz.1).contDiffAt (E1.open_target.mem_nhds hz.1)
    have h2 : ContDiffAt ℝ ∞ E2 (E1.symm (a,z)) :=
      (hSm2 (E1.symm (a,z)) hz.2).contDiffAt (E2.open_source.mem_nhds hz.2)
    have hi : ContDiffAt ℝ ∞ (fun z : Plane => (a,z)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (contDiffAt_snd.comp z (h2.comp z (h1.comp z hi))).contDiffWithinAt
  refine ⟨hDN,hDpos,?_,V,hVopen,hV0,?_,hVsm⟩
  · simp only [hc1,hc2]
  · intro z hz
    exact hz

end KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveNormalTransition
