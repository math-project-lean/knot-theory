import KnotHolonomy.P002I02.OriginalNativeMetric
import P053OriginalRegularNativeLocalCharts

/-!
The original physical orientation, pulled back through the actual same-S
chart tangent.  Its arrow transformation is derived from the already proved
literal tangent chain rule.  A positive Jacobian is equivalent to agreement
of the signs of these actual orientation coefficients; no sign agreement is
assumed or supplied by this module.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalNativeOrientationForm (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    ContinuousAlternatingMap ℝ (Model 4) ℝ (Fin 4) :=
  (ASDGeometry.orientationForm S.completion (originalNativePoint S i z)).compContinuousLinearMap
    (originalNativeTangent S i z)

def originalNativeOrientationCoefficient (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) : ℝ :=
  originalNativeOrientationForm S i z (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem originalPhysicalOrientation_transport
    {p q : ASDGeometry.Complement S.completion} (h : p = q)
    (v : Fin 4 → TangentSpace (𝓡 4) p) :
    ASDGeometry.orientationForm S.completion p v =
      ASDGeometry.orientationForm S.completion q (fun k => h ▸ v k) := by
  cases h
  rfl

theorem originalNativeOrientationForm_arrow (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) :
    originalNativeOrientationForm S F.sourceChart z =
      (originalNativeOrientationForm S F.targetChart
        (originalNativeArrowPoint S F z hz)).compContinuousLinearMap
          (fderiv ℝ F.change z.val) := by
  ext v
  change ASDGeometry.orientationForm S.completion (originalNativePoint S F.sourceChart z)
      (fun k => originalNativeTangent S F.sourceChart z (v k)) = _
  rw [originalPhysicalOrientation_transport S
    (originalNativeArrowPoint_base S F z hz).symm]
  change ASDGeometry.orientationForm S.completion
      (originalNativePoint S F.targetChart (originalNativeArrowPoint S F z hz))
        (fun k => (originalNativeArrowPoint_base S F z hz).symm ▸
          originalNativeTangent S F.sourceChart z (v k)) =
    ASDGeometry.orientationForm S.completion
      (originalNativePoint S F.targetChart (originalNativeArrowPoint S F z hz))
        (fun k => originalNativeTangent S F.targetChart (originalNativeArrowPoint S F z hz)
          (fderiv ℝ F.change z.val (v k)))
  congr 1
  funext k
  exact originalNativeTangent_arrow S F z hz (v k)

theorem originalCartesianOrientation_det
    (f : ContinuousAlternatingMap ℝ (Model 4) ℝ (Fin 4))
    (T : Model 4 →L[ℝ] Model 4) :
    f (fun k => T (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
      f (EuclideanSpace.basisFun (Fin 4) ℝ) * T.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := congrArg (fun a : AlternatingMap ℝ (Model 4) ℝ (Fin 4) =>
    a (T ∘ b)) (f.toAlternatingMap.eq_smul_basis_det b)
  have hb : b.det (T ∘ b) = T.det := by
    change b.det (T.toLinearMap ∘ b) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  change f (fun k => T (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
    f (EuclideanSpace.basisFun (Fin 4) ℝ) * b.det (T ∘ b) at h
  exact h.trans (congrArg (f (EuclideanSpace.basisFun (Fin 4) ℝ) * ·) hb)

/-- Exact orientation transformation, including the original chart signs. -/
theorem originalNativeOrientationCoefficient_arrow (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) :
    originalNativeOrientationCoefficient S F.sourceChart z =
      originalNativeOrientationCoefficient S F.targetChart
        (originalNativeArrowPoint S F z hz) * (fderiv ℝ F.change z.val).det := by
  unfold originalNativeOrientationCoefficient
  rw [originalNativeOrientationForm_arrow S F z hz]
  change (originalNativeOrientationForm S F.targetChart (originalNativeArrowPoint S F z hz))
    (fun k => fderiv ℝ F.change z.val (EuclideanSpace.basisFun (Fin 4) ℝ k)) = _
  exact originalCartesianOrientation_det _ _

theorem originalNativeTangent_injective (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Function.Injective (originalNativeTangent S i z) := by
  apply (injective_iff_map_eq_zero (originalNativeTangent S i z)).mpr
  intro v hv
  by_contra hne
  have hp := originalNativeMetricTensor_positive S i z.val z.property.1 v hne
  rw [originalNativeMetricTensor_eq_original S hS, hv] at hp
  simp at hp

theorem originalNativeTangent_surjective (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    Function.Surjective (originalNativeTangent S i z) := by
  let e := ASDGeometry.tangentCoordinates S.completion (originalNativePoint S i z)
  let T := e.toContinuousLinearMap.comp (originalNativeTangent S i z)
  have hT : Function.Injective T := e.injective.comp (originalNativeTangent_injective S hS i z)
  have hs : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT
  intro v
  obtain ⟨w, hw⟩ := hs (e v)
  exact ⟨w, e.injective hw⟩

theorem originalPhysicalOrientation_ne_zero (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.orientationForm S.completion q ≠ 0 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let e := originalInclusionPartialDiffeomorph S q
  have he : e.toOpenPartialHomeomorph.MDifferentiable (𝓡 4) (𝓡 4) :=
    ⟨e.mdifferentiableOn (by simp), e.symm.mdifferentiableOn (by simp)⟩
  have hs : Function.Surjective
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient d) q) := he.mfderiv_surjective (by trivial)
  intro h
  apply S.completion.ambientOrientation.nonvanishing q.val
  ext v
  choose w hw using fun k => hs (v k)
  have hh := congrArg (fun f : ContinuousAlternatingMap ℝ
    (TangentSpace (𝓡 4) q) ℝ (Fin 4) => f w) h
  simpa only [ASDGeometry.orientationForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hw, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using hh

theorem originalNativeOrientationForm_ne_zero (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    originalNativeOrientationForm S i z ≠ 0 := by
  intro h
  apply originalPhysicalOrientation_ne_zero S (originalNativePoint S i z)
  ext v
  choose w hw using fun k => originalNativeTangent_surjective S hS i z (v k)
  have hh := congrArg (fun f : ContinuousAlternatingMap ℝ (Model 4) ℝ (Fin 4) => f w) h
  simpa only [originalNativeOrientationForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hw,
    Function.comp_def, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using hh

theorem originalNativeOrientationCoefficient_ne_zero (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    originalNativeOrientationCoefficient S i z ≠ 0 := by
  intro h
  apply originalNativeOrientationForm_ne_zero S hS i z
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact ((originalNativeOrientationForm S i z).toAlternatingMap.map_basis_eq_zero_iff
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).mp h

/-- The exact remaining sign condition for an actual arrow at an off-axis
point. Both sides mention only the unchanged original data. -/
theorem originalNativeArrowOrientation_iff_originalSigns (hS : S.GeometryConditions)
    (F : OriginalNativeArrow S) (z : OriginalNativeOffAxis S F.sourceChart)
    (hz : z.val ∈ F.change.source) :
    0 < (fderiv ℝ F.change z.val).det ↔
      0 < originalNativeOrientationCoefficient S F.sourceChart z *
        originalNativeOrientationCoefficient S F.targetChart
          (originalNativeArrowPoint S F z hz) := by
  rw [originalNativeOrientationCoefficient_arrow S F z hz]
  have hc := originalNativeOrientationCoefficient_ne_zero S hS F.targetChart
    (originalNativeArrowPoint S F z hz)
  have hs := sq_pos_of_ne_zero hc
  constructor
  · intro hd
    have hp := mul_pos hd hs
    nlinarith
  · intro hp
    by_contra hn
    have hd := le_of_not_gt hn
    have hnp := mul_nonpos_of_nonpos_of_nonneg hd (le_of_lt hs)
    nlinarith

#print axioms originalNativeOrientationCoefficient_arrow
#print axioms originalNativeOrientationCoefficient_ne_zero
#print axioms originalNativeArrowOrientation_iff_originalSigns

end KnotHolonomy.P002I02
