import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFirstJet
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor

/-!
The SAME original tensor pulled back by the genuine translated normal
map and read in the transported baseline normal fiber frame. The
reference derivative and Levi-Civita corrections are retained literally.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndPhysicalInverse NativeEndTranslationSlabs
open NativeEndParameterMetricTranslation NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient NativeCovariantCalculus
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeRiemannianParameterGram
open NativeNormalCoverLeviCivita NativeNormalCoverCovariantTensor NativeGlobalTangentValues
open NativeModelTensorCoefficients NativeModelCovariantTensor NativeModelCovariantAlgebra
open ActualTranslatedNormalReference ActualTranslatedNormalReferenceCalculus ActualTranslatedNormalFirstJet
open ActualTranslatedNormalConnectionJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The exact linear readout in the transported original fiber, written
over the actual totalized parameter map to retain dependent fiber types. -/
def actualTranslatedNormalFiberMap
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (y : Model 4) :
    Fiber S.bundle (nativeTranslatedCoverBase S side anchor c hc q₀ s y) →L[ℝ] AdjointModel :=
  (actualNormalEndGauge S side s y).comp
    (actualPhysicalEndHilbertFrame S side (nativeTranslatedCoverBase S side anchor c hc q₀ s y)
      (nativePhysicalEndTranslation_mem_end S.completion side anchor c hc
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀ y))).toContinuousLinearEquiv.toContinuousLinearMap

theorem actualTranslatedNormalFiberMap_apply
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (y : Model 4)
    (A : Fiber S.bundle (nativeTranslatedCoverBase S side anchor c hc q₀ s y)) :
    actualTranslatedNormalFiberMap S side anchor c hc q₀ s y A =
      actualNormalEndGauge S side s y
        (nativeEndHilbertCoefficient S.bundle side
          (nativeTranslatedCoverBase S side anchor c hc q₀ s y) A) := by
  change actualNormalEndGauge S side s y (actualPhysicalEndHilbertFrame S side _ _ A) = _
  rw [actualPhysicalEndHilbertFrame_apply]

def actualTranslatedNormalTensor {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p) (y : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  (actualTranslatedNormalFiberMap S side anchor c hc q₀ s y).compContinuousMultilinearMap
    ((T (nativeTranslatedCoverBase S side anchor c hc q₀ s y)).compContinuousLinearMap
      (fun _ => actualParameterTangent S.completion
        (nativeTranslatedCoverBase S side anchor c hc q₀ s) y))

theorem actualTranslatedNormalTensor_apply {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p) (y : Model 4)
    (v : Fin p → Model 4) :
    actualTranslatedNormalTensor S side anchor c hc q₀ s T y v =
      actualNormalEndGauge S side s y
        (nativeEndHilbertCoefficient S.bundle side (nativeTranslatedCoverBase S side anchor c hc q₀ s y)
          (T (nativeTranslatedCoverBase S side anchor c hc q₀ s y)
            (fun j => actualParameterTangent S.completion
              (nativeTranslatedCoverBase S side anchor c hc q₀ s) y (v j)))) := by
  exact actualTranslatedNormalFiberMap_apply S side anchor c hc q₀ s y _

/-- Smoothness of the actual derivative-applied tangent vector, proved
from the actual local smoothness of the parameter map. -/
theorem actualParameterTangent_contMDiffAt
    (f : Model 4 → ASDGeometry.Complement S.completion) (z v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z →
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4).tangent ∞
      (fun y => (⟨f y,actualParameterTangent S.completion f y v⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hf
  have hphi := hf.mfderiv_const (m := ∞) (by simp)
  have hv : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4).tangent ∞
      (fun y => (⟨y,(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
        TangentBundle 𝓘(ℝ,Model 4) (Model 4))) z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hphi.clm_apply_of_inCoordinates hv hf

/-- Every original smooth tensor supplies a smooth transported normal
tensor on the genuine off-axis end, with no independent lift input. -/
theorem actualTranslatedNormalTensor_contDiffAt {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel T →
    ContDiffAt ℝ ∞ (actualTranslatedNormalTensor S side anchor c hc q₀ s T) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let a := actualTranslatedNormalTensor S side anchor c hc q₀ s T
  have hf := nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s z hend
  have hfe : (f z.val).val ∈ actualEndOpen S.completion side :=
    nativePhysicalEndTranslation_mem_end S.completion side anchor c hc _
  have hcoeff (index : Fin p → Fin 4) : ContDiffAt ℝ ∞
      (fun y => a y (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) z.val := by
    have ht := nativeEndTensorCoefficient_along_contMDiffAt S.bundle S.adjoint side T f
      (fun j y => actualParameterTangent S.completion f y
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j))) z.val hfe hT hf
      (fun j => actualParameterTangent_contMDiffAt S f z.val
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j)) hf)
    have hg := (actualNormalEndGauge_contDiffAt S side s z hend).clm_apply ht.contDiffAt
    apply hg.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => actualTranslatedNormalTensor_apply S side anchor c hc q₀ s T y _)
  have hrec : ContDiffAt ℝ ∞
      (fun y => actualModelTensorFromCoefficients
        (fun index => a y (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) z.val := by
    apply ContDiffAt.sum
    intro index hi
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) AdjointModel
      (actualModelTensorMonomial index)).contDiff.contDiffAt.comp z.val (hcoeff index)
  apply hrec.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => (actualModelTensorFromCoefficients_reconstruct (a y)).symm)

theorem actualTranslatedNormal_parameterTangent
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v =
      mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
        (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hb := coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z
  have he : (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val).val ∈ actualEndOpen S.completion side := by
    rw [coverBaseExtension_apply]
    exact hend
  have ht := nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc
    (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) he
  unfold actualParameterTangent nativeTranslatedCoverBase
  rw [mfderiv_comp z.val (ht.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))]
  change mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
    (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val)
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) = _
  rw [coverBaseExtension_mfderiv_apply,coverBaseExtension_apply]

theorem actualTranslatedNormalSection_reference_derivative_parameter (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    coverDirection (referenceCoverCoefficients S hS s)
      (actualTranslatedNormalSection S side anchor c hc q₀ s T) v z.val =
      actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val
        (S.nativeAdjoint.val T (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
          (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualTranslatedNormalFiberMap_apply,
    actualTranslatedNormal_parameterTangent S side anchor c hc q₀ s z hend v,
    nativeTranslatedCoverBase_apply]
  have h := actualTranslatedNormalSection_reference_derivative S hS side anchor c hc q₀ s T hT z hend ht v
  rw [actualTranslatedNormalFiberFrame_apply] at h
  exact h

theorem actualTranslatedNormal_mpullback_apply (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      actualParameterTangent S.completion f z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val) = X (f z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X
  have hi := (actualTranslatedNormal_mfderiv_isInvertible_germ S hS side anchor c hc q₀ s z hend ht).self_of_nhds
  change mfderiv (𝓡 4) (𝓡 4) f z.val
    ((mfderiv (𝓡 4) (𝓡 4) f z.val).inverse (X (f z.val))) = _
  exact hi.self_apply_inverse _

theorem actualTranslatedNormal_mpullback_eq_of_value (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      X (f z.val) = actualParameterTangent S.completion f z.val v →
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val = v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X hX
  have hi := (actualTranslatedNormal_mfderiv_isInvertible_germ S hS side anchor c hc q₀ s z hend ht).self_of_nhds
  change (mfderiv (𝓡 4) (𝓡 4) f z.val).inverse (X (f z.val)) = v
  rw [hX]
  exact hi.inverse_apply_self v

theorem actualTranslatedNormal_mpullback_contDiffAt (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    ∀ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) (f z.val) →
      ContDiffAt ℝ ∞ (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X hX
  have hi := (actualTranslatedNormal_mfderiv_isInvertible_germ S hS side anchor c hc q₀ s z hend ht).self_of_nhds
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (hX.mpullback_vectorField_preimage
      (nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s z hend) hi (by simp))

/-- The same original tensor contracted with one global physical field
family agrees as a germ with its translated tensor contracted with the
actual pullback fields. Invertibility was derived from the original metric. -/
theorem actualTranslatedNormal_tensor_contraction_germ (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (X : Fin p → ASDConfiguration.VectorField (G := S.completion)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualTranslatedNormalSection S side anchor c hc q₀ s (fun q => T q (fun j => X j q)) =ᶠ[𝓝 z.val]
      (fun y => actualTranslatedNormalTensor S side anchor c hc q₀ s T y
        (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (nativeTranslatedCoverBase S side anchor c hc q₀ s) (X j) y)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
  filter_upwards [actualTranslatedNormal_mfderiv_isInvertible_germ S hS side anchor c hc q₀ s z hend ht]
    with y hy
  rw [actualTranslatedNormalTensor_apply]
  change actualNormalEndGauge S side s y
      (nativeEndHilbertCoefficient S.bundle side (f y) (T (f y) (fun j => X j (f y)))) =
    actualNormalEndGauge S side s y
      (nativeEndHilbertCoefficient S.bundle side (f y)
        (T (f y) (fun j => actualParameterTangent S.completion f y
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X j) y))))
  apply congrArg (fun A => actualNormalEndGauge S side s y (nativeEndHilbertCoefficient S.bundle side (f y) A))
  apply congrArg (T (f y))
  funext j
  exact (hy.self_apply_inverse (X j (f y))).symm

theorem actualTranslatedNormal_covariant_contraction (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    let a := actualTranslatedNormalTensor S side anchor c hc q₀ s T
    ∀ (hT : SmoothTensor AdjointModel T)
      (X : Fin p → ASDConfiguration.VectorField (G := S.completion)),
      (∀ j, ASDConfiguration.SmoothVectorField (X j)) →
      actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val
        (S.nativeAdjoint.val (fun q => T q (fun j => X j q)) (f z.val)
          (actualParameterTangent S.completion f z.val v)) =
        fderiv ℝ (fun y => a y
          (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X j) y)) z.val v +
        referenceCoverCoefficients S hS s z.val v
          (a z.val (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X j) z.val)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro f a hT X hX
  have hcontract : SmoothSection S.bundle S.adjoint (fun q => T q (fun j => X j q)) :=
    smoothTensor_contraction_contMDiff AdjointModel T hT X hX
  have h := actualTranslatedNormalSection_reference_derivative_parameter S hS side anchor c hc q₀ s
    (fun q => T q (fun j => X j q)) hcontract z hend ht v
  have he := actualTranslatedNormal_tensor_contraction_germ S hS side anchor c hc q₀ s T z hend ht X
  change fderiv ℝ (actualTranslatedNormalSection S side anchor c hc q₀ s (fun q => T q (fun j => X j q)))
      z.val v + referenceCoverCoefficients S hS s z.val v
        (actualTranslatedNormalSection S side anchor c hc q₀ s (fun q => T q (fun j => X j q)) z.val) = _ at h
  rw [he.fderiv_eq,he.eq_of_nhds] at h
  exact h.symm

/-- Exact commutation with the SAME original covariant tensor, for
every rank and every actual outward shift. The normal B and normal
Levi-Civita connection remain the fixed baseline coefficients. -/
theorem actualTranslatedNormalTensor_covariant_eq (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (v : Fin (p+1) → Model 4),
      actualReferenceCoverCovariantTensor S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) z.val v =
      actualTranslatedNormalTensor S side anchor c hc q₀ s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) z.val v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT v
  let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let q := f z.val
  let L := actualParameterTangent S.completion f z.val
  let I := actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val
  let a := actualTranslatedNormalTensor S side anchor c hc q₀ s T
  have hmaps : actualReferenceCoverCovariantTensor S hS s a z.val =
      actualTranslatedNormalTensor S side anchor c hc q₀ s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) z.val := by
    apply actualModelTensor_ext_basis
    intro index
    let e : Fin (p+1) → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
    obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues q (fun j : Fin (p+1) => L (e j))
    let Y : Fin (p+1) → VectorField (n := 4) (M := Model 4) :=
      fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X j)
    have hy (j : Fin (p+1)) : Y j z.val = e j :=
      actualTranslatedNormal_mpullback_eq_of_value S hS side anchor c hc q₀ s z hend ht (e j)
        (X j) (hXvalue j)
    have hY (j : Fin (p+1)) : DifferentiableAt ℝ (Y j) z.val :=
      (actualTranslatedNormal_mpullback_contDiffAt S hS side anchor c hc q₀ s z hend ht
        (X j) (hXs j q)).differentiableAt (by simp)
    have haz : DifferentiableAt ℝ a z.val :=
      (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q₀ s T z hend hT).differentiableAt (by simp)
    have hmodel := actualModelCovariantTensor_basis_moving_fields
      (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) a z.val index Y hy haz hY
    have hdirection := actualTranslatedNormal_covariant_contraction S hS side anchor c hc q₀ s T
      z hend ht (e 0) hT (fun j : Fin p => X j.succ) (fun j => hXs j.succ)
    change I (S.nativeAdjoint.val (fun q => T q (fun j : Fin p => X j.succ q)) q (L (e 0))) =
      fderiv ℝ (fun y => a y (fun j : Fin p => Y j.succ y)) z.val (e 0) +
        referenceCoverCoefficients S hS s z.val (e 0)
          (a z.val (fun j : Fin p => Y j.succ z.val)) at hdirection
    have hcorr (slot : Fin p) :
        a z.val (Function.update (fun j : Fin p => Y j.succ z.val) slot
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s) (Y slot.succ) (Y 0) z.val)) =
        I (T q (Function.update (fun j : Fin p => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q))) := by
      change I (T q (fun j => L (Function.update (fun j : Fin p => Y j.succ z.val) slot
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s) (Y slot.succ) (Y 0) z.val) j))) = _
      apply congrArg I
      apply congrArg (T q)
      funext j
      by_cases hj : j = slot
      · subst j
        simp only [Function.update_self]
        change mfderiv (𝓡 4) (𝓡 4) f z.val
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
            (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X slot.succ))
            (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (X 0)) z.val) = _
        exact actualTranslatedNormal_leviCivita_mpullback S hS side anchor c hc q₀ s z hend ht
          (X 0) (X slot.succ) (hXs 0 q) (hXs slot.succ q)
      · simp only [Function.update_of_ne hj]
        exact actualTranslatedNormal_mpullback_apply S hS side anchor c hc q₀ s z hend ht (X j.succ)
    have hn := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT X q (fun j => (hXs j q).mdifferentiableAt (by simp))
    rw [nativeCovariantStep_eq_action] at hn
    change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (fun j => X j q) = S.nativeAdjoint.val (fun q => T q (fun j => X j.succ q)) q (X 0 q) -
        ∑ slot : Fin p, T q (Function.update (fun j => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q)) at hn
    have hargs : (fun j => X j q) = (fun j => L (e j)) := funext hXvalue
    rw [hargs,hXvalue 0] at hn
    change actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) a z.val (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
        I (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
          (fun j => L (e j)))
    rw [hmodel,hn,map_sub,map_sum]
    simp only [hy] at hdirection ⊢
    rw [hdirection]
    congr 1
    apply Finset.sum_congr rfl
    intro slot hs
    simpa only [hy] using hcorr slot
  exact congrArg (fun A => A v) hmaps

#print axioms actualParameterTangent_contMDiffAt
#print axioms actualTranslatedNormalTensor_contDiffAt
#print axioms actualTranslatedNormal_covariant_contraction
#print axioms actualTranslatedNormalTensor_covariant_eq

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet
end
