import KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGeometry
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet
import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound

/-!
SOURCE_ONLY. The SAME physical tensor in one fixed original ordinary
chart frame transported by the genuine end map.  All tangent slots use
the actual derivative of that map, and the fiber map uses the original
end-frame isometry followed by the baseline ordinary chart isometry.

No Raw chart is declared translation invariant. Smoothness comes from
the same original SmoothTensor and genuine smooth end maps; it is not a
new final input. This file defines the actual readout needed by the
all-shift ordinary equation and restricted energy callers. It does not
claim the equation, higher jets, or a global high-lift bound yet.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryTensorReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndHilbertAlongMap NativeModelTensorCoefficients NativeModelScalarCoordinates
open NativeRiemannianParameterGram NativeEndTranslationSlabs
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalReference ActualTranslatedNormalFirstJet ActualTranslatedNormalTensorJet
open ActualOrdinaryEndGauge ActualOrdinaryEndGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualTranslatedOrdinaryFiberMap
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z : Model 4) :
    Fiber S.bundle (actualTranslatedOrdinaryBase S side anchor c hc q z) →L[ℝ] AdjointModel :=
  (actualOrdinaryEndGauge S side q z).comp
    (actualPhysicalEndHilbertFrame S side (actualTranslatedOrdinaryBase S side anchor c hc q z)
      (nativePhysicalEndTranslation_mem_end S.completion side anchor c hc
        ((extChartAt (𝓡 4) q).symm z))).toContinuousLinearEquiv.toContinuousLinearMap

theorem actualTranslatedOrdinaryFiberMap_apply
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (A : Fiber S.bundle (actualTranslatedOrdinaryBase S side anchor c hc q z)) :
    actualTranslatedOrdinaryFiberMap S side anchor c hc q z A =
      actualOrdinaryEndGauge S side q z
        (nativeEndHilbertCoefficient S.bundle side (actualTranslatedOrdinaryBase S side anchor c hc q z) A) := by
  change actualOrdinaryEndGauge S side q z (actualPhysicalEndHilbertFrame S side _ _ A) = _
  rw [actualPhysicalEndHilbertFrame_apply]

theorem actualTranslatedOrdinaryFiberMap_norm
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (A : Fiber S.bundle (actualTranslatedOrdinaryBase S side anchor c hc q z)) :
    ‖actualTranslatedOrdinaryFiberMap S side anchor c hc q z A‖ = ‖A‖ := by
  change ‖actualOrdinaryEndGauge S side q z (actualPhysicalEndHilbertFrame S side _ _ A)‖ = _
  rw [actualOrdinaryEndGauge_norm S side q z hz hend,LinearIsometryEquiv.norm_map]

def actualTranslatedOrdinaryTensor {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  (actualTranslatedOrdinaryFiberMap S side anchor c hc q z).compContinuousMultilinearMap
    ((T (actualTranslatedOrdinaryBase S side anchor c hc q z)).compContinuousLinearMap
      (fun _ => actualParameterTangent S.completion
        (actualTranslatedOrdinaryBase S side anchor c hc q) z))

theorem actualTranslatedOrdinaryTensor_apply {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (z : Model 4) (v : Fin p → Model 4) :
    actualTranslatedOrdinaryTensor S side anchor c hc q T z v =
      actualOrdinaryEndGauge S side q z
        (nativeEndHilbertCoefficient S.bundle side (actualTranslatedOrdinaryBase S side anchor c hc q z)
          (T (actualTranslatedOrdinaryBase S side anchor c hc q z)
            (fun j => actualParameterTangent S.completion
              (actualTranslatedOrdinaryBase S side anchor c hc q) z (v j)))) :=
  actualTranslatedOrdinaryFiberMap_apply S side anchor c hc q z _

def actualTranslatedOrdinaryScalar {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4)
    (out : Fin coefficientDimension) : Model 4 → ℝ :=
  nativeModelScalarTensorCoefficient coefficientBasis
    (actualTranslatedOrdinaryTensor S side anchor c hc q T) index out

theorem actualTranslatedOrdinaryTensor_contDiffAt {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side) :
    ContDiffAt ℝ ∞ (actualTranslatedOrdinaryTensor S side anchor c hc q T) z := by
  let f := actualTranslatedOrdinaryBase S side anchor c hc q
  let a := actualTranslatedOrdinaryTensor S side anchor c hc q T
  have hf := actualTranslatedOrdinaryBase_contMDiffAt S side anchor c hc q z hz.1 hend
  have hfe : (f z).val ∈ actualEndOpen S.completion side :=
    nativePhysicalEndTranslation_mem_end S.completion side anchor c hc _
  have hcoeff (index : Fin p → Fin 4) : ContDiffAt ℝ ∞
      (fun y => a y (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) z := by
    have ht := nativeEndTensorCoefficient_along_contMDiffAt S.bundle S.adjoint side T f
      (fun j y => actualParameterTangent S.completion f y
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j))) z hfe hT hf
      (fun j => actualParameterTangent_contMDiffAt S f z
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j)) hf)
    have hg := (actualOrdinaryEndGauge_contDiffAt S side q z hz hend).clm_apply ht.contDiffAt
    apply hg.congr_of_eventuallyEq
    exact Eventually.of_forall fun y => actualTranslatedOrdinaryTensor_apply S side anchor c hc q T y _
  have hrec : ContDiffAt ℝ ∞
      (fun y => actualModelTensorFromCoefficients
        (fun index => a y (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) z := by
    apply ContDiffAt.sum
    intro index _
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model 4) AdjointModel
      (actualModelTensorMonomial index)).contDiff.contDiffAt.comp z (hcoeff index)
  apply hrec.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => (actualModelTensorFromCoefficients_reconstruct (a y)).symm

theorem actualTranslatedOrdinaryScalar_contDiffOn {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4))
    (hU : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    ContDiffOn ℝ ∞ (actualTranslatedOrdinaryScalar S side anchor c hc q T index out) U :=
  nativeModelScalarTensorCoefficient_contDiffOn coefficientBasis U _
    (fun z hz => (actualTranslatedOrdinaryTensor_contDiffAt S side anchor c hc q T hT
      z (hU hz) (hend z hz)).contDiffWithinAt) index out

#print axioms actualTranslatedOrdinaryFiberMap_apply
#print axioms actualTranslatedOrdinaryFiberMap_norm
#print axioms actualTranslatedOrdinaryTensor_apply
#print axioms actualTranslatedOrdinaryTensor_contDiffAt
#print axioms actualTranslatedOrdinaryScalar_contDiffOn
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryTensorReadout
end
