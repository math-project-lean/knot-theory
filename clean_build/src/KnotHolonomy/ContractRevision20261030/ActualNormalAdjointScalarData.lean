import KnotHolonomy.ContractRevision20261030.ActualNormalAdjointCoordinateTests
import KnotHolonomy.ContractRevision20261030.ActualNormalAdjointPairingReadout
import KnotHolonomy.ContractRevision20261030.ActualReferenceLogAdjointSource
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The scalar values and sources for the actual transpose equation contain
the original full normal density, all reference/LC lower terms, and the
derived original logarithmic H0 adjoint source. Local L2 is supplied by
the original target and the same bounded W0 adjoint map. No derivative
of the target, rough PDE, or extra H1 assumption is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAdjointScalarData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualNormalRowTestModels ActualNormalLowerCoefficientOperators ActualNormalLowerL2
open ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualNormalDualRowsL2
open ActualNormalAdjointCoordinateTests ActualNormalAdjointPairingReadout ActualReferenceLogAdjointSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalOneModelPairing (s : Completion.Surface disk)
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (nativeNormalCoverGram S s z)⁻¹ i j *
    inner ℝ (A (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
      (B (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j))

def actualNormalAdjointScalarValue
    (s : Completion.Surface disk) (V : Fin 4 → Model 4 → AdjointModel)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) : ℝ :=
  actualNormalFullDensity S s z * ASDDomains.coefficientBasis.repr (V r z) out

def actualNormalAdjointScalarSource
    (s : Completion.Surface disk) (z0 : Model 4)
    (V : Fin 4 → Model 4 → AdjointModel)
    (G : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) (z : Model 4) : ℝ :=
  let E := actualNormalRieszOneUnit S s z0 j out
  actualNormalFullDensity S s z *
    ((∑ r : Fin 4, inner ℝ (actualNormalOneFormLowerOperator S hS s z0 r z E) (V r z)) +
      actualNormalOneModelPairing S s E (G z) z)

include hS in
theorem actualNormalAdjointScalarData_locallyL2
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (V : Fin 4 → Model 4 → AdjointModel)
    (G : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hV : ∀ r P, IsCompact P → P ⊆ U → MemLp (V r) 2 (volume.restrict P))
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P))
    (out : Fin ASDDomains.coefficientDimension) :
    (∀ r, LocallyL2 U (actualNormalAdjointScalarValue S s V out r)) ∧
      ∀ j, LocallyL2 U (actualNormalAdjointScalarSource S hS s z0 V G out j) := by
  have hd : ContinuousOn (actualNormalFullDensity S s) U :=
    (actualNormalFullDensity_contDiff S hS s).continuous.continuousOn
  constructor
  · intro r
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hd
    intro P hP hPU
    exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
      (hV r P hP hPU)
  · intro j
    let E := actualNormalRieszOneUnit S s z0 j out
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hd
    intro P hP hPU
    apply MemLp.add
    · apply memLp_finsetSum
      intro r _
      apply actualCompactContinuous_clm_memLp P hP
        (fun z => innerSL ℝ (actualNormalOneFormLowerOperator S hS s z0 r z E))
        (V r) ?_ (hV r P hP hPU)
      exact (innerSL ℝ).continuous.comp_continuousOn
        (((actualNormalOneFormLowerOperator_contDiffOn S hS s z0 r).continuousOn.mono
          (hPU.trans hUc)).clm_apply continuousOn_const)
    · apply memLp_finsetSum
      intro a _
      apply memLp_finsetSum
      intro b _
      apply nativeCompactContinuous_mul_memLp P hP _ _ ?_ ?_
      · exact (innerSL ℝ (E (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ a))).comp_memLp'
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
            (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).comp_memLp' (hG P hP hPU))
      · exact (actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) a b).continuous.continuousOn

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferenceNormalAdjointValue
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) : Model 4 → ℝ :=
  actualNormalAdjointScalarValue S s (actualNormalTargetDualField S hS s z0 y) out r

def actualReferenceNormalAdjointSource
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) : Model 4 → ℝ :=
  actualNormalAdjointScalarSource S hS s z0 (actualNormalTargetDualField S hS s z0 y)
    (canonicalCoverTensor S hS s 1 0 (actualReferenceLogAdjointSourceMap S hS hphi y) 0) out j

include hS hphi in
/-- Actual supplier: both local L2 families come from the same genuine
target y and its already derived bounded H0 logarithmic adjoint source. -/
theorem actualReferenceNormalAdjoint_value_source_locallyL2
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension) :
    (∀ r, LocallyL2 U (actualReferenceNormalAdjointValue S hS s z0 y out r)) ∧
      ∀ j, LocallyL2 U (actualReferenceNormalAdjointSource S hS hphi s z0 y out j) := by
  apply actualNormalAdjointScalarData_locallyL2 S hS s z0 U hUc
  · intro r P hP hPU
    exact actualNormalDualModelRows_compact_memLp S hS s z0 hz0 _ _ P hP (hPU.trans hUc)
      (canonicalCoverTensor_memLp S hS q0 s P hP (hPU.trans hUc) 0 0
        (actualLowerTargetScalarH0 S y) 0)
      (canonicalCoverTensor_memLp S hS q0 s P hP (hPU.trans hUc) 2 0
        (actualLowerTargetTwoH0 S y) 0) r
  · intro P hP hPU
    exact canonicalCoverTensor_memLp S hS q0 s P hP (hPU.trans hUc) 1 0
      (actualReferenceLogAdjointSourceMap S hS hphi y) 0

#print axioms actualNormalAdjointScalarData_locallyL2
#print axioms actualReferenceNormalAdjoint_value_source_locallyL2
end KnotHolonomy.ContractRevision20261030.ActualNormalAdjointScalarData
end
