import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointPairingReadout
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointCoordinateTests
import KnotHolonomy.ContractRevision20261030.ActualReferenceLogAdjointSource
import KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual ordinary transpose values and sources are locally L2 because
the genuine target and its derived W0-adjoint source are original H0
elements. The physical chart density, reference connection, Levi-Civita
terms, and the exact original logarithmic multiplier all remain present.
No rough derivative or weak PDE is requested as an extra assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointScalarData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen
open ActualOrdinaryRankTwoIntegration ActualOrdinaryLowerRows ActualNormalLowerL2
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualOrdinaryDualScalarL2
open ActualOrdinaryAdjointPairingReadout ActualOrdinaryAdjointCoordinateTests
open ActualReferenceLogAdjointSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

def actualOrdinaryH0OneComponent
    (q : ASDGeometry.Complement S.completion) (v : OriginalTensorSobolevModule S 1 0)
    (j : Fin 4) : Model 4 → AdjointModel :=
  ordinaryTensorCoefficient S q (actualCanonicalTensor S hS 1 0 0 v) (fun _ => j)

include hS in
theorem actualOrdinaryH0OneComponent_memLp
    (q : ASDGeometry.Complement S.completion) (v : OriginalTensorSobolevModule S 1 0)
    (j : Fin 4) (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    MemLp (actualOrdinaryH0OneComponent S hS q v j) 2 (volume.restrict P) := by
  have hL2 : MemLp (fun z => ∑ out : Fin ASDDomains.coefficientDimension,
      actualCanonicalChartScalar S hS q 1 0 0 (fun _ => j) out v z •
        ASDDomains.coefficientBasis out) 2 (volume.restrict P) := by
    apply memLp_finsetSum
    intro out _
    exact (ContinuousLinearMap.toSpanSingleton ℝ (ASDDomains.coefficientBasis out)).comp_memLp'
      (actualCanonicalChartScalar_memLp S hS q 1 0 0 (fun _ => j) out P hP hPU v)
  refine (memLp_congr_ae ?_).mp hL2
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  have hc (out : Fin ASDDomains.coefficientDimension) :
      ASDDomains.coefficientBasis.repr (actualOrdinaryH0OneComponent S hS q v j z) out =
        actualCanonicalChartScalar S hS q 1 0 0 (fun _ => j) out v z :=
    ordinaryTensorCoefficient_repr S q (actualCanonicalTensor S hS 1 0 0 v)
      (fun _ => j) out z (hPU hz)
  simp_rw [←hc]
  exact ASDDomains.coefficientBasis.sum_repr _

def actualOrdinaryOneModelPairing
    (q : ASDGeometry.Complement S.completion)
    (A B : Fin 4 → AdjointModel) (z : Model 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (chartMetric S.metricData.metric q z)⁻¹ i j *
    inner ℝ (A i) (B j)

def actualReferenceOrdinaryAdjointValue
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension)
    (r : Fin 4) (z : Model 4) : ℝ :=
  ordinaryVolumeDensity S.metricData.metric q z *
    actualH0OrdinaryDualScalar S hS q z0 (actualLowerTargetScalarH0 S y)
      (actualLowerTargetTwoH0 S y) r out z

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferenceOrdinaryAdjointSource
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension)
    (j : Fin 4) (z : Model 4) : ℝ :=
  let E := fun b => actualOrdinaryRieszOneUnit S q z0 j out
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
  ordinaryVolumeDensity S.metricData.metric q z *
    ((∑ r : Fin 4, inner ℝ (actualOrdinaryLowerRowLinear S q z0 z r E)
      (actualOrdinaryTargetDualField S hS q z0 y r z)) +
    actualOrdinaryOneModelPairing S q E
      (fun b => actualOrdinaryH0OneComponent S hS q
        (actualReferenceLogAdjointSourceMap S hS hphi y) b z) z)

include hS hphi in
theorem actualReferenceOrdinaryAdjoint_value_source_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (y : actualAuxiliaryTarget S) (out : Fin ASDDomains.coefficientDimension) :
    (∀ r, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualReferenceOrdinaryAdjointValue S hS q z0 y out r)) ∧
    ∀ j, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualReferenceOrdinaryAdjointSource S hS hphi q z0 y out j) := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  have hd : ContinuousOn (ordinaryVolumeDensity S.metricData.metric q) U :=
    (ordinaryVolumeDensity_contDiffOn S.metricData.metric q).continuousOn.mono
      (fun _ hz => hz.1)
  constructor
  · intro r
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hd
    exact actualH0OrdinaryDualScalar_locallyL2 S hS q z0 hz0
      (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) r out
  · intro j
    let E := fun b => actualOrdinaryRieszOneUnit S q z0 j out
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hd
    intro P hP hPU
    apply MemLp.add
    · apply memLp_finsetSum
      intro r _
      apply actualCompactContinuous_clm_memLp P hP
        (fun z => innerSL ℝ (actualOrdinaryLowerRowLinear S q z0 z r E))
        (actualOrdinaryTargetDualField S hS q z0 y r)
      · exact (innerSL ℝ).continuous.comp_continuousOn
          ((actualOrdinaryLowerConstant_contDiffOn S q z0 r E).continuousOn.mono hPU)
      · exact actualH0OrdinaryDualField_locallyL2 S hS q z0 hz0
          (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) r P hP hPU
    · apply memLp_finsetSum
      intro a _
      apply memLp_finsetSum
      intro b _
      apply nativeCompactContinuous_mul_memLp P hP _ _
      · exact (innerSL ℝ (E a)).comp_memLp'
          (actualOrdinaryH0OneComponent_memLp S hS q
            (actualReferenceLogAdjointSourceMap S hS hphi y) b P hP hPU)
      · exact (nativeInverseChartMetricCoefficient_contDiffOn S.metricData.metric q a b).continuousOn.mono
          (fun z hz => (hPU hz).1)

#print axioms actualOrdinaryH0OneComponent_memLp
#print axioms actualReferenceOrdinaryAdjoint_value_source_locallyL2
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointScalarData
end
