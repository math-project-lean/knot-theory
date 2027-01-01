import KnotHolonomy.ContractRevision20261030.ActualReferencePairUnweightedSource
import KnotHolonomy.ContractRevision20261030.ActualH0OrdinaryReadoutPhysical
import KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreWeak

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The literal ordinary compact-test equation passes from the original
smooth m-core to its closed value/output pair. Each side is continuous
on that same pair space because all readouts are bounded original H0
maps. Thus no weak equation or H1 regularity of a pair limit is assumed.
The original lower coefficients, weight term, trace sign, and self-dual
normalization are retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification
open ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualReferencePairClosure
open ActualReferencePairCoreReadout ActualReferencePairUnweightedSource
open ActualH0OrdinaryReadouts ActualH0OrdinaryReadoutPhysical
open ActualOrdinarySmoothCoreWeak FiniteLocalSmoothFormalTranspose

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualReferencePairOrdinaryValue
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualH0OrdinaryFrozenValue S hS q z0 (actualReferencePairValue S D0 x) j out

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairOrdinarySource
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualH0OrdinarySourceRows S hS q z0
    (actualReferencePairScalarSourceMap S hS hphi D0 x)
    (actualReferencePairTwoSourceMap S hS hphi D0 x) r out

theorem actualReferencePairOrdinaryValue_locallyL2
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualReferencePairOrdinaryValue S hS D0 q z0 x j out) :=
  actualH0OrdinaryFrozenValue_locallyL2 S hS q z0 _ j out

theorem actualReferencePairOrdinarySource_locallyL2
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out) :=
  actualH0OrdinarySourceRows_locallyL2 S hS q z0 _ _ r out

theorem actualReferencePairOrdinary_compact_test
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (r : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (x : actualReferencePairSpace S D0) :
    (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2 z *
        finiteFormalTranspose
          (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
          (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out z*psi z := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let P := tsupport psi
  let tau := fun i : Fin 4 × Fin coefficientDimension =>
    finiteFormalTranspose (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
      (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
      psi (EuclideanSpace.basisFun (Fin 4) ℝ)
  have htau (i : Fin 4 × Fin coefficientDimension) : ContinuousOn (tau i) P :=
    (finiteFormalTranspose_continuousOn U
      (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
      _ (fun d => actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d)
      _ psi (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn
      hpsi _).mono hps
  have htz (i : Fin 4 × Fin coefficientDimension) (z : Model 4) (hz : z ∉ P) : tau i z = 0 :=
    finiteFormalTranspose_zero_off_testSupport _ _ psi _ z hz
  have hI (y : actualReferencePairSpace S D0) (i : Fin 4 × Fin coefficientDimension) :
      Integrable (fun z => actualReferencePairOrdinaryValue S hS D0 q z0 y i.1 i.2 z*tau i z) :=
    nativeLocalL2_testPairing_integrable U _
      (actualReferencePairOrdinaryValue_locallyL2 S hS D0 q z0 y i.1 i.2)
      P hpc hps (tau i) (htau i) (htz i)
  have hleft : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualReferencePairOrdinaryValue S hS D0 q z0 y i.1 i.2 z*tau i z) := by
    have he : (fun y : actualReferencePairSpace S D0 =>
        ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
          actualReferencePairOrdinaryValue S hS D0 q z0 y i.1 i.2 z*tau i z) =
      (fun y : actualReferencePairSpace S D0 =>
        ∑ i : Fin 4 × Fin coefficientDimension,
          ∫ z, actualReferencePairOrdinaryValue S hS D0 q z0 y i.1 i.2 z*tau i z) := by
      funext y
      exact integral_finsetSum Finset.univ (fun i _ => hI y i)
    rw [he]
    exact continuous_finset_sum Finset.univ (fun i _ =>
      (actualH0OrdinaryFrozenValue_testPairing_continuous S hS q z0 i.1 i.2
        P hpc hps (tau i) (htau i) (htz i)).comp (actualReferencePairValue S D0).continuous)
  have hright : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, actualReferencePairOrdinarySource S hS hphi D0 q z0 y r out z*psi z) :=
    actualH0OrdinarySourceRows_testPairing_continuous S hS
      (actualReferencePairScalarSourceMap S hS hphi D0)
      (actualReferencePairTwoSourceMap S hS hphi D0) q z0 r out P hpc hps
      psi hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  refine (actualReferencePairCore_dense S D0).induction_on
    (p := fun y => (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualReferencePairOrdinaryValue S hS D0 q z0 y i.1 i.2 z*tau i z) =
        ∫ z, actualReferencePairOrdinarySource S hS hphi D0 q z0 y r out z*psi z)
    x (isClosed_eq hleft hright) ?_
  intro b
  let xb := actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)
  let D := nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val b.val.val b.val.property.1
  have hv := actualH0OrdinaryFrozenValue_physical_ae S hS q z0 _ b.val.val
    (actualReferencePairValue_core_physical S D0 b)
  have hsource := actualReferencePair_unweightedCore_physical S hS hphi D0 hD0 b
  have hs := actualH0OrdinarySourceRows_physical_ae S hS q z0 _ _
    (nativeTensorTraceLast S.metricData.metric D)
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) hsource.1 hsource.2
  calc
    _ = ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualOrdinaryFrozenScalarValue S q z0 b.val.val i.1 i.2 z*tau i z := by
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      by_cases hzU : z ∈ U
      · apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t => t*tau i z) (hz hzU i.1 i.2)
      · have ht (i : Fin 4 × Fin coefficientDimension) : tau i z = 0 :=
          htz i z (fun hp => hzU (hps hp))
        simp only [ht,mul_zero,Finset.sum_const_zero]
    _ = ∫ z, actualOrdinaryScalarSourceRows S q z0
        (nativeTensorTraceLast S.metricData.metric D)
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) r out z*psi z :=
      actualOrdinarySmoothReference_compact_test S q z0 hz0 b.val.val b.val.property.1
        r out psi hpsi hpc hps
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with z hz
      by_cases hzU : z ∈ U
      · exact congrArg (fun t => t*psi z) (hz hzU r out).symm
      · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hzU (hps hp))
        simp only [hp0,mul_zero]

#print axioms actualReferencePairOrdinaryValue_locallyL2
#print axioms actualReferencePairOrdinarySource_locallyL2
#print axioms actualReferencePairOrdinary_compact_test
end KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak
end
