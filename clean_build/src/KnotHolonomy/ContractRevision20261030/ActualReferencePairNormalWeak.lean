import KnotHolonomy.ContractRevision20261030.ActualReferencePairUnweightedSource
import KnotHolonomy.ContractRevision20261030.ActualH0NormalReadouts
import KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreWeak

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original m-core normal equation passes to its closed value/output
pair through bounded H0 readouts. The actual compact test is supported
off the axis, while both value and source are locally L2 on the full
normal cover. The lower coefficients and the weight subtraction remain
the original ones. No weak equation of a pair limit is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits ActualNormalCoulombValueL2
open ActualNormalFourSourceL2 ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualReferencePairClosure
open ActualReferencePairCoreReadout ActualReferencePairUnweightedSource ActualH0NormalReadouts
open ActualNormalSmoothCoreWeak FiniteLocalSmoothFormalTranspose

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualReferencePairNormalValue
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualH0NormalFrozenValue S hS s z0 (actualReferencePairValue S D0 x) j out

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairNormalSource
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualH0NormalSourceRows S hS s z0
    (actualReferencePairScalarSourceMap S hS hphi D0 x)
    (actualReferencePairTwoSourceMap S hS hphi D0 x) r out

theorem actualReferencePairNormalValue_locallyL2
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualReferencePairNormalValue S hS D0 s z0 x j out) :=
  actualH0NormalFrozenValue_locallyL2 S hS q0 s z0 _ j out

theorem actualReferencePairNormalSource_locallyL2
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (x : actualReferencePairSpace S D0) (r : Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (actualReferencePairNormalSource S hS hphi D0 s z0 x r out) :=
  actualH0NormalSourceRows_locallyL2 S hS q0 s z0 _ _ r out

theorem actualReferencePairNormal_compact_test
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (x : actualReferencePairSpace S D0) :
    (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2 z *
        finiteFormalTranspose
          (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
          (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, actualReferencePairNormalSource S hS hphi D0 s z0 x r out z*psi z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let P := tsupport psi
  have hPU : P ⊆ U := fun z hz => (hps hz).1
  let tau := fun i : Fin 4 × Fin coefficientDimension =>
    finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      psi (EuclideanSpace.basisFun (Fin 4) ℝ)
  have htau (i : Fin 4 × Fin coefficientDimension) : ContinuousOn (tau i) P :=
    (finiteFormalTranspose_continuousOn U hU
      _ (fun d => actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d)
      _ psi (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn
      hpsi _).mono hPU
  have htz (i : Fin 4 × Fin coefficientDimension) (z : Model 4) (hz : z ∉ P) : tau i z = 0 :=
    finiteFormalTranspose_zero_off_testSupport _ _ psi _ z hz
  have hI (y : actualReferencePairSpace S D0) (i : Fin 4 × Fin coefficientDimension) :
      Integrable (fun z => actualReferencePairNormalValue S hS D0 s z0 y i.1 i.2 z*tau i z) :=
    nativeLocalL2_testPairing_integrable U _
      (actualReferencePairNormalValue_locallyL2 S hS D0 q0 s z0 y i.1 i.2)
      P hpc hPU (tau i) (htau i) (htz i)
  have hleft : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualReferencePairNormalValue S hS D0 s z0 y i.1 i.2 z*tau i z) := by
    have he : (fun y : actualReferencePairSpace S D0 =>
        ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
          actualReferencePairNormalValue S hS D0 s z0 y i.1 i.2 z*tau i z) =
      (fun y : actualReferencePairSpace S D0 =>
        ∑ i : Fin 4 × Fin coefficientDimension,
          ∫ z, actualReferencePairNormalValue S hS D0 s z0 y i.1 i.2 z*tau i z) := by
      funext y
      exact integral_finsetSum Finset.univ (fun i _ => hI y i)
    rw [he]
    exact continuous_finset_sum Finset.univ (fun i _ =>
      (actualH0NormalFrozenValue_testPairing_continuous S hS q0 s z0 i.1 i.2
        P hpc hPU (tau i) (htau i) (htz i)).comp (actualReferencePairValue S D0).continuous)
  have hright : Continuous (fun y : actualReferencePairSpace S D0 =>
      ∫ z, actualReferencePairNormalSource S hS hphi D0 s z0 y r out z*psi z) :=
    actualH0NormalSourceRows_testPairing_continuous S hS
      (actualReferencePairScalarSourceMap S hS hphi D0)
      (actualReferencePairTwoSourceMap S hS hphi D0) q0 s z0 r out P hpc hPU
      psi hpsi.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  refine (actualReferencePairCore_dense S D0).induction_on
    (p := fun y => (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualReferencePairNormalValue S hS D0 s z0 y i.1 i.2 z*tau i z) =
        ∫ z, actualReferencePairNormalSource S hS hphi D0 s z0 y r out z*psi z)
    x (isClosed_eq hleft hright) ?_
  intro b
  let D := nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val b.val.val b.val.property.1
  have hv := actualH0NormalFrozenValue_physical_ae S hS q0 s z0 P hpc hPU _ b.val.val
    (actualReferencePairValue_core_physical S D0 b)
  have hsource := actualReferencePair_unweightedCore_physical S hS hphi D0 hD0 b
  have hs := actualH0NormalSourceRows_physical_ae S hS q0 s z0 P hpc hPU _ _
    (nativeTensorTraceLast S.metricData.metric D)
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) hsource.1 hsource.2
  calc
    _ = ∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
        actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (NativeCanonicalNormalTensor.nativeNormalTensorPullback S s b.val.val) z*tau i z := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hpc.isCompact.measurableSet).mp hv] with z hz
      by_cases hzP : z ∈ P
      · apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t => t*tau i z) (hz hzP i.1 i.2)
      · simp only [htz _ z hzP,mul_zero,Finset.sum_const_zero]
    _ = ∫ z, ASDDomains.coefficientBasis.repr
        (actualNormalTensorSourceRows S s z0
          (NativeCanonicalNormalTensor.nativeNormalTensorPullback S s
            (nativeTensorTraceLast S.metricData.metric D))
          (NativeCanonicalNormalTensor.nativeNormalTensorPullback S s
            (nativeTensorSelfDualOutput S.bundle S.metricData.metric D)) r z) out*psi z :=
      actualNormalSmoothReference_compact_test S hS s z0 hz0 b.val.val b.val.property.1
        r out psi hpsi hpc hps
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hpc.isCompact.measurableSet).mp hs] with z hz
      by_cases hzP : z ∈ P
      · exact congrArg (fun t => t*psi z) (hz hzP r out).symm
      · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport hzP
        simp only [hp0,mul_zero]

#print axioms actualReferencePairNormalValue_locallyL2
#print axioms actualReferencePairNormalSource_locallyL2
#print axioms actualReferencePairNormal_compact_test
end KnotHolonomy.ContractRevision20261030.ActualReferencePairNormalWeak
end
