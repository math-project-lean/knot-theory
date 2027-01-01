import KnotHolonomy.ContractRevision20261030.ActualOrdinaryDualScalarL2
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
import KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing
import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetZeroOrder

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same genuine scalar/SD target is read in the ordinary dual four-row
coordinates. The original target itself supplies the alternating and
self-dual representative; the coefficient basis is used with its actual
coordinates, without an orthonormality assertion. The density and the
weight-adjoint term are added by the actual compact-test caller.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointPairingReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorTraceLast NativeMetricVolume
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryIntrinsicPairing ActualOrdinaryFourRowReadout ActualNormalIntrinsicReadout
open ActualCanonicalChartLinear ActualOrdinaryChartCoefficients
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualGenuineTargetSelfDualL2
open ActualNativeCoefficientInner ActualNativeSelfDualPairing ActualCanonicalH0PhysicalReadout
open ActualOrdinaryTargetDualRows ActualOrdinaryDualScalarL2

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

def actualH0OrdinaryDualField
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (z : Model 4) : AdjointModel :=
  ∑ out : Fin ASDDomains.coefficientDimension,
    actualH0OrdinaryDualScalar S hS q z0 v0 v2 r out z • ASDDomains.coefficientBasis out

theorem actualH0OrdinaryDualField_repr
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    ASDDomains.coefficientBasis.repr (actualH0OrdinaryDualField S hS q z0 v0 v2 r z) out =
      actualH0OrdinaryDualScalar S hS q z0 v0 v2 r out z := by
  simp only [actualH0OrdinaryDualField,map_sum,map_smul,Module.Basis.repr_self,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
  simp

include hS in
theorem actualH0OrdinaryDualField_locallyL2
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    MemLp (actualH0OrdinaryDualField S hS q z0 v0 v2 r) 2 (volume.restrict P) := by
  apply memLp_finsetSum
  intro out _
  exact (ContinuousLinearMap.toSpanSingleton ℝ (ASDDomains.coefficientBasis out)).comp_memLp'
    (actualH0OrdinaryDualScalar_locallyL2 S hS q z0 hz0 v0 v2 r out P hP hPU)

def actualOrdinaryTargetDualField
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S) : Fin 4 → Model 4 → AdjointModel :=
  actualH0OrdinaryDualField S hS q z0 (actualLowerTargetScalarH0 S y)
    (actualLowerTargetTwoH0 S y)

/-- This is literally the original E21 scalar plus SD physical pairing.
The separate name keeps the ordinary caller independent of normal charts. -/
def actualOrdinaryTensorTargetPhysicalPairing
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S)
    (x : ASDGeometry.Complement S.completion) : ℝ :=
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorTraceLast S.metricData.metric T) x) (y.val.ofLp.1 x) +
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) x) (y.val.ofLp.2 x)

/-- The original rank-one coefficient pairing in the actual chart Gram.
No tail frame or smoothness of either physical tensor is used. -/
theorem actualNativeOneTensorCoefficient_inner_ordinary
    (q : ASDGeometry.Complement S.completion) (A B : CovariantTensor S.bundle 1)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A
      ((extChartAt (𝓡 4) q).symm z))
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B
        ((extChartAt (𝓡 4) q).symm z)) =
      ∑ i : Fin 4, ∑ j : Fin 4, (chartMetric S.metricData.metric q z)⁻¹ i j *
        inner ℝ (ordinaryTensorCoefficient S q A (fun _ => i) z)
          (ordinaryTensorCoefficient S q B (fun _ => j) z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualNativeCoefficient_metric_inner,
    actualMetricFrame_tensor_pairing_in_basis S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) (actualFixedChartTangentBasis q z hz.1),
    actualFixedChartTangentBasis_gram]
  simp only [ActualNormalIntrinsicDivergencePairing.actualSum_finOne,
    Fin.prod_univ_one,actualFixedChartTangentBasis_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [ordinaryTensorCoefficient_isometry S q A (fun _ => i) z hz,
    ordinaryTensorCoefficient_isometry S q B (fun _ => j) z hz,
    LinearIsometryEquiv.inner_map_map]

include hS in
theorem actualTensorTargetPhysicalPairing_ordinary_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      ∀ hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q,
        actualOrdinaryTensorTargetPhysicalPairing S T y ((extChartAt (𝓡 4) q).symm z) =
          ∑ r : Fin 4, inner ℝ
            (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
              (fun i j => ordinaryTensorCoefficient S q T ![i,j] z) r)
            (actualOrdinaryTargetDualField S hS q z0 y r z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let v0 := actualLowerTargetScalarH0 S y
  let v2 := actualLowerTargetTwoH0 S y
  let A : CovariantTensor S.bundle 0 := actualCanonicalTensor S hS 0 0 0 v0
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  have hAcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A = y.val.ofLp.1 :=
    (actualLowerTarget_canonical_zero_coefficients S hS y).1
  have hFphys : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun x => (F x).toContinuousMultilinearMap) := by
    filter_upwards [hFcoef] with x hx
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => (F x).toContinuousMultilinearMap) x = (1 : ℝ) • v2.val 0 x
    rw [(actualLowerTargetH0_zeroJets S y).2,one_smul]
    exact hx
  have hrows := actualH0OrdinaryDualScalar_physical_ae S hS q z0 hz0 v0 v2 A F
    (actualCanonicalH0_physical S hS 0 v0) hFphys
  have hcoef := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp hFcoef q
  filter_upwards [hrows,hcoef] with z hzrows hzcoef
  intro hz
  let x := (extChartAt (𝓡 4) q).symm z
  have hV (r : Fin 4) : actualOrdinaryTargetDualField S hS q z0 y r z =
      actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz (A x Fin.elim0) (F x) r := by
    apply ASDDomains.coefficientBasis.repr.injective
    ext out
    exact (actualH0OrdinaryDualField_repr S hS q z0 v0 v2 r out z).trans
      (hzrows hz r out)
  unfold actualOrdinaryTensorTargetPhysicalPairing
  rw [←congrFun hAcoef x,←hzcoef hz,
    actualNativeTargetPairing_eq_metric S T A F x (hF x)]
  have hp := actualOrdinaryTargetDualCoordinates_jet_pairing S q z0 hz0 z hz T
    (A x Fin.elim0) (F x) (hF x)
  dsimp only at hp
  have hempty : A x ![] = A x Fin.elim0 := congrArg (A x) (Subsingleton.elim _ _)
  rw [hempty]
  refine hp.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  rw [hV]

#print axioms actualH0OrdinaryDualField_repr
#print axioms actualH0OrdinaryDualField_locallyL2
#print axioms actualNativeOneTensorCoefficient_inner_ordinary
#print axioms actualTensorTargetPhysicalPairing_ordinary_ae
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointPairingReadout
end
