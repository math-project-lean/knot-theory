import KnotHolonomy.ContractRevision20261030.ActualNormalDualRowsL2
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0CoverPhysical
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
import KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing
import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetZeroOrder
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Actual physical pairings are read in the same full normal coordinates.
For the target, the original genuine scalar/SD closure supplies its SD
representative internally; canonical cover values agree with it almost
everywhere. The original coefficient pairing, full ordered two-form
factor, metric and physical tensor are retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAdjointPairingReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeCanonicalNormalTensor
open NativeNormalCoverTangentBasis NativeNormalCoverMetricGram NativeTensorTraceLast
open NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalIntrinsicReadout ActualNormalPhysicalFourRowDictionary ActualNormalCoulombCoefficients
open ActualCanonicalChartLinear ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualGenuineTargetSelfDualL2
open ActualNativeCoefficientInner ActualNativeSelfDualPairing
open ActualNormalTargetDualRows ActualNormalDualRowsL2 ActualCanonicalH0CoverPhysical

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The actual E21 rank-one coefficient inner product in the original
normal inverse Gram coordinates, without an end-tail hypothesis. -/
theorem actualNativeOneTensorCoefficient_inner_normal
    (s : Completion.Surface disk)
    (A B : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A
        (coverPoint nu (S.atlas.charts s).chart z))
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric B
        (coverPoint nu (S.atlas.charts s).chart z)) =
      ∑ i : Fin 4, ∑ j : Fin 4, (nativeNormalCoverGram S s z.val)⁻¹ i j *
        inner ℝ (nativeNormalTensorPullback S s A z.val
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (nativeNormalTensorPullback S s B z.val
            (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualNativeCoefficient_metric_inner,
    actualMetricFrame_tensor_pairing_in_basis S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) (actualAtlasCoverTangentBasis S hS s z),
    actualAtlasCoverTangentBasis_gram]
  simp only [ActualNormalIntrinsicDivergencePairing.actualSum_finOne,
    Fin.prod_univ_one,actualAtlasCoverTangentBasis_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis,
    LinearIsometryEquiv.inner_map_map]

def actualTensorTargetPhysicalPairing
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q)

def actualNormalTargetDualField
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S) :
    Fin 4 → Model 4 → AdjointModel :=
  actualH0NormalDualRows S hS s z0 (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y)

private theorem actualNormalTargetDualField_eq_physical_at
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (A : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (y : actualAuxiliaryTarget S)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hA : canonicalCoverTensor S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 =
      nativeNormalTensorPullback S s A)
    (hF : canonicalCoverTensor S hS s 2 0 (actualLowerTargetTwoH0 S y) 0 z.val =
      nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val)
    (r : Fin 4) :
    actualNormalTargetDualCoordinates S hS s z0 hz0 z
      (A (coverPoint nu (S.atlas.charts s).chart z) Fin.elim0)
      (F (coverPoint nu (S.atlas.charts s).chart z)) r =
      actualNormalTargetDualField S hS s z0 y r z.val := by
  refine (actualNormalDualModelRows_physical S hS s z0 hz0 A F z r).trans ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · change -(nativeNormalTensorPullback S s A z.val Fin.elim0) =
      -(canonicalCoverTensor S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 z.val Fin.elim0)
    exact congrArg
      (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel =>
        -(f Fin.elim0)) (congrFun hA z.val).symm
  · change actualNormalDualTwoOperator S s z0 i z.val
        (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val) =
      actualNormalDualTwoOperator S s z0 i z.val
        (canonicalCoverTensor S hS s 2 0 (actualLowerTargetTwoH0 S y) 0 z.val)
    exact congrArg (actualNormalDualTwoOperator S s z0 i z.val) hF.symm

private theorem actualTensorTargetPhysicalPairing_normal_at
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (A : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z)
      (F (coverPoint nu (S.atlas.charts s).chart z)) =
      F (coverPoint nu (S.atlas.charts s).chart z))
    (hAcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A
      (coverPoint nu (S.atlas.charts s).chart z) =
      y.val.ofLp.1 (coverPoint nu (S.atlas.charts s).chart z))
    (hFcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (F q).toContinuousMultilinearMap)
      (coverPoint nu (S.atlas.charts s).chart z) =
      y.val.ofLp.2 (coverPoint nu (S.atlas.charts s).chart z))
    (hrows : ∀ r : Fin 4, actualNormalTargetDualCoordinates S hS s z0 hz0 z
      (A (coverPoint nu (S.atlas.charts s).chart z) Fin.elim0)
      (F (coverPoint nu (S.atlas.charts s).chart z)) r =
      actualNormalTargetDualField S hS s z0 y r z.val) :
    actualTensorTargetPhysicalPairing S T y (coverPoint nu (S.atlas.charts s).chart z) =
      ∑ r : Fin 4, inner ℝ
        (actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
          (normalFrozenTensorArray S s z0 T z.val) r)
        (actualNormalTargetDualField S hS s z0 y r z.val) := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  unfold actualTensorTargetPhysicalPairing
  rw [←hAcoef,←hFcoef,actualNativeTargetPairing_eq_metric S T A F q hF]
  rw [show (A q) ![] = (A q) Fin.elim0 from congrArg (A q) (Subsingleton.elim _ _)]
  have hpoint := actualNormalTargetDualCoordinates_jet_pairing S hS s z0 hz0 T z
    (A q Fin.elim0) (F q) hF
  dsimp only at hpoint
  refine hpoint.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  rw [hrows]

include hS in
/-- Same genuine target: no pointwise SD or rough regularity premise is
added. The only passage is the original almost-everywhere cover map. -/
theorem actualTensorTargetPhysicalPairing_normal_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S) :
    (fun z => actualTensorTargetPhysicalPairing S T y
      (coverBaseExtension S.bundle (S.atlas.charts s) q0 z)) =ᵐ[volume.restrict P]
    (fun z => ∑ r : Fin 4, inner ℝ
      (actualCoulombTargetSign r • normalFourJetReadout S s z0 z
        (normalFrozenTensorArray S s z0 T z) r)
      (actualNormalTargetDualField S hS s z0 y r z)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let v0 := actualLowerTargetScalarH0 S y
  let v2 := actualLowerTargetTwoH0 S y
  let A : CovariantTensor S.bundle 0 := actualCanonicalTensor S hS 0 0 0 v0
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  have hAcoef : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric A = y.val.ofLp.1 :=
    (actualLowerTarget_canonical_zero_coefficients S hS y).1
  have hFphys : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun q => (F q).toContinuousMultilinearMap) := by
    filter_upwards [hFcoef] with q hq
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => (F x).toContinuousMultilinearMap) q = (1 : ℝ) • v2.val 0 q
    rw [(actualLowerTargetH0_zeroJets S y).2,one_smul]
    exact hq
  have hcoverF := actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU 2 v2
    (fun q => (F q).toContinuousMultilinearMap) hFphys
  have hcoverCoef := nativeNormalCover_ae_compact S hS q0 s P hP hPU _ hFcoef
  filter_upwards [hcoverF,hcoverCoef] with z hzF hzcoef
  obtain ⟨hz,heF⟩ := hzcoef
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hz⟩
  let q := coverPoint nu (S.atlas.charts s).chart zz
  rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 zz]
  exact actualTensorTargetPhysicalPairing_normal_at S hS s z0 hz0 T y zz A F
    (hF q) (congrFun hAcoef q) heF
    (fun r => actualNormalTargetDualField_eq_physical_at S hS s z0 hz0 A F y zz rfl hzF r)

#print axioms actualNativeOneTensorCoefficient_inner_normal
#print axioms actualTensorTargetPhysicalPairing_normal_ae
end KnotHolonomy.ContractRevision20261030.ActualNormalAdjointPairingReadout
end
