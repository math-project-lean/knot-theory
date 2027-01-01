import KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows
import KnotHolonomy.ContractRevision20261030.ActualNormalTensorOutputRows
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTensorOutputRows

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The SAME admitted Regular weight gives smooth local logarithmic rows,
including the full normal cover. The actual normal logarithm is selected
from the original positive full-source witness, for arbitrary original
reducible/delta. No tail, constant-profile, or all-True restriction is
added. The operator acts on a value only; it never differentiates the
rough one-form. Its physical identity uses the original nativeLogTensor.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualRegularLogLocalMatrices
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeCanonicalNormalTensor
open NativeNormalCoverScalarGradient NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombCoefficients ActualNormalPhysicalFourRowDictionary
open ActualNormalLowerCoefficientOperators ActualNormalFrozenScalarUnits
open ActualNormalCoulombValueL2 ActualOrdinaryLowerRows ActualOrdinaryFourRowReadout
open ActualOrdinaryChartCoefficients ActualOrdinaryPhysicalFourRows ActualOrdinaryIntrinsicPairing
open ActualOrdinaryMaximalL2 ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261030
open ActualNormalTensorOutputRows ActualOrdinaryTensorOutputRows

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
local instance modelTensorOperatorNormedAddCommGroup :
    NormedAddCommGroup ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedAddCommGroup
local instance modelTensorOperatorNormedSpace :
    NormedSpace ℝ ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedSpace

def actualRegularLocalCoverLog (s : Completion.Surface disk) : Model 4 → ℝ :=
  (actualRegularWeight_log_orbifoldScalar S hphi s).choose

theorem actualRegularLocalCoverLog_contDiffOn (s : Completion.Surface disk) :
    ContDiffOn ℝ ∞ (actualRegularLocalCoverLog S hphi s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (actualRegularWeight_log_orbifoldScalar S hphi s).choose_spec.1

theorem actualRegularLocalCoverLog_fderiv
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v =
      mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact actualCover_scalarExtension_fderiv S.bundle (S.atlas.charts s)
    (fun q => Real.log (phi q)) (actualRegularLocalCoverLog S hphi s)
    (actualRegularWeight_log_orbifoldScalar S hphi s).choose_spec.2.1 z v
    ((actualRegularWeight_log_contMDiff S hphi).contMDiffAt.mdifferentiableAt (by simp))

def actualRegularLocalChartLog (q : ASDGeometry.Complement S.completion) : Model 4 → ℝ :=
  fun z => Real.log (phi ((extChartAt (𝓡 4) q).symm z))

include hphi in
theorem actualRegularLocalChartLog_contDiffOn (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (actualRegularLocalChartLog S (phi := phi) q)
      (extChartAt (𝓡 4) q).target := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro z hz
  have hh := nativeScalar_chart_pullback_contDiffAt q ((extChartAt (𝓡 4) q).symm z)
    ((extChartAt (𝓡 4) q).map_target hz) (fun x => Real.log (phi x))
    (actualRegularWeight_log_contMDiff S hphi _)
  rw [(extChartAt (𝓡 4) q).right_inv hz] at hh
  exact hh.contDiffWithinAt

include hphi in
theorem actualRegularLocalChartLog_fderiv
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) (i : Fin 4) :
    fderiv ℝ (actualRegularLocalChartLog S (phi := phi) q) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      mvfderiv (𝓡 4) (fun x => Real.log (phi x)) ((extChartAt (𝓡 4) q).symm z)
        (chartFrame q z i) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeScalarChartDerivative q z hz (fun x => Real.log (phi x))
    ((actualRegularWeight_log_contMDiff S hphi).contMDiffAt.mdifferentiableAt (by simp)) i

/-- The logarithmic row is a bounded linear readout of the SAME local
one-form value. The normal frame is frozen at z0. -/
def actualNormalLogRowOperator (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (z : Model 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] AdjointModel :=
  actualCoulombTargetSign r • normalFourJetReadout S s z0 z
    (fun i j => fderiv ℝ (actualRegularLocalCoverLog S hphi s) z (normalFrozenCoverFrame S s z0 i) •
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => normalFrozenCoverFrame S s z0 j)) r

theorem actualNormalLogRowOperator_apply
    (s : Completion.Surface disk) (z0 z : Model 4) (r : Fin 4)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :
    actualNormalLogRowOperator S hphi s z0 r z T =
      actualCoulombTargetSign r • normalFourJetReadout S s z0 z
        (fun i j => fderiv ℝ (actualRegularLocalCoverLog S hphi s) z
          (normalFrozenCoverFrame S s z0 i) • T (fun _ => normalFrozenCoverFrame S s z0 j)) r := by
  unfold actualNormalLogRowOperator
  rw [ContinuousLinearMap.smul_apply,normalFourJetReadout_clm_apply]
  rfl

theorem actualNormalLogRowOperator_contDiffOn (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalLogRowOperator S hphi s z0 r)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have hd := (actualRegularLocalCoverLog_contDiffOn S hphi s).fderiv_of_isOpen (m := (∞ : ℕ∞ω))
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart) (by simp)
  exact ContDiffOn.const_smul (actualCoulombTargetSign r)
    (normalFourJetReadout_contDiffOn S hS s z0 _
      (fun i j => (hd.clm_apply contDiffOn_const).smul contDiffOn_const) r)

def actualNormalLogScalarMatrix (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (actualNormalLogRowOperator S hphi s z0 r z
    (actualNormalFrozenOneUnit S s z0 j input)) out

theorem actualNormalLogScalarMatrix_contDiffOn (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualNormalLogScalarMatrix S hphi s z0 r out j input)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((actualNormalLogRowOperator_contDiffOn S hphi hS s z0 r).clm_apply contDiffOn_const)

theorem actualNormalLogScalarMatrix_expansion
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) (z : Model 4) :
    ASDDomains.coefficientBasis.repr (actualNormalLogRowOperator S hphi s z0 r z (T z)) out =
      ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
        actualNormalLogScalarMatrix S hphi s z0 r out i.1 i.2 z *
          actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T z := by
  let L := (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
    (actualNormalLogRowOperator S hphi s z0 r z)
  change L (T z) = _
  conv_lhs => rw [actualNormalTensor_frozen_expansion S s z0 hz0 (T z)]
  simp only [map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact mul_comm _ _

/-- Only physical off-axis points enter the pointwise identification.
The operator itself is smooth on the whole normal cover. -/
theorem actualNormalLogTensor_slot
    (s : Completion.Surface disk) (b : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v w : Model 4) :
    nativeNormalTensorPullback S s (nativeLogTensor S.bundle phi b) z.val ![v,w] =
      fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v •
        nativeNormalTensorPullback S s b z.val (fun _ => w) := by
  rw [nativeNormalTensorPullback_offAxis S s _ z,nativeNormalTensorPullback_offAxis S s _ z]
  have htwo : (fun i : Fin 2 => coverTangent nu (S.atlas.charts s).chart z (![v,w] i)) =
      ![coverTangent nu (S.atlas.charts s).chart z v,coverTangent nu (S.atlas.charts s).chart z w] := by
    funext i
    fin_cases i <;> rfl
  have hone : (fun _ : Fin 1 => coverTangent nu (S.atlas.charts s).chart z w) =
      ![coverTangent nu (S.atlas.charts s).chart z w] := by
    funext i
    fin_cases i
    rfl
  rw [htwo,hone,nativeLogTensor_apply,map_smul,actualRegularLocalCoverLog_fderiv]

theorem actualNormalLogRowOperator_physical (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (b : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    ActualNormalFourSourceL2.actualNormalTensorSourceRows S s z0
      (nativeNormalTensorPullback S s (nativeTensorTraceLast S.metricData.metric (nativeLogTensor S.bundle phi b)))
      (nativeNormalTensorPullback S s (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeLogTensor S.bundle phi b))) r z.val =
      actualNormalLogRowOperator S hphi s z0 r z.val (nativeNormalTensorPullback S s b z.val) := by
  rw [actualNormalTensorOutput_fourRows S hS s z0 hz0,
    actualNormalLogRowOperator_apply]
  apply congrArg (fun A : Fin 4 → Fin 4 → AdjointModel =>
    actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val A r)
  funext i j
  exact actualNormalLogTensor_slot S hphi s b z
    (normalFrozenCoverFrame S s z0 i) (normalFrozenCoverFrame S s z0 j)

def actualOrdinaryLogRowLinear (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (r : Fin 4) : (Fin 4 → AdjointModel) →ₗ[ℝ] AdjointModel :=
  (ordinaryFourJetReadoutLinear S.completion S.metricData.metric q z0 z r).comp
    (LinearMap.pi (fun a => LinearMap.pi (fun b =>
      fderiv ℝ (actualRegularLocalChartLog S (phi := phi) q) z
        (EuclideanSpace.basisFun (Fin 4) ℝ a) • LinearMap.proj b)))

theorem actualOrdinaryLogRowLinear_apply
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) (r : Fin 4)
    (v : Fin 4 → AdjointModel) :
    actualOrdinaryLogRowLinear S (phi := phi) q z0 z r v =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => fderiv ℝ (actualRegularLocalChartLog S (phi := phi) q) z
          (EuclideanSpace.basisFun (Fin 4) ℝ a) • v b) r := rfl

def actualOrdinaryLogScalarMatrix (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (j : Fin 4)
    (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (actualOrdinaryLogRowLinear S (phi := phi) q z0 z r
    (actualOrdinaryFrozenArrayUnit S q z0 j input)) out

include hphi in
theorem actualOrdinaryLogScalarMatrix_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualOrdinaryLogScalarMatrix S (phi := phi) q z0 r out j input)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  have hd := (actualRegularLocalChartLog_contDiffOn S hphi q).fderiv_of_isOpen (m := (∞ : ℕ∞ω))
    (isOpen_extChartAt_target q) (by simp)
  let v := actualOrdinaryFrozenArrayUnit S q z0 j input
  have hv : ContDiffOn ℝ ∞ (fun z => actualOrdinaryLogRowLinear S (phi := phi) q z0 z r v)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
    simp only [actualOrdinaryLogRowLinear_apply]
    apply ordinaryFourJetReadout_contDiffOn S.completion S.metricData.metric q z0 _ (fun _ hz => hz.1)
    intro a b
    exact ((hd.clm_apply contDiffOn_const).mono (fun _ hz => hz.1)).smul contDiffOn_const
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn hv

theorem actualOrdinaryLogScalarMatrix_expansion
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) (v : Fin 4 → AdjointModel) :
    ASDDomains.coefficientBasis.repr (actualOrdinaryLogRowLinear S (phi := phi) q z0 z r v) out =
      ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
        actualOrdinaryLogScalarMatrix S (phi := phi) q z0 r out i.1 i.2 z *
          ASDDomains.coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v i.1) i.2 := by
  let L := (ASDDomains.coefficientBasis.coord out).comp
    (actualOrdinaryLogRowLinear S (phi := phi) q z0 z r)
  change L v = _
  conv_lhs => rw [actualOrdinaryArray_frozen_expansion S q z0 hz0 v]
  simp only [map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact mul_comm _ _

include hphi in
theorem actualOrdinaryLogTensor_coefficient
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (b : CovariantTensor S.bundle 1) (a c : Fin 4) :
    ordinaryTensorCoefficient S q (nativeLogTensor S.bundle phi b) ![a,c] z =
      fderiv ℝ (actualRegularLocalChartLog S (phi := phi) q) z
        (EuclideanSpace.basisFun (Fin 4) ℝ a) •
          ordinaryTensorCoefficient S q b (fun _ => c) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [ordinaryTensorCoefficient_two_isometry S q z hz,nativeLogTensor_apply,map_smul,
    actualRegularLocalChartLog_fderiv S hphi q z hz.1]
  rw [ordinaryTensorCoefficient_isometry S q b (fun _ => c) z hz]
  have hone : (fun _ : Fin 1 => chartFrame q z c) = ![chartFrame q z c] := by
    funext i
    fin_cases i
    rfl
  rw [hone]

include hphi in
theorem actualOrdinaryLogRowLinear_physical
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (b : CovariantTensor S.bundle 1) (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    actualOrdinaryScalarSourceRows S q z0
      (nativeTensorTraceLast S.metricData.metric (nativeLogTensor S.bundle phi b))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (nativeLogTensor S.bundle phi b)) r out z =
      ASDDomains.coefficientBasis.repr (actualOrdinaryLogRowLinear S (phi := phi) q z0 z r
        (fun c => ordinaryTensorCoefficient S q b (fun _ => c) z)) out := by
  rw [actualOrdinaryTensorOutput_scalarRows S q z0 z hz,
    actualOrdinaryLogRowLinear_apply]
  simp only [actualOrdinaryLogTensor_coefficient S hphi q z hz b]

#print axioms actualRegularLocalCoverLog_contDiffOn
#print axioms actualRegularLocalCoverLog_fderiv
#print axioms actualRegularLocalChartLog_contDiffOn
#print axioms actualRegularLocalChartLog_fderiv
#print axioms actualNormalLogRowOperator_apply
#print axioms actualNormalLogRowOperator_contDiffOn
#print axioms actualNormalLogScalarMatrix_contDiffOn
#print axioms actualNormalLogScalarMatrix_expansion
#print axioms actualNormalLogTensor_slot
#print axioms actualNormalLogRowOperator_physical
#print axioms actualOrdinaryLogRowLinear_apply
#print axioms actualOrdinaryLogScalarMatrix_contDiffOn
#print axioms actualOrdinaryLogScalarMatrix_expansion
#print axioms actualOrdinaryLogTensor_coefficient
#print axioms actualOrdinaryLogRowLinear_physical
end KnotHolonomy.ContractRevision20261030.ActualRegularLogLocalMatrices
end
