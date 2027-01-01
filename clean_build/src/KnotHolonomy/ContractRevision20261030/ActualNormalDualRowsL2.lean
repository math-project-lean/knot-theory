import KnotHolonomy.ContractRevision20261030.ActualNormalFrozenGram
import KnotHolonomy.ContractRevision20261030.ActualNormalTargetDualRows
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion
import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
import KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The dual row coordinates of the genuine scalar/self-dual physical target
are explicit smooth full-normal coefficients times the SAME H0 cover
values. Their local L2 is derived from the original H0 classes. The
physical identity keeps the original inverse Gram matrix and the exact
negative scalar / doubled self-dual normalization.

This file supplies value L2 only. The actual core-annihilator compact
test equation, its density, and the logarithmic adjoint source still
have to be connected by the physical caller.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualNormalDualRowsL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeCanonicalNormalTensor NativeMetricTraceBasis
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261029
open ActualNormalPhysicalFourRowDictionary ActualNormalPhysicalTensorInverse
open ActualCanonicalCoverLinear ActualNormalLowerL2
open KnotHolonomy.ContractRevision20261030
open ActualSelfDualGramRows ActualNormalTargetDualRows ActualNormalFrozenGram

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalDualTwoCoefficient
    (s : Completion.Surface disk) (z0 : Model 4) (i : Fin 3) (j : Fin 4)
    (z : Model 4) : ℝ :=
  (2 / actualNormalFrozenGram S s z0 z 0 0) * normalFrozenTraceMatrix S s z0 z i.succ j

include hS in
theorem actualNormalDualTwoCoefficient_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (i : Fin 3) (j : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalDualTwoCoefficient S s z0 i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact (contDiffOn_const.div (actualNormalFrozenGram_contDiffOn S hS s z0 0 0)
    (fun z _ => (actualNormalFrozenGram_zero_pos S s z0 hz0 z).ne')).mul
      (normalFrozenTraceMatrix_contDiffOn S hS s z0 i.succ j)

def actualNormalDualTwoOperator
    (s : Completion.Surface disk) (z0 : Model 4) (i : Fin 3) (z : Model 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) →L[ℝ] AdjointModel :=
  ∑ j : Fin 4, actualNormalDualTwoCoefficient S s z0 i j z •
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![normalFrozenCoverFrame S s z0 0,normalFrozenCoverFrame S s z0 j]

include hS in
theorem actualNormalDualTwoOperator_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (i : Fin 3) :
    ContDiffOn ℝ ∞ (actualNormalDualTwoOperator S s z0 i)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  letI : IsBoundedSMul ℝ
      ((ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) →L[ℝ]
        AdjointModel) := IsBoundedSMul.of_norm_smul_le (α := ℝ)
          (β := (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) →L[ℝ]
            AdjointModel) (fun c f => ContinuousLinearMap.opNorm_smul_le c f)
  unfold actualNormalDualTwoOperator
  apply ContDiffOn.sum
  intro j _
  exact (actualNormalDualTwoCoefficient_contDiffOn S hS s z0 hz0 i j).smul
    (contDiffOn_const (c := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => Model 4) AdjointModel
      ![normalFrozenCoverFrame S s z0 0,normalFrozenCoverFrame S s z0 j]))

def actualNormalDualModelRows
    (s : Completion.Surface disk) (z0 : Model 4)
    (T0 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (T2 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    Fin 4 → Model 4 → AdjointModel :=
  Fin.cases (fun z => -(T0 z Fin.elim0))
    (fun i z => actualNormalDualTwoOperator S s z0 i z (T2 z))

include hS in
/-- Literal off-axis physical identity for these full-normal formulas.
No self-duality is needed merely to compute the coordinates. -/
theorem actualNormalDualModelRows_physical
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T0 : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    actualNormalTargetDualCoordinates S hS s z0 hz0 z
      (T0 (coverPoint nu (S.atlas.charts s).chart z) Fin.elim0)
      (F (coverPoint nu (S.atlas.charts s).chart z)) r =
    actualNormalDualModelRows S s z0 (nativeNormalTensorPullback S s T0)
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) r z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts s).chart z
  let b := actualNormalFrozenPhysicalBasis S hS s z0 hz0 z
  have hgram := actualNormalFrozenGram_physical S hS s z0 hz0 z
  have ha : S.metricData.metric.tensor q (b 0) (b 0) =
      actualNormalFrozenGram S s z0 z.val 0 0 := by
    simpa only [LinearMap.BilinForm.toMatrix_apply,actualMetricBilinear,
      LinearMap.mk₂_apply,q,b] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hgram
  refine Fin.cases ?_ (fun i => ?_) r
  · simp only [actualNormalTargetDualCoordinates,actualNormalDualModelRows,Fin.cases_zero,
      nativeNormalTensorPullback_offAxis]
    congr 2
    apply congrArg (T0 q)
    funext j
    exact Fin.elim0 j
  · simp only [actualNormalTargetDualCoordinates,Fin.cases_succ,
      actualSelfDualGramRowCoefficient,ha,hgram,actualNormalFrozenGram_inverse S s z0 hz0,
      nativeCoefficientMatrixAction,map_smul,map_sum,Finset.smul_sum,
      actualNormalDualModelRows,actualNormalDualTwoOperator,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousMultilinearMap.apply_apply,
      actualNormalDualTwoCoefficient,mul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    rw [nativeNormalTensorPullback_offAxis S s _ z,nativeTrace_twoTuple_map]
    simp only [actualNormalFrozenPhysicalBasis_apply,b,normalFrozenPhysicalFrame]
    rfl

include hS in
theorem actualNormalDualModelRows_compact_memLp
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T0 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (T2 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (h0 : MemLp T0 2 (volume.restrict P)) (h2 : MemLp T2 2 (volume.restrict P))
    (r : Fin 4) : MemLp (actualNormalDualModelRows S s z0 T0 T2 r) 2 (volume.restrict P) := by
  refine Fin.cases ?_ (fun i => ?_) r
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4) AdjointModel
      Fin.elim0).comp_memLp' h0).neg
  · exact actualCompactContinuous_clm_memLp P hP _ T2
      ((actualNormalDualTwoOperator_contDiffOn S hS s z0 hz0 i).continuousOn.mono hPU) h2

def actualH0NormalDualRows
    (s : Completion.Surface disk) (z0 : Model 4)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0) :
    Fin 4 → Model 4 → AdjointModel :=
  actualNormalDualModelRows S s z0 (canonicalCoverTensor S hS s 0 0 v0 0)
    (canonicalCoverTensor S hS s 2 0 v2 0)

include hS in
/-- Derived local L2 on the whole original normal source, including the
axis. The only field inputs are the original H0 components. -/
theorem actualH0NormalDualRows_locallyL2
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v0 : OriginalTensorSobolevModule S 0 0) (v2 : OriginalTensorSobolevModule S 2 0)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (fun z => ASDDomains.coefficientBasis.repr (actualH0NormalDualRows S hS s z0 v0 v2 r z) out) := by
  intro P hP hPU
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualNormalDualModelRows_compact_memLp S hS s z0 hz0 _ _ P hP hPU
      (canonicalCoverTensor_memLp S hS q0 s P hP hPU 0 0 v0 0)
      (canonicalCoverTensor_memLp S hS q0 s P hP hPU 2 0 v2 0) r)

#print axioms actualNormalDualTwoCoefficient_contDiffOn
#print axioms actualNormalDualTwoOperator_contDiffOn
#print axioms actualNormalDualModelRows_physical
#print axioms actualNormalDualModelRows_compact_memLp
#print axioms actualH0NormalDualRows_locallyL2
end KnotHolonomy.ContractRevision20261030.ActualNormalDualRowsL2
end
