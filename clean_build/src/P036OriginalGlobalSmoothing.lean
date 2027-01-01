import P036OriginalCompactChartBump
import P036OriginalTargetDensitySelfDualStages
import P036OriginalScalarSmoothingConvergence
import P036OriginalGenuineSmoothingConvergence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A07

/-! Actual finite partition assembly of the original full-chart E03/E07
smoothing. The partition, each compact chart cutoff, and each genuine
approximant are produced here. Convergence is in every original finite
covariant-jet norm, on the original measure, including the native axes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.P036OriginalGlobalSmoothing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalCompactChartBump
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P036OriginalLocalSmoothingCore
open KnotHolonomy.P036OriginalScalarLocalSmoothingCore
open P036OriginalTargetDensity NativeCompactTestStages
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

private theorem linear_tendsto_of_normSq_error
    {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →ₗ[ℝ] Y) (u : ℕ → X) (x : X)
    (h : Tendsto (fun n => ‖f (u n - x)‖^2) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, map_sub,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private theorem linear_finite_sum_tendsto
    {I X Y : Type*} [Fintype I] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →ₗ[ℝ] Y) (u : I → ℕ → X) (v : I → X) (x : X)
    (hv : (∑ i, v i) = x)
    (h : ∀ i, Tendsto (fun n => f (u i n)) atTop (𝓝 (f (v i)))) :
    Tendsto (fun n => f (∑ i, u i n)) atTop (𝓝 (f x)) := by
  have hs := tendsto_finset_sum Finset.univ (fun i _ => h i)
  simpa only [← map_sum, hv] using hs

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)

def chartCutoff (i : OriginalNativeChart S) (C : Set (NativeE 4))
    (hC : IsCompact C) (hCU : C ⊆ (originalNativeAtlas S).domain i) :
    CompactSmoothCutoff C ((originalNativeAtlas S).domain i) :=
  compactSmoothCutoff C ((originalNativeAtlas S).domain i)
    hC ((originalNativeAtlas S).domain_open i) hCU

def scalarDecomposition (s : OriginalCore S 0 R0) :
    OriginalStageDecomposition S
      (fun i => NativeOrdered 4 0 (OriginalNativeColour S i))
      R0.toNativeLinearTransport s :=
  Classical.choice (exists_originalStageDecomposition S _ R0.toNativeLinearTransport s)

def genuineDecomposition (s : SelfDualCore S hS Ra) :
    OriginalStageDecomposition S
      (fun i => NativeAlternating 4 2 (OriginalNativeColour S i))
      Ra.toNativeLinearTransport s.val :=
  Classical.choice (exists_originalStageDecomposition S _ Ra.toNativeLinearTransport s.val)

def scalarPiece (m : ℕ) (s : OriginalCore S 0 R0)
    (a : (scalarDecomposition S R0 s).Index) (n : ℕ) : OriginalCore S 0 R0 := by
  let D := scalarDecomposition S R0 s
  let b := chartCutoff S (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
  exact originalScalarSmoothingCore S R0 (D.chart a) (D.compact a)
    (D.isCompact a) (D.compact_subset a) m (D.stage a)
    b.val b.smooth b.compact b.support_subset n

def genuinePiece (m : ℕ) (s : SelfDualCore S hS Ra)
    (a : (genuineDecomposition S hS Ra s).Index) (n : ℕ) : SelfDualCore S hS Ra := by
  let D := genuineDecomposition S hS Ra s
  let b := chartCutoff S (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
  exact originalSmoothingCore S hS Ra R2 (D.chart a) (D.compact a)
    (D.isCompact a) (D.compact_subset a) m (D.stage a)
    b.val b.smooth b.compact b.support_subset n

def globalScalarCore (m : ℕ) (s : OriginalCore S 0 R0) (n : ℕ) :
    OriginalCore S 0 R0 := ∑ a, scalarPiece S R0 m s a n

def globalGenuineCore (m : ℕ) (s : SelfDualCore S hS Ra) (n : ℕ) :
    SelfDualCore S hS Ra := ∑ a, genuinePiece S hS Ra R2 m s a n

theorem scalarPiece_physical_tendsto (m : ℕ) (s : OriginalCore S 0 R0)
    (a : (scalarDecomposition S R0 s).Index) :
    Tendsto (fun n => physicalJetMapLinear S hS R0 m (scalarPiece S R0 m s a n))
      atTop (𝓝 (physicalJetMapLinear S hS R0 m
        ((scalarDecomposition S R0 s).stage a).val)) := by
  letI := S.completion.ambientT2
  let D := scalarDecomposition S R0 s
  let b := chartCutoff S (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
  refine linear_tendsto_of_normSq_error (physicalJetMapLinear S hS R0 m)
    (fun n => scalarPiece S R0 m s a n) ((scalarDecomposition S R0 s).stage a).val ?_
  have h := KnotHolonomy.P036OriginalScalarSmoothingConvergence.scalar_inner_tendsto_zero
    S hS R0 (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
    m (D.stage a) b.val b.smooth b.compact b.support_subset b.one
  refine h.congr ?_
  intro n
  refine Eq.trans ?_ (physicalJetMapLinear_norm_sq S hS R0 m _).symm
  apply congrArg (fun t : OriginalCore S 0 R0 =>
    (orderedForm S hS m 0 R0).inner t t)
  apply Subtype.ext
  funext i x
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem genuinePiece_physical_tendsto (m : ℕ) (s : SelfDualCore S hS Ra)
    (a : (genuineDecomposition S hS Ra s).Index) :
    Tendsto (fun n => physicalJetMapLinear S hS R2 m
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
        (genuinePiece S hS Ra R2 m s a n))) atTop
      (𝓝 (physicalJetMapLinear S hS R2 m
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
          (originalSelfDualStage S hS Ra s (genuineDecomposition S hS Ra s) a)))) := by
  letI := S.completion.ambientT2
  let D := genuineDecomposition S hS Ra s
  let b := chartCutoff S (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
  let f := (physicalJetMapLinear S hS R2 m).comp
    (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS))
  refine linear_tendsto_of_normSq_error f
    (fun n => genuinePiece S hS Ra R2 m s a n)
    (originalSelfDualStage S hS Ra s D a) ?_
  have h := KnotHolonomy.P036OriginalGenuineSmoothingConvergence.genuine_ordered_inner_tendsto_zero
    S hS Ra R2 (D.chart a) (D.compact a) (D.isCompact a) (D.compact_subset a)
    m (originalSelfDualStage S hS Ra s D a) (D.stage a).property
    b.val b.smooth b.compact b.support_subset b.one
  refine h.congr ?_
  intro n
  refine Eq.trans ?_ (physicalJetMapLinear_norm_sq S hS R2 m _).symm
  apply congrArg (fun t : OriginalCore S 2 R2 =>
    (orderedForm S hS m 2 R2).inner t t)
  apply Subtype.ext
  funext i x
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

/-- Every original scalar covariant slot converges on the unchanged measure. -/
theorem globalScalar_physical_tendsto (m : ℕ) (s : OriginalCore S 0 R0) :
    Tendsto (fun n => physicalJetMapLinear S hS R0 m (globalScalarCore S R0 m s n))
      atTop (𝓝 (physicalJetMapLinear S hS R0 m s)) := by
  let D := scalarDecomposition S R0 s
  exact linear_finite_sum_tendsto (physicalJetMapLinear S hS R0 m)
    (fun a n => scalarPiece S R0 m s a n) (fun a => (D.stage a).val) s
    D.core_sum (scalarPiece_physical_tendsto S hS R0 m s)

/-- Every original genuine-SD covariant slot converges on the unchanged measure. -/
theorem globalGenuine_physical_tendsto (m : ℕ) (s : SelfDualCore S hS Ra) :
    Tendsto (fun n => physicalJetMapLinear S hS R2 m
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
        (globalGenuineCore S hS Ra R2 m s n))) atTop
      (𝓝 (physicalJetMapLinear S hS R2 m
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS) s))) := by
  let D := genuineDecomposition S hS Ra s
  let f := (physicalJetMapLinear S hS R2 m).comp
    (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS))
  exact linear_finite_sum_tendsto f
    (fun a n => genuinePiece S hS Ra R2 m s a n)
    (originalSelfDualStage S hS Ra s D) s
    (originalSelfDualStage_sum S hS Ra s D)
    (genuinePiece_physical_tendsto S hS Ra R2 m s)

/-- Finite sums of the actual full-chart E03/E07 approximants. -/
def targetApprox (s : Analytic.A07.targetCore S hS R0 Ra) (n : ℕ) :
    Analytic.A07.targetCore S hS R0 Ra :=
  (globalScalarCore S R0 (S.order-1) s.1 n,
   globalGenuineCore S hS Ra R2 (S.order-1) s.2 n)

/-- Convergence in the literal old F_orig norm. Its original inverse
normalization is consumed once, without altering any raw cutoff jet. -/
theorem targetApprox_coreMap_tendsto (s : Analytic.A07.targetCore S hS R0 Ra) :
    Tendsto (fun n => Analytic.A07.coreMap S hS R0 Ra R2
      (targetApprox S hS R0 Ra R2 s n)) atTop
      (𝓝 (Analytic.A07.coreMap S hS R0 Ra R2 s)) := by
  have h0 := (globalScalar_physical_tendsto S hS R0 (S.order-1) s.1).neg
  have h2 := (globalGenuine_physical_tendsto S hS Ra R2 (S.order-1) s.2).const_smul
    ((Real.sqrt 2)⁻¹ : ℝ)
  have hp := ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
    (h0.prodMk_nhds h2)
  apply tendsto_subtype_rng.mpr
  convert hp using 1
  · funext n
    change WithLp.toLp 2
      (physicalJetMapLinear S hS R0 (S.order-1)
        (-(globalScalarCore S R0 (S.order-1) s.1 n)),
       physicalJetMapLinear S hS R2 (S.order-1)
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
          ((Real.sqrt 2)⁻¹ • globalGenuineCore S hS Ra R2 (S.order-1) s.2 n))) = _
    simp only [map_neg, map_smul] <;> rfl
  · change 𝓝 (WithLp.toLp 2
      (physicalJetMapLinear S hS R0 (S.order-1) (-s.1),
       physicalJetMapLinear S hS R2 (S.order-1)
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (hodge S hS)
          ((Real.sqrt 2)⁻¹ • s.2)))) = _
    simp only [map_neg, map_smul] <;> rfl

#print axioms globalScalar_physical_tendsto
#print axioms globalGenuine_physical_tendsto
#print axioms targetApprox_coreMap_tendsto
end KnotHolonomy.P036OriginalGlobalSmoothing
