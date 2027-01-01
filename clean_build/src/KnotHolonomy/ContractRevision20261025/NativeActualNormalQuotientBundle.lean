import KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionAndCoreBundle
import Mathlib.Topology.Algebra.Module.Basic

/-!
The SAME actual tangent-quotient fibers, with an explicitly constructed bundle topology.

Each fiber retains its original quotient topology. Continuity of the original
chart-normal quotient equivalence is proved from the actual chart differential
and the quotient map; the inverse is continuous by the quotient universal
property and the actual inverse-chart derivative formula.

Only after these fiber facts do we define the total-space equivalence to the
existing actual normal core, induce a topology along that equivalence, and
prove the corresponding homeomorphism and compatibility of fiber inclusions.
The transported local trivializations have exactly the original normalTransition
as their coordinate changes on the literal surface target overlaps. Their
smoothness is supplied by the actual surface coefficient theorem, not by a
bare pointwise linear equivalence.

No tangent norm or replacement quotient fiber is introduced. There is no
ambient tubular map, off-axis fiber-linear chart realization, global normal
neighborhood injectivity, prescribed-end agreement or joint Raw construction.
The imported 112-root physical candidate and this successor require native
qualification; no previous qualified owner is redeclared.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.chartNormalQuotientEquiv_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.chartNormalQuotientEquiv_symm_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.chartNormalQuotientContinuousEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalFiberContinuousEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalFiberContinuousEquiv_toLinearEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.ActualNormalTotalSpace,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalTopology,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalHomeomorph,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalSpaceMk_isInducing,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_baseSet,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_actual_quotient,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_isLinear,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTrivialization_coordChange,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalFiberBundle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalVectorBundle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalContMDiffVectorBundle,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalProjection_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalZeroSection_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalZeroSection_isEmbedding,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle.actualNormalTotalHomeomorph_zeroSection
  ] do
    if env.contains name then
      throwError "Actual normal quotient-bundle declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle

variable {K : Representative} {d : ImmersedDisk K}

/-- Forward continuity uses the existing quotient topology and actual chart derivative. -/
theorem chartNormalQuotientEquiv_continuous (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Continuous (chartNormalQuotientEquiv G C p hp : Model 2 → ActualNormalQuotient G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change Continuous (fun v : Model 2 => (actualSurfaceTangentRange G p).mkQ
    (chartDifferentialEquiv G C p hp (normalInclusion v)))
  exact (actualSurfaceTangentRange G p).continuous_mkQ.comp
    ((chartDifferentialEquiv G C p hp).continuous.comp normalInclusion.continuous)

/-- The actual inverse-coordinate formula descends through the existing quotient
map. No new norm or Hausdorff quotient premise is needed for this proof. -/
theorem chartNormalQuotientEquiv_symm_continuous (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Continuous ((chartNormalQuotientEquiv G C p hp).symm : ActualNormalQuotient G p → Model 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (actualSurfaceTangentRange G p).isQuotientMap_mkQ.continuous_iff.mpr
  change Continuous (fun v : TangentSpace (𝓡 4) (Completion.surfaceMap d p) =>
    (chartNormalQuotientEquiv G C p hp).symm ((actualSurfaceTangentRange G p).mkQ v))
  have he : (fun v : TangentSpace (𝓡 4) (Completion.surfaceMap d p) =>
      (chartNormalQuotientEquiv G C p hp).symm ((actualSurfaceTangentRange G p).mkQ v)) =
      fun v => normalProjection ((chartDifferentialEquiv G C p hp).symm v) :=
    funext (chartNormalQuotientEquiv_symm_mkQ G C p hp)
  rw [he]
  exact normalProjection.continuous.comp (chartDifferentialEquiv G C p hp).symm.continuous

def chartNormalQuotientContinuousEquiv (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Model 2 ≃L[ℝ] ActualNormalQuotient G p :=
  { chartNormalQuotientEquiv G C p hp with
    continuous_toFun := chartNormalQuotientEquiv_continuous G C p hp
    continuous_invFun := chartNormalQuotientEquiv_symm_continuous G C p hp }

/-- This is the old explicit core-fiber LE, now with continuity in the ORIGINAL
individual quotient topology proved above. -/
def actualNormalFiberContinuousEquiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    (actualNormalBundleCore G).Fiber p ≃L[ℝ] ActualNormalQuotient G p := by
  change Model 2 ≃L[ℝ] ActualNormalQuotient G p
  exact chartNormalQuotientContinuousEquiv G (givenNormalizedNormalCharts G p) p
    (givenNormalizedNormalCharts_cover G p)

theorem actualNormalFiberContinuousEquiv_toLinearEquiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    (actualNormalFiberContinuousEquiv G p).toLinearEquiv = actualNormalFiberEquiv G p := rfl

/-- The carrier has the actual tangent quotient in every fiber. -/
abbrev ActualNormalTotalSpace (G : Completion.Geometry d) :=
  Bundle.TotalSpace (Model 2) (ActualNormalQuotient G)

/-- A bare total-space equivalence is defined BEFORE any topology is chosen on
the actual quotient total space. It preserves the original base point. -/
def actualNormalTotalEquiv (G : Completion.Geometry d) :
    ActualNormalTotalSpace G ≃ (actualNormalBundleCore G).TotalSpace where
  toFun q := ⟨q.proj, (actualNormalFiberEquiv G q.proj).symm q.snd⟩
  invFun q := ⟨q.proj, actualNormalFiberEquiv G q.proj q.snd⟩
  left_inv := by
    rintro ⟨p, q⟩
    exact congrArg (fun v : ActualNormalQuotient G p =>
      (⟨p, v⟩ : ActualNormalTotalSpace G))
      ((actualNormalFiberEquiv G p).apply_symm_apply q)
  right_inv := by
    rintro ⟨p, v⟩
    exact congrArg (fun w : (actualNormalBundleCore G).Fiber p =>
      (⟨p, w⟩ : (actualNormalBundleCore G).TotalSpace))
      ((actualNormalFiberEquiv G p).symm_apply_apply v)

theorem actualNormalTotalEquiv_apply (G : Completion.Geometry d)
    (p : Completion.Surface d) (q : ActualNormalQuotient G p) :
    actualNormalTotalEquiv G ⟨p, q⟩ =
      ⟨p, (actualNormalFiberEquiv G p).symm q⟩ := rfl

/-- A specific topology on the actual quotient total space, explicitly induced
by the actual core. This is new bundle data, not an unproved old topology. -/
def actualNormalTotalTopology (G : Completion.Geometry d) :
    TopologicalSpace (ActualNormalTotalSpace G) :=
  TopologicalSpace.induced (actualNormalTotalEquiv G) inferInstance

/-- The total-space equivalence is a homeomorphism for precisely the constructed
topology. A pointwise LE alone was not used to assert this conclusion. -/
def actualNormalTotalHomeomorph (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    ActualNormalTotalSpace G ≃ₜ (actualNormalBundleCore G).TotalSpace := by
  letI := actualNormalTotalTopology G
  exact (actualNormalTotalEquiv G).toHomeomorphOfIsInducing
    (Topology.IsInducing.induced (actualNormalTotalEquiv G))

/-- The induced total topology agrees with the pre-existing quotient topology
on each fiber, rather than replacing those fiber topologies. -/
theorem actualNormalTotalSpaceMk_isInducing (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    IsInducing (Bundle.TotalSpace.mk p : ActualNormalQuotient G p → ActualNormalTotalSpace G) := by
  letI := actualNormalTotalTopology G
  have hcomp : IsInducing ((actualNormalTotalHomeomorph G) ∘
      (Bundle.TotalSpace.mk p : ActualNormalQuotient G p → ActualNormalTotalSpace G)) :=
    (FiberBundle.totalSpaceMk_isInducing (Model 2) (actualNormalBundleCore G).Fiber p).comp
      (actualNormalFiberContinuousEquiv G p).symm.toHomeomorph.isInducing
  exact (actualNormalTotalHomeomorph G).isInducing.of_comp_iff.mp hcomp

def actualNormalTrivialization (G : Completion.Geometry d) (s : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    Bundle.Trivialization (Model 2)
      (Bundle.TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d) := by
  letI := actualNormalTotalTopology G
  exact ((actualNormalBundleCore G).localTriv s).compHomeomorph
    (actualNormalTotalHomeomorph G)

theorem actualNormalTrivialization_baseSet (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    (actualNormalTrivialization G s).baseSet = normalizedBaseSet G s := rfl

theorem actualNormalTrivialization_source (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    (actualNormalTrivialization G s).source =
      (Bundle.TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d) ⁻¹'
        normalizedBaseSet G s := by
  letI := actualNormalTotalTopology G
  exact (actualNormalTrivialization G s).source_eq

theorem actualNormalTrivialization_target (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    (actualNormalTrivialization G s).target = normalizedBaseSet G s ×ˢ univ := by
  letI := actualNormalTotalTopology G
  exact (actualNormalTrivialization G s).target_eq

theorem actualNormalTrivialization_apply (G : Completion.Geometry d)
    (s p : Completion.Surface d) (q : ActualNormalQuotient G p) :
    letI := actualNormalTotalTopology G
    actualNormalTrivialization G s ⟨p, q⟩ =
      (p, normalizedCoordChange G p s p ((actualNormalFiberEquiv G p).symm q)) := rfl

/-- Every local coordinate is exactly the coordinate of the SAME actual
quotient element in the original normalized chart frame. -/
theorem actualNormalTrivialization_actual_quotient (G : Completion.Geometry d)
    (s p : Completion.Surface d) (hp : p ∈ normalizedBaseSet G s)
    (q : ActualNormalQuotient G p) :
    letI := actualNormalTotalTopology G
    (actualNormalTrivialization G s ⟨p, q⟩).2 =
      (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp).symm q := by
  letI := actualNormalTotalTopology G
  apply (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp).injective
  rw [LinearEquiv.apply_symm_apply]
  change chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp
    (((actualNormalBundleCore G).localTriv s)
      ⟨p, (actualNormalFiberEquiv G p).symm q⟩).2 = q
  exact (localTriv_identifies_actual_quotient G s p hp
    ((actualNormalFiberEquiv G p).symm q)).trans
    ((actualNormalFiberEquiv G p).apply_symm_apply q)

theorem actualNormalTrivialization_isLinear (G : Completion.Geometry d)
    (s : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    (actualNormalTrivialization G s).IsLinear ℝ := by
  letI := actualNormalTotalTopology G
  refine ⟨?_⟩
  intro p hp
  change IsLinearMap ℝ (fun q : ActualNormalQuotient G p =>
    normalizedCoordChange G p s p ((actualNormalFiberEquiv G p).symm q))
  exact ((normalizedCoordChange G p s p).toLinearMap.comp
    (actualNormalFiberEquiv G p).symm.toLinearMap).isLinear

/-- The transported transition is the ORIGINAL g_st at the same surface
point; there is no desired-coefficient equality among the inputs. -/
theorem actualNormalTrivialization_coordChange (G : Completion.Geometry d)
    (s t p : Completion.Surface d)
    (hp : p ∈ normalizedBaseSet G s ∩ normalizedBaseSet G t) (v : Model 2) :
    letI := actualNormalTotalTopology G
    letI := actualNormalTrivialization_isLinear G s
    letI := actualNormalTrivialization_isLinear G t
    (actualNormalTrivialization G s).coordChangeL ℝ (actualNormalTrivialization G t) p v =
      normalizedCoordChange G s t p v := by
  letI := actualNormalTotalTopology G
  letI := actualNormalTrivialization_isLinear G s
  letI := actualNormalTrivialization_isLinear G t
  rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ)
    (actualNormalTrivialization G s) (actualNormalTrivialization G t) hp v]
  change normalizedCoordChange G p t p
    ((actualNormalFiberEquiv G p).symm
      (actualNormalFiberEquiv G p (normalizedCoordChange G s p p v))) =
    normalizedCoordChange G s t p v
  rw [LinearEquiv.symm_apply_apply]
  exact normalizedCoordChange_comp G s p t p
    ⟨⟨hp.1, givenNormalizedNormalCharts_cover G p⟩, hp.2⟩ v

/-- The actual quotient fiber family now carries genuine fiber-bundle data
with its original fiber topologies and the explicitly chosen total topology. -/
def actualNormalFiberBundle (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    FiberBundle (Model 2) (ActualNormalQuotient G) := by
  letI := actualNormalTotalTopology G
  exact {
    totalSpaceMk_isInducing' := actualNormalTotalSpaceMk_isInducing G
    trivializationAtlas' := Set.range (actualNormalTrivialization G)
    trivializationAt' := actualNormalTrivialization G
    mem_baseSet_trivializationAt' := fun p => givenNormalizedNormalCharts_cover G p
    trivialization_mem_atlas' := fun p => ⟨p, rfl⟩
  }

theorem actualNormalVectorBundle (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    VectorBundle ℝ (Model 2) (ActualNormalQuotient G) := by
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
  · rintro _ ⟨s, rfl⟩
    exact actualNormalTrivialization_isLinear G s
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    letI := actualNormalTrivialization_isLinear G s
    letI := actualNormalTrivialization_isLinear G t
    refine ((actualNormalBundleCore G).continuousOn_coordChange s t).congr ?_
    intro p hp
    apply ContinuousLinearMap.ext
    intro v
    exact actualNormalTrivialization_coordChange G s t p hp v

/-- Smoothness is proved from the ACTUAL original transition coefficient on
the literal overlap. It does not follow from the bare total-space equivalence. -/
theorem actualNormalContMDiffVectorBundle (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    ContMDiffVectorBundle ∞ (Model 2) (ActualNormalQuotient G) (𝓡 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  refine { contMDiffOn_coordChangeL := ?_ }
  rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  letI := actualNormalTrivialization_isLinear G s
  letI := actualNormalTrivialization_isLinear G t
  refine (normalizedCoordChange_contMDiffOn G s t).congr ?_
  intro p hp
  apply ContinuousLinearMap.ext
  intro v
  exact actualNormalTrivialization_coordChange G s t p hp v

theorem actualNormalProjection_continuous (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    Continuous (Bundle.TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d) := by
  letI := actualNormalTotalTopology G
  exact (actualNormalBundleCore G).continuous_proj.comp
    (actualNormalTotalHomeomorph G).continuous_toFun

theorem actualNormalZeroSection_continuous (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    Continuous (Bundle.zeroSection (Model 2) (ActualNormalQuotient G)) := by
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  exact Bundle.Trivialization.continuous_zeroSection ℝ

/-- This embedding is of the actual zero section into the constructed bundle;
no ambient normal-neighborhood embedding is asserted or assumed. -/
theorem actualNormalZeroSection_isEmbedding (G : Completion.Geometry d) :
    letI := actualNormalTotalTopology G
    IsEmbedding (Bundle.zeroSection (Model 2) (ActualNormalQuotient G)) := by
  letI := actualNormalTotalTopology G
  have h : Function.LeftInverse
      (Bundle.TotalSpace.proj : ActualNormalTotalSpace G → Completion.Surface d)
      (Bundle.zeroSection (Model 2) (ActualNormalQuotient G)) := fun _ => rfl
  exact h.isEmbedding (actualNormalProjection_continuous G)
    (actualNormalZeroSection_continuous G)

theorem actualNormalTotalHomeomorph_zeroSection (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := actualNormalTotalTopology G
    actualNormalTotalHomeomorph G (Bundle.zeroSection (Model 2) (ActualNormalQuotient G) p) =
      Bundle.zeroSection (Model 2) (actualNormalBundleCore G).Fiber p := by
  letI := actualNormalTotalTopology G
  change (⟨p, (actualNormalFiberEquiv G p).symm 0⟩ : (actualNormalBundleCore G).TotalSpace) =
    ⟨p, 0⟩
  rw [map_zero]

end KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle

end
