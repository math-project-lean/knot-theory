import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Classical
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:BEGIN:NOT_PASS"; err.flush

universe u
variable (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The literal interior of the original manifold with its subtype topology. -/
abbrev InteriorCarrier := {x : M // (𝓡∂ n).IsInteriorPoint x}

private def oldChart (p : InteriorCarrier n M) := chartAt (EuclideanHalfSpace n) (p : M)
private def oldExtended (p : InteriorCarrier n M) := extChartAt (𝓡∂ n) (p : M)

private theorem inverse_interior (p : InteriorCarrier n M) (y : Model n)
    (hy : y ∈ interior (oldExtended n M p).target) :
    (𝓡∂ n).IsInteriorPoint ((oldExtended n M p).symm y) := by
  have hyt : y ∈ (oldExtended n M p).target := interior_subset hy
  have hsource : (oldExtended n M p).symm y ∈ (oldChart n M p).source := by
    simpa [oldExtended, oldChart, extChartAt_source] using
      (oldExtended n M p).map_target hyt
  apply ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace n) (p : M)) hsource).2
  change oldExtended n M p ((oldExtended n M p).symm y) ∈
    interior (oldExtended n M p).target
  rw [(oldExtended n M p).right_inv hyt]
  exact hy

private def chartInverse (p : InteriorCarrier n M) (y : Model n) : InteriorCarrier n M :=
  if h : y ∈ interior (oldExtended n M p).target then
    ⟨(oldExtended n M p).symm y, inverse_interior n M p y h⟩
  else p

private theorem chart_map_source (p q : InteriorCarrier n M)
    (hq : (q : M) ∈ (oldChart n M p).source) :
    oldExtended n M p q.val ∈ interior (oldExtended n M p).target := by
  exact ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace n) (p : M)) hq).1 q.property

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:CHART:NOT_PASS"; err.flush

/-- Exact partial equivalence; its inverse uses the given point only outside target. -/
private def interiorPartialEquiv (p : InteriorCarrier n M) :
    PartialEquiv (InteriorCarrier n M) (Model n) where
  toFun q := oldExtended n M p q.val
  invFun := chartInverse n M p
  source := {q | (q : M) ∈ (oldChart n M p).source}
  target := interior (oldExtended n M p).target
  map_source' := fun {q} hq => chart_map_source n M p q hq
  map_target' := by
    intro y hy
    simp only [chartInverse, dif_pos hy]
    simpa [oldExtended, oldChart, extChartAt_source] using
      (oldExtended n M p).map_target (interior_subset hy)
  left_inv' := by
    intro q hq
    have hy := chart_map_source n M p q hq
    apply Subtype.ext
    simp only [chartInverse, dif_pos hy]
    exact (oldExtended n M p).left_inv (by simpa [oldExtended, oldChart, extChartAt_source] using hq)
  right_inv' := by
    intro y hy
    simp only [chartInverse, dif_pos hy]
    exact (oldExtended n M p).right_inv (interior_subset hy)

private def interiorChart (p : InteriorCarrier n M) :
    OpenPartialHomeomorph (InteriorCarrier n M) (Model n) where
  toPartialEquiv := interiorPartialEquiv n M p
  open_source := (oldChart n M p).open_source.preimage continuous_subtype_val
  open_target := isOpen_interior
  continuousOn_toFun := by
    change ContinuousOn (fun q : InteriorCarrier n M => oldExtended n M p q.val)
      {q | q.val ∈ (oldChart n M p).source}
    apply (continuousOn_extChartAt (I := 𝓡∂ n) (p : M)).comp continuous_subtype_val.continuousOn
    intro q hq
    simpa [oldExtended, oldChart, extChartAt_source] using hq
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    change ContinuousOn (fun y => (chartInverse n M p y : M))
      (interior (oldExtended n M p).target)
    apply ((continuousOn_extChartAt_symm (I := 𝓡∂ n) (p : M)).mono interior_subset).congr
    intro y hy
    change (chartInverse n M p y : M) = (oldExtended n M p).symm y
    simp only [chartInverse, dif_pos (show y ∈ interior (oldExtended n M p).target from hy)]

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:HOMEOMORPH:NOT_PASS"; err.flush

private def interiorCharts : ChartedSpace (Model n) (InteriorCarrier n M) where
  atlas := Set.range (interiorChart n M)
  chartAt := interiorChart n M
  mem_chart_source p := by
    change (p : M) ∈ (chartAt (EuclideanHalfSpace n) (p : M)).source
    exact mem_chart_source _ _
  chart_mem_atlas p := ⟨p, rfl⟩
private theorem transition_source_subset (p q : InteriorCarrier n M) :
    ((interiorChart n M p).symm ≫ₕ interiorChart n M q).source ⊆
      ((oldExtended n M p).symm ≫ oldExtended n M q).source := by
  intro y hy
  have hy' : y ∈ interior (oldExtended n M p).target ∧
      chartInverse n M p y ∈ {z : InteriorCarrier n M | (z : M) ∈ (oldChart n M q).source} := by
    simpa [OpenPartialHomeomorph.trans_source, interiorChart, interiorPartialEquiv] using hy
  have htarget := interior_subset hy'.1
  have hsource : (oldExtended n M p).symm y ∈ (oldExtended n M q).source := by
    have hq := hy'.2
    simp only [chartInverse, dif_pos hy'.1] at hq
    simpa [oldExtended, oldChart, extChartAt_source] using hq
  simpa [PartialEquiv.trans_source] using And.intro htarget hsource

private theorem transition_apply (p q : InteriorCarrier n M) (y : Model n)
    (hy : y ∈ ((interiorChart n M p).symm ≫ₕ interiorChart n M q).source) :
    ((interiorChart n M p).symm ≫ₕ interiorChart n M q) y =
      ((oldExtended n M p).symm ≫ oldExtended n M q) y := by
  have hy' : y ∈ interior (oldExtended n M p).target := by
    simpa [OpenPartialHomeomorph.trans_source, interiorChart, interiorPartialEquiv] using hy.1
  change oldExtended n M q (chartInverse n M p y : M) =
    oldExtended n M q ((oldExtended n M p).symm y)
  simp only [chartInverse, dif_pos hy']
private theorem transition_smooth (p q : InteriorCarrier n M) :
    ContDiffOn ℝ ∞ ((interiorChart n M p).symm ≫ₕ interiorChart n M q)
      ((interiorChart n M p).symm ≫ₕ interiorChart n M q).source := by
  have h := contDiffOn_ext_coord_change (I := 𝓡∂ n) (n := ∞) (q : M) (p : M)
  apply (h.mono (transition_source_subset n M p q)).congr
  intro y hy
  exact transition_apply n M p q y hy

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:TRANSITIONS:NOT_PASS"; err.flush
private theorem interiorManifold :
    letI := interiorCharts n M
    IsManifold (𝓡 n) ∞ (InteriorCarrier n M) := by
  letI := interiorCharts n M
  apply isManifold_of_contDiffOn (𝓡 n) ∞ (InteriorCarrier n M)
  intro e e' he he'
  change e ∈ Set.range (interiorChart n M) at he
  change e' ∈ Set.range (interiorChart n M) at he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id_eq, Function.id_comp,
    Function.comp_id, id_eq] using transition_smooth n M p q
private theorem inclusion_coordinate_germ (p : InteriorCarrier n M) :
    (fun y : Model n => oldExtended n M p (chartInverse n M p y : M)) =ᶠ[𝓝 (oldExtended n M p (p : M))] id := by
  have hp : oldExtended n M p (p : M) ∈ interior (oldExtended n M p).target :=
    chart_map_source n M p p (mem_chart_source _ _)
  filter_upwards [isOpen_interior.mem_nhds hp] with y hy
  simp only [chartInverse, dif_pos hy, id_eq]
  exact (oldExtended n M p).right_inv (interior_subset hy)
private theorem inclusionSmooth :
    letI := interiorCharts n M
    ContMDiff (𝓡 n) (𝓡∂ n) ∞ (fun p : InteriorCarrier n M => (p : M)) := by
  letI := interiorCharts n M
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hg := inclusion_coordinate_germ n M p
  have hcoord :
      (extChartAt (𝓡∂ n) (p : M) ∘ (fun q : InteriorCarrier n M => (q : M)) ∘
        (extChartAt (𝓡 n) p).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) p p)] id := by
    change (fun y : Model n => oldExtended n M p (chartInverse n M p y : M)) =ᶠ[𝓝 (oldExtended n M p (p : M))] id
    exact hg
  exact (contDiff_id.contDiffAt.congr_of_eventuallyEq hcoord).contDiffWithinAt

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:INCLUSION:NOT_PASS"; err.flush
private theorem inclusionMfderiv :
    letI := interiorCharts n M
    ∀ p : InteriorCarrier n M,
      mfderiv (𝓡 n) (𝓡∂ n) (fun q : InteriorCarrier n M => (q : M)) p =
        ContinuousLinearMap.id ℝ (Model n) := by
  letI := interiorCharts n M
  intro p
  have hd : MDifferentiableAt (𝓡 n) (𝓡∂ n)
      (fun q : InteriorCarrier n M => (q : M)) p :=
    (inclusionSmooth n M p).mdifferentiableAt (by simp)
  have hg := inclusion_coordinate_germ n M p
  have hcoord : writtenInExtChartAt (𝓡 n) (𝓡∂ n) p
      (fun q : InteriorCarrier n M => (q : M)) =ᶠ[𝓝 (extChartAt (𝓡 n) p p)] id := by
    change (fun y : Model n => oldExtended n M p (chartInverse n M p y : M)) =ᶠ[𝓝 (oldExtended n M p (p : M))] id
    exact hg
  have hf := hcoord.fderiv_eq (𝕜 := ℝ)
  rw [mfderiv, if_pos hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hf, fderiv_id]
  rfl
/-- A single whole package on the original interior subtype. -/
structure InteriorAtlasData where
  charts : ChartedSpace (Model n) (InteriorCarrier n M)
  manifold : letI := charts; IsManifold (𝓡 n) ∞ (InteriorCarrier n M)
  inclusion_smooth : letI := charts
    ContMDiff (𝓡 n) (𝓡∂ n) ∞ (fun p : InteriorCarrier n M => (p : M))
  inclusion_mfderiv : letI := charts
    ∀ p : InteriorCarrier n M,
      mfderiv (𝓡 n) (𝓡∂ n) (fun q : InteriorCarrier n M => (q : M)) p =
        ContinuousLinearMap.id ℝ (Model n)
  chart_source : letI := charts
    ∀ p : InteriorCarrier n M, (chartAt (Model n) p).source =
      {q : InteriorCarrier n M | (q : M) ∈ (chartAt (EuclideanHalfSpace n) (p : M)).source}
  chart_target : letI := charts
    ∀ p : InteriorCarrier n M, (chartAt (Model n) p).target =
      interior ((extChartAt (𝓡∂ n) (p : M)).target)
  chart_apply : letI := charts
    ∀ p q : InteriorCarrier n M, chartAt (Model n) p q = extChartAt (𝓡∂ n) (p : M) (q : M)

def InteriorAtlasSpec (P : InteriorAtlasData n M) : Prop :=
  letI := P.charts
  letI := P.manifold
  ContMDiff (𝓡 n) (𝓡∂ n) ∞ (fun p : InteriorCarrier n M => (p : M)) ∧
  (∀ p : InteriorCarrier n M,
    mfderiv (𝓡 n) (𝓡∂ n) (fun q : InteriorCarrier n M => (q : M)) p =
      ContinuousLinearMap.id ℝ (Model n)) ∧
  (∀ p : InteriorCarrier n M, (chartAt (Model n) p).source =
    {q : InteriorCarrier n M | (q : M) ∈ (chartAt (EuclideanHalfSpace n) (p : M)).source}) ∧
  (∀ p : InteriorCarrier n M, (chartAt (Model n) p).target =
    interior ((extChartAt (𝓡∂ n) (p : M)).target)) ∧
  (∀ p q : InteriorCarrier n M, chartAt (Model n) p q = extChartAt (𝓡∂ n) (p : M) (q : M))
theorem interiorAtlasExists : ∀ (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M], Nonempty (InteriorAtlasData n M) := by
  intro n instN M instTop instChart instMan
  exact ⟨{
    charts := interiorCharts n M
    manifold := interiorManifold n M
    inclusion_smooth := inclusionSmooth n M
    inclusion_mfderiv := inclusionMfderiv n M
    chart_source := by intro p; rfl
    chart_target := by intro p; rfl
    chart_apply := by intro p q; rfl
  }⟩

def interiorAtlasData : ∀ (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M], InteriorAtlasData n M :=
  fun n _ M _ _ _ => Classical.choice (interiorAtlasExists n M)

theorem interiorAtlas_spec : ∀ (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M], InteriorAtlasSpec n M (interiorAtlasData.{u} n M) := by
  intro n instN M instTop instChart instMan
  let P := interiorAtlasData n M
  exact ⟨P.inclusion_smooth, P.inclusion_mfderiv, P.chart_source,
    P.chart_target, P.chart_apply⟩

theorem interiorAtlas_full_value : ∀ (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M], interiorAtlasData.{u} n M = Classical.choice (interiorAtlasExists.{u} n M) := by
  intro n instN M instTop instChart instMan
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B78:ACTUAL_CORES:NOT_PASS"; err.flush

theorem completionCoreInteriorAtlas_spec : ∀ {K : Representative} (d : ImmersedDisk K), InteriorAtlasSpec 4 (GlobalBlowup d) (interiorAtlasData.{0} 4 (GlobalBlowup d)) ∧ InteriorAtlasSpec 2 (PuncturedSource d) (interiorAtlasData.{0} 2 (PuncturedSource d)) := by
  intro K d
  exact ⟨interiorAtlas_spec 4 (GlobalBlowup d), interiorAtlas_spec 2 (PuncturedSource d)⟩
run_cmd do let err ← IO.getStderr; err.putStrLn "B78:WHOLE:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting










run_cmd do let err ← IO.getStderr; err.putStrLn "B78:SOURCE_EOF:NOT_PASS"; err.flush






