import DR01ActualCopySmooth

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Literal lift to the original boundary. Outside the set on which the
map lies in the boundary, the chosen boundary point is only a totalization. -/
def actualBoundaryLift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) {X : Type*} (f : X → CapFilledCarrier x d n)
    (b₀ : actualBoundary x d n hn) : X → actualBoundary x d n hn := by
  classical
  exact fun p => if h : f p ∈ actualBoundary x d n hn then ⟨f p, h⟩ else b₀

theorem actualBoundaryLift_val (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) {X : Type*} (f : X → CapFilledCarrier x d n)
    (b₀ : actualBoundary x d n hn) (p : X) (hp : f p ∈ actualBoundary x d n hn) :
    (actualBoundaryLift x d n hn f b₀ p).val = f p := by
  simp only [actualBoundaryLift, dite_eq_left hp]

/-- A smooth map into the original filled manifold which lies in its
actual boundary has a smooth literal boundary lift. The proof uses the
original three tangential coordinates, rather than an ambient unique
differentiability claim for the codimension-one face. -/
theorem actualBoundaryLift_contMDiffWithinAt
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (J : ModelWithCorners ℝ E H) (f : X → CapFilledCarrier x d n)
    (b₀ : actualBoundary x d n hn) (s : Set X) (p : X)
    (hm : MapsTo f s (actualBoundary x d n hn)) (hp : p ∈ s) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiffWithinAt J (modelWithCornersEuclideanHalfSpace 4) ∞ f s p →
    ContMDiffWithinAt J 𝓘(ℝ, Fin 3 → ℝ) ∞
      (actualBoundaryLift x d n hn f b₀) s p := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let IF := modelWithCornersEuclideanHalfSpace 4
  let IB := 𝓘(ℝ, Fin 3 → ℝ)
  let b : actualBoundary x d n hn := ⟨f p, hm hp⟩
  let bc := actualBoundaryPartialChart x d n hn b
  let ec := extChartAt IF (f p)
  let u : X → Fin 3 → ℝ := fun y => tangentialProjectCLM4 (ec (f y))
  let lift := actualBoundaryLift x d n hn f b₀
  intro hf
  have hcoord : ContMDiffWithinAt J IB ∞ u s p := by
    have he : ContMDiffAt IF 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ec (f p) :=
      contMDiffAt_extChartAt
    have ht : ContMDiffAt IF IB ∞ (fun y => tangentialProjectCLM4 (ec y)) (f p) :=
      tangentialProjectCLM4.contDiff.contMDiff.contMDiffAt.comp (f := ec) (f p) he
    exact ht.contMDiffWithinAt.comp p hf (mapsTo_univ f s)
  have read (y : X) (hy : y ∈ s)
      (hs : f y ∈ (chartAt (EuclideanHalfSpace 4) (f p)).source) :
      lift y ∈ bc.source ∧ bc (lift y) = u y := by
    have hl : (lift y).val = f y := actualBoundaryLift_val x d n hn f b₀ y (hm hy)
    have hb : lift y ∈ bc.source := by
      change (lift y).val ∈ (chartAt (EuclideanHalfSpace 4) (f p)).source
      rwa [hl]
    refine ⟨hb, ?_⟩
    funext i
    have h := actualBoundaryPartialChart_forward x d n hn b (lift y) hb i
    change bc (lift y) i = (ec (f y)).ofLp i.succ
    simpa only [hl] using h
  have hpSource : f p ∈ (chartAt (EuclideanHalfSpace 4) (f p)).source := mem_chart_source _ _
  have hpRead := read p hp hpSource
  have hpTarget : u p ∈ bc.target := by
    rw [← hpRead.2]
    exact bc.map_source hpRead.1
  have hi : ContMDiffAt IB IB ∞ bc.symm (u p) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (Fin 3 → ℝ) b)) hpTarget
  have hs : ContMDiffWithinAt J IB ∞ (fun y => bc.symm (u y)) s p :=
    hi.contMDiffWithinAt.comp p hcoord (mapsTo_univ u s)
  apply hs.congr_of_eventuallyEq_of_mem _ hp
  have hnear : ∀ᶠ y in 𝓝[s] p, f y ∈ (chartAt (EuclideanHalfSpace 4) (f p)).source :=
    hf.continuousWithinAt.eventually
      ((chartAt (EuclideanHalfSpace 4) (f p)).open_source.mem_nhds hpSource)
  filter_upwards [self_mem_nhdsWithin, hnear] with y hy hys
  have h := read y hy hys
  change lift y = bc.symm (u y)
  rw [← h.2, bc.left_inv h.1]

theorem actualBoundaryLift_contMDiffOn
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (J : ModelWithCorners ℝ E H) (f : X → CapFilledCarrier x d n)
    (b₀ : actualBoundary x d n hn) (s : Set X)
    (hm : MapsTo f s (actualBoundary x d n hn)) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiffOn J (modelWithCornersEuclideanHalfSpace 4) ∞ f s →
    ContMDiffOn J 𝓘(ℝ, Fin 3 → ℝ) ∞ (actualBoundaryLift x d n hn f b₀) s := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  intro hf p hp
  exact actualBoundaryLift_contMDiffWithinAt x d n hn J f b₀ s p hm hp (hf p hp)

#print axioms actualBoundaryLift_contMDiffWithinAt
#print axioms actualBoundaryLift_contMDiffOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
