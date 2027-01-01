import SC22DeckGeometry
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFullDiskTransition
open SourceCapCoverChartReadback SourceActualBallSmoothAtlas
open SC01 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem positiveDeck_branchedProjection (q : Filled x d n) :
    capBranchedProjection x d n (capFilledPositiveDeck x d n q) =
      capBranchedProjection x d n q := by
  cases q with
  | inl e =>
    exact congrArg (fun u : SourceCapComplement x d => u.val)
      (capPositiveDeck_projection x d n e)
  | inr p => rfl

/-- Actual ambient extension of the positive deck in an arbitrary original
cover chart. The target chart is centered at the deck image of the point;
the extension is the literal ambient base-chart transition. -/
theorem positiveCover_ambient_extension
    (e : CapCyclicComplementCover x d n) (q : Filled x d n)
    (hq : q ∈ (capFilledCoverChart x d n e).source) :
    ∃ f : CapCyclicComplementCover x d n, ∃ V : Set E4, ∃ G : E4 → E4,
      IsOpen V ∧ (𝓡∂4) (capFilledCoverChart x d n e q) ∈ V ∧
      capFilledPositiveDeck x d n q ∈ (capFilledCoverChart x d n f).source ∧
      ContDiffOn ℝ ∞ G V ∧
      (∀ y ∈ (capFilledCoverChart x d n e).source,
        capFilledPositiveDeck x d n y ∈ (capFilledCoverChart x d n f).source →
        (𝓡∂4) (capFilledCoverChart x d n e y) ∈ V →
        (𝓡∂4) (capFilledCoverChart x d n f (capFilledPositiveDeck x d n y)) =
          G ((𝓡∂4) (capFilledCoverChart x d n e y))) := by
  classical
  obtain ⟨u, hu⟩ := capFilledCoverChart_source_cover x d n e q hq
  let f := capPositiveDeck x d n u
  let A := actualBallAmbientChart (capCoverBallProjection x d n e)
  let B := actualBallAmbientChart (capCoverBallProjection x d n f)
  let V := (A.ambient.symm.trans B.ambient).source
  let G := actualCoverOverlapAmbient x d n e f
  have hPq : capFilledPositiveDeck x d n q ∈ (capFilledCoverChart x d n f).source := by
    rw [← hu]
    exact capFilledCoverChart_mem_source x d n f
  have hAs (y : Filled x d n) (hy : y ∈ (capFilledCoverChart x d n e).source) :
      (capBranchedProjection x d n y).val ∈ A.ambient.source := by
    have h := capFilledCoverChart_projection_source x d n e y hy
    change capBranchedProjection x d n y ∈
      (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at h
    rwa [actualBall_chart_source] at h
  have hAv (y : Filled x d n) (hy : y ∈ (capFilledCoverChart x d n e).source) :
      (𝓡∂4) (capFilledCoverChart x d n e y) =
        A.ambient (capBranchedProjection x d n y).val := by
    rw [capFilledCoverChart_projection_value x d n e y hy]
    exact actualBall_chart_value (capCoverBallProjection x d n e) _
      (capFilledCoverChart_projection_source x d n e y hy)
  have hBs (y : Filled x d n)
      (hy : capFilledPositiveDeck x d n y ∈ (capFilledCoverChart x d n f).source) :
      (capBranchedProjection x d n y).val ∈ B.ambient.source := by
    have h := capFilledCoverChart_projection_source x d n f (capFilledPositiveDeck x d n y) hy
    change capBranchedProjection x d n (capFilledPositiveDeck x d n y) ∈
      (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n f)).source at h
    rw [actualBall_chart_source, positiveDeck_branchedProjection] at h
    exact h
  have hBv (y : Filled x d n)
      (hy : capFilledPositiveDeck x d n y ∈ (capFilledCoverChart x d n f).source) :
      (𝓡∂4) (capFilledCoverChart x d n f (capFilledPositiveDeck x d n y)) =
        B.ambient (capBranchedProjection x d n y).val := by
    rw [capFilledCoverChart_projection_value x d n f (capFilledPositiveDeck x d n y) hy]
    have h := actualBall_chart_value (capCoverBallProjection x d n f) _
      (capFilledCoverChart_projection_source x d n f (capFilledPositiveDeck x d n y) hy)
    rw [positiveDeck_branchedProjection] at h ⊢
    exact h
  refine ⟨f, V, G, (A.ambient.symm.trans B.ambient).open_source, ?_, hPq, ?_, ?_⟩
  · change (𝓡∂4) (capFilledCoverChart x d n e q) ∈ A.ambient.target ∧
      A.ambient.symm ((𝓡∂4) (capFilledCoverChart x d n e q)) ∈ B.ambient.source
    rw [hAv q hq, A.ambient.left_inv (hAs q hq)]
    exact ⟨A.ambient.map_source (hAs q hq), hBs q hPq⟩
  · intro z hz
    have hza : z ∈ A.ambient.target := hz.1
    have hzb : A.ambient.symm z ∈ B.ambient.source := hz.2
    exact (((B.smooth _ hzb).contDiffAt (B.ambient.open_source.mem_nhds hzb)).comp z
      ((A.smooth_symm _ hza).contDiffAt (A.ambient.open_target.mem_nhds hza))).contDiffWithinAt
  · intro y hy hPy _
    change (𝓡∂4) (capFilledCoverChart x d n f (capFilledPositiveDeck x d n y)) =
      B.ambient (A.ambient.symm ((𝓡∂4) (capFilledCoverChart x d n e y)))
    rw [hAv y hy, A.ambient.left_inv (hAs y hy)]
    exact hBv y hPy

#print axioms positiveDeck_branchedProjection
#print axioms positiveCover_ambient_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
