import SC22DeckRawMap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity Filter
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Transport an original ambient-chart simplex using a locally proved ambient
coordinate formula. The final deck application supplies this formula internally. -/
theorem positiveDeck_admissible_of_localAmbient
    (hchart : letI := capFilledChartedSpace x d n hn
      ∀ (p q : SC01.Filled x d n), q ∈ (extChartAt (𝓡∂4) p).source →
      ∃ (r : SC01.Filled x d n) (V : Set E4) (G : E4 → E4),
        IsOpen V ∧ extChartAt (𝓡∂4) p q ∈ V ∧
        capFilledPositiveDeck x d n q ∈ (extChartAt (𝓡∂4) r).source ∧
        ContDiffOn ℝ ∞ G V ∧
        ∀ y ∈ (extChartAt (𝓡∂4) p).source,
          capFilledPositiveDeck x d n y ∈ (extChartAt (𝓡∂4) r).source →
          extChartAt (𝓡∂4) p y ∈ V →
          extChartAt (𝓡∂4) r (capFilledPositiveDeck x d n y) =
            G (extChartAt (𝓡∂4) p y))
    (m : SimplexCategoryᵒᵖ) (s : (SC20Actual.filledSingular x d n).obj m)
    (hs : letI := capFilledChartedSpace x d n hn
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) m s) :
    letI := capFilledChartedSpace x d n hn
    SC20Actual.hasSmoothNeighborhood (𝓡∂4) m
      ((positiveSingularMap x d n hn).app m s) := by
  let := capFilledChartedSpace x d n hn
  let sigma := TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) m s
  intro z
  obtain ⟨p, U, hU, hz, hsrc, F, hF, hFs⟩ := hs z
  obtain ⟨r,V,G,hV,hzV,hPr,hG,hread⟩ := hchart p (sigma z) (hsrc z hz)
  let O : Set (StdSimplex ℝ (Fin (m.unop.len + 1))) :=
    (fun w => capFilledPositiveDeck x d n (sigma w)) ⁻¹' (extChartAt (𝓡∂4) r).source
  have hO : IsOpen O := (isOpen_extChartAt_source (I := 𝓡∂4) r).preimage
    ((capFilledPositiveDeck_continuous x d n hn).comp sigma.continuous)
  obtain ⟨W,hW,hWeq⟩ :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m.unop.len + 1))).isInducing.isOpen_iff.mp hO
  have hWP (w : StdSimplex ℝ (Fin (m.unop.len + 1)))
      (hw : (fun i => w.weights i) ∈ W) :
      capFilledPositiveDeck x d n (sigma w) ∈ (extChartAt (𝓡∂4) r).source := by
    change w ∈ O
    rw [← hWeq]
    exact hw
  have hzW : (fun i => z.weights i) ∈ W := by
    change z ∈ (fun t : StdSimplex ℝ (Fin (m.unop.len + 1)) => (t.weights : Fin (m.unop.len + 1) → ℝ)) ⁻¹' W
    rw [hWeq]
    exact hPr
  have hFc : ContinuousOn F U := fun a ha => (hF a ha).continuousAt.continuousWithinAt
  refine ⟨r,(U ∩ F ⁻¹' V) ∩ W,(hFc.isOpen_inter_preimage hU hV).inter hW,
    ⟨⟨hz,?_⟩,hzW⟩,?_,G ∘ F,?_,?_⟩
  · change F (fun i => z.weights i) ∈ V
    rw [hFs z hz]
    exact hzV
  · intro w hw
    rw [positiveSingularMap_apply]
    exact hWP w hw.2
  · intro a ha
    exact ((hG (F a) ha.1.2).contDiffAt (hV.mem_nhds ha.1.2)).contMDiffAt.comp a
      (hF a ha.1.1)
  · intro w hw
    change G (F (fun i => w.weights i)) = _
    rw [positiveSingularMap_apply, hFs w hw.1.1]
    apply (hread (sigma w) (hsrc w hw.1.1) (hWP w hw.2) ?_).symm
    have hv := hw.1.2
    change F (fun i => w.weights i) ∈ V at hv
    rwa [hFs w hw.1.1] at hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
