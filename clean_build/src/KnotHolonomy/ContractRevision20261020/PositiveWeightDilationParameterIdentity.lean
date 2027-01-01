import KnotHolonomy.ContractRevision20261020.PositiveWeightNormalDilationAxis

/-!
The actual normal-chart dilation intertwines with the same original end
parameter.  These are literal identities of maps, obtained from the original
chart inverse and original end injection.  No new flow or coordinate choice
is substituted for either map.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualNormalDilation_mem_domain
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (q : Model 4 × ℝ)
    (htarget : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2)) ∈
        C.chart.target) :
    actualNormalDilation G C side anchor q ∈ actualNormalEndDomain G C side := by
  refine ⟨C.chart.map_target htarget, ?_⟩
  change C.chart (C.chart.symm _) ∈ actualEndOpen G side
  rw [C.chart.right_inv htarget]
  exact ⟨actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2), rfl⟩

theorem actualNormalDilation_parameter_eq
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (q : Model 4 × ℝ)
    (htarget : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2)) ∈
        C.chart.target) :
    actualNormalEndParameter G C side anchor (actualNormalDilation G C side anchor q) =
      actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2) := by
  apply (actualOpenEnd_isOpenEmbedding G side).injective
  rw [actualNormalEndParameter_openEnd G C side anchor
    (actualNormalDilation_mem_domain G C side anchor q htarget)]
  exact C.chart.right_inv htarget

theorem actualNormalDilation_parameter_eventually
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (fun r => actualNormalEndParameter G C side anchor
      (actualNormalDilation G C side anchor (z, r))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => actualEndDilationParameter (actualNormalEndParameter G C side anchor z, r)) := by
  filter_upwards [actualNormalDilation_target_eventually G C side anchor hz] with r hr
  exact actualNormalDilation_parameter_eq G C side anchor (z, r) hr

/-- Smoothness of the unchanged end-valued map before the normal chart
inverse is applied; valid at each source parameter, with no time restriction. -/
theorem actualNormalDilation_end_contMDiffAt
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (q : Model 4 × ℝ)
    (hq : q.1 ∈ actualNormalEndDomain G C side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞
      (fun p : Model 4 × ℝ => ASDGeometry.openEndMap (d := d) side
        (actualEndDilationParameter (actualNormalEndParameter G C side anchor p.1, p.2))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hp : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ)
      (Completion.ambientEndModel.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Model 4 × ℝ => (actualNormalEndParameter G C side anchor p.1, p.2)) q := by
    have hfst : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Model 4) ∞
        (Prod.fst : Model 4 × ℝ → Model 4) q := contDiffAt_fst.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : Model 4 × ℝ → ℝ) q := contDiffAt_snd.contMDiffAt
    simpa only [Function.comp_def] using
      ((actualNormalEndParameter_contMDiffAt G C side anchor hq).comp q hfst).prodMk hsnd
  exact (actualOpenEnd_isImmersion G side).contMDiff.contMDiffAt.comp q
    (actualEndDilationParameter_contMDiff.contMDiffAt.comp q hp)

theorem actualNormalDilation_target_eventually_joint
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ∀ᶠ q : Model 4 × ℝ in 𝓝 (z, 0),
      ASDGeometry.openEndMap (d := d) side
        (actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2)) ∈
          C.chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hc := (actualNormalDilation_end_contMDiffAt G C side anchor (z, 0) hz).continuousAt
  apply hc.eventually
  apply C.chart.open_target.mem_nhds
  simpa only [actualEndDilationParameter, actualPositiveExponentialTime_zero,
    Prod.eta, actualNormalEndParameter_openEnd G C side anchor hz] using C.chart.map_source hz.1

theorem actualNormalDilation_parameter_eventually_joint
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (fun q : Model 4 × ℝ => actualNormalEndParameter G C side anchor
      (actualNormalDilation G C side anchor q)) =ᶠ[𝓝 (z, 0)]
      (fun q : Model 4 × ℝ => actualEndDilationParameter
        (actualNormalEndParameter G C side anchor q.1, q.2)) := by
  filter_upwards [actualNormalDilation_target_eventually_joint G C side anchor hz] with q hq
  exact actualNormalDilation_parameter_eq G C side anchor q hq

theorem actualNormalDilation_contDiffAt_of_target
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (q : Model 4 × ℝ)
    (hq : q.1 ∈ actualNormalEndDomain G C side)
    (htarget : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor q.1, q.2)) ∈
        C.chart.target) :
    ContDiffAt ℝ ∞ (actualNormalDilation G C side anchor) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds htarget)).comp q
    (actualNormalDilation_end_contMDiffAt G C side anchor q hq)).contDiffAt

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
