import KnotHolonomy.ContractRevision20261020.PositiveWeightNormalDilation

/-!
The actual dilation field is tangent to the actual divisor.

The proof uses the supplied exact surface preimage identities of the original
end embeddings.  Reading the same time along the same dilation also gives its
exact derivative.  These are the geometric initial-value facts for the
radial cone/product argument.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

include G in
theorem actualEndDilation_preserves_surface (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∈ range (Completion.surfaceMap d))
    (s : ℝ) : ASDGeometry.openEndMap (d := d) side (actualEndDilationParameter (p, s)) ∈
      range (Completion.surfaceMap d) := by
  cases side with
  | false =>
      have hpre : p ∈ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d) := hp
      rw [G.innerOpenEnd_surface_preimage] at hpre
      change actualEndDilationParameter (p, s) ∈ Completion.innerOpenEnd d ⁻¹'
        range (Completion.surfaceMap d)
      rw [G.innerOpenEnd_surface_preimage]
      exact hpre
  | true =>
      have hpre : p ∈ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d) := hp
      rw [G.outerOpenEnd_surface_preimage] at hpre
      change actualEndDilationParameter (p, s) ∈ Completion.outerOpenEnd d ⁻¹'
        range (Completion.surfaceMap d)
      rw [G.outerOpenEnd_surface_preimage]
      exact hpre

theorem actualNormalEndParameter_time
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (actualNormalEndParameter G C side anchor z).2.val = actualNormalChartTime G C z := by
  have he := actualAttachedTime_openEnd_all d side
    (actualNormalEndParameter G C side anchor z)
  rw [actualNormalEndParameter_openEnd G C side anchor hz] at he
  exact he.symm

theorem actualNormalDilation_curve_hasDerivAt
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    HasDerivAt (fun s => actualNormalDilation G C side anchor (z, s))
      (actualNormalDilationField G C side anchor z) 0 := by
  exact ((actualNormalDilation_contDiffAt G C side anchor hz).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id 0))

theorem actualNormalDilation_target_eventually
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor z, s)) ∈
        C.chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞
      (fun s => ASDGeometry.openEndMap (d := d) side
        (actualEndDilationParameter (actualNormalEndParameter G C side anchor z, s))) :=
    (actualOpenEnd_isImmersion G side).contMDiff.comp
      (actualEndDilationParameter_contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have ht : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor z, 0)) ∈
        C.chart.target := by
    simp only [actualEndDilationParameter, actualPositiveExponentialTime_zero, Prod.eta,
      actualNormalEndParameter_openEnd G C side anchor hz]
    exact C.chart.map_source hz.1
  exact hc.continuous.continuousAt.eventually (C.chart.open_target.mem_nhds ht)

/-- The ordinary smooth generator has zero normal component on the original
divisor, for every cone order.  No angular resonance argument is needed. -/
theorem actualNormalDilationField_axis_tangent
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) (haxis : z 2 = 0 ∧ z 3 = 0) :
    ASDGeometry.normalProjection (actualNormalDilationField G C side anchor z) = 0 := by
  have hsurf : C.chart z ∈ range (Completion.surfaceMap d) :=
    (C.surface_iff z hz.1).mpr haxis
  have hp : ASDGeometry.openEndMap (d := d) side
      (actualNormalEndParameter G C side anchor z) ∈ range (Completion.surfaceMap d) := by
    rw [actualNormalEndParameter_openEnd G C side anchor hz]
    exact hsurf
  have hzero : (fun s => ASDGeometry.normalProjection
      (actualNormalDilation G C side anchor (z, s))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [actualNormalDilation_target_eventually G C side anchor hz] with s hs
    apply actualNormalProjection_eq_zero_of_coords
    apply (C.surface_iff _ (C.chart.map_target hs)).mp
    change C.chart (C.chart.symm _) ∈ range (Completion.surfaceMap d)
    rw [C.chart.right_inv hs]
    exact actualEndDilation_preserves_surface G side _ hp s
  exact (ASDGeometry.normalProjection.hasFDerivAt.comp_hasDerivAt 0
    (actualNormalDilation_curve_hasDerivAt G C side anchor hz)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : Model 2)).congr_of_eventuallyEq hzero)

theorem actualNormalDilation_time_eventually
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (fun s => actualNormalChartTime G C (actualNormalDilation G C side anchor (z, s)))
      =ᶠ[𝓝 (0 : ℝ)] (fun s => actualNormalChartTime G C z * Real.exp s) := by
  filter_upwards [actualNormalDilation_target_eventually G C side anchor hz] with s hs
  change actualAttachedTime d (C.chart (C.chart.symm _)) = _
  rw [C.chart.right_inv hs, actualAttachedTime_openEnd_all]
  change (actualNormalEndParameter G C side anchor z).2.val * Real.exp s = _
  rw [actualNormalEndParameter_time G C side anchor hz]

/-- The actual t∂t generator differentiates the literal time to that same time. -/
theorem actualNormalDilationField_time_derivative
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    fderiv ℝ (actualNormalChartTime G C) z
      (actualNormalDilationField G C side anchor z) = actualNormalChartTime G C z := by
  have ht : 0 < actualNormalChartTime G C z := by
    rw [← actualNormalEndParameter_time G C side anchor hz]
    exact (actualNormalEndParameter G C side anchor z).2.property
  have htime := (actualNormalChartTime_contDiffAt G C hz.1 ht).differentiableAt (by simp)
  have hcurve := actualNormalDilation_curve_hasDerivAt G C side anchor hz
  have hbase := actualNormalDilation_zero G C side anchor hz
  have hd := htime.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hbase.symm
  have hexp : HasDerivAt (fun s => actualNormalChartTime G C z * Real.exp s)
      (actualNormalChartTime G C z) 0 := by
    simpa only [Real.exp_zero, mul_one] using
      (Real.hasDerivAt_exp 0).const_mul (actualNormalChartTime G C z)
  exact hd.unique (hexp.congr_of_eventuallyEq
    (actualNormalDilation_time_eventually G C side anchor hz))

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
