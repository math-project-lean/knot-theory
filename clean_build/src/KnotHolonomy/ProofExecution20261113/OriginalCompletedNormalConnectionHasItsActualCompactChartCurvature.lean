import KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature

local notation "E" => Model 2
local notation "A1" => (Model 2 →L[ℝ] ℝ)
local notation "chart" => CompletionOrientedNormalFrame.surfaceChart
local notation "connection" => CompletionScalarNormalReadout.chartConnection

/-- The compact extension's actual cutoff. The outer closed ball is required
to stay inside the source of the chosen chart, not merely inside its closure. -/
structure ChartNormalCutoff (O : Set E) (x : E) where
  bump : ContDiffBump x
  contained : Metric.closedBall x bump.rOut ⊆ O

private theorem chartNormalCutoff_nonempty {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) : Nonempty (ChartNormalCutoff O x) := by
  obtain ⟨ε, hε, hOε⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let b : ContDiffBump x :=
    ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hhalf : ε / 2 < ε := by linarith
  exact ⟨⟨b, (Metric.closedBall_subset_ball hhalf).trans hOε⟩⟩

/-- Fix the original completed surface and its actual normal-frame chart.
The center is not required to be the distinguished origin of that chart. -/
def actualCutoff {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    ChartNormalCutoff (chart d a).source x :=
  Classical.choice (chartNormalCutoff_nonempty (chart d a).open_source hx)

/-- Whole-model extension of the same B166 coefficient. Junk chart values are
multiplied by zero; no smooth extension of these values is assumed. -/
def actualPotential {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    E → A1 :=
  fun y => (actualCutoff d a x hx).bump y • connection d a y

theorem actualPotential_full_value {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    actualPotential d a x hx =
      (fun y => (actualCutoff d a x hx).bump y • connection d a y) :=
  rfl

/-- Alternation of the ordinary derivative of the actual one-form, evaluated
on two ordered constant test directions. -/
def orderedCurl (A : E → A1) (y u v : E) : ℝ :=
  fderiv ℝ A y u v - fderiv ℝ A y v u

def actualCurvature {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    E → E → E → ℝ :=
  orderedCurl (actualPotential d a x hx)

theorem actualCurvature_full_value {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    actualCurvature d a x hx =
      (fun y u v => fderiv ℝ (actualPotential d a x hx) y u v -
        fderiv ℝ (actualPotential d a x hx) y v u) :=
  rfl

theorem actualCore_subset_originalChart {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    Metric.ball x (actualCutoff d a x hx).bump.rIn ⊆ (chart d a).source := by
  intro y hy
  let b : ContDiffBump x := (actualCutoff d a x hx).bump
  have hy' : dist y x < b.rIn := Metric.mem_ball.mp hy
  exact (actualCutoff d a x hx).contained
    (Metric.mem_closedBall.mpr (hy'.trans b.rIn_lt_rOut).le)

private theorem bumpProduct_eventually_zero {x y : E} (b : ContDiffBump x)
    (A : E → A1) (hy : y ∉ tsupport (b : E → ℝ)) :
    (fun z => b z • A z) =ᶠ[𝓝 y] (0 : E → A1) := by
  have hb : (b : E → ℝ) =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hy
  filter_upwards [hb] with z hz
  change b z • A z = 0
  have hzero : b z = 0 := hz
  rw [hzero, zero_smul]

private theorem bumpProduct_support {x : E} (b : ContDiffBump x)
    (A : E → A1) :
    tsupport (fun y => b y • A y) ⊆ tsupport (b : E → ℝ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  exact hy (bumpProduct_eventually_zero b A hn).self_of_nhds

private theorem bumpProduct_smooth {x : E} (b : ContDiffBump x)
    (A : E → A1) {O : Set E} (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O)
    (hb : tsupport (b : E → ℝ) ⊆ O) :
    ContDiff ℝ ∞ (fun y => b y • A y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport (b : E → ℝ)
  · exact b.contDiff.contDiffAt.smul (hA.contDiffAt (hO.mem_nhds (hb hy)))
  · exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : E → A1) y).congr_of_eventuallyEq
      (bumpProduct_eventually_zero b A hy)

theorem actualPotential_smooth {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    ContDiff ℝ ∞ (actualPotential d a x hx) := by
  refine bumpProduct_smooth _ _ (chart d a).open_source
    (CompletionScalarNormalReadout.chartConnection_smoothOn d a) ?_
  simpa only [ContDiffBump.tsupport_eq] using (actualCutoff d a x hx).contained

theorem actualPotential_tsupport {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) :
    tsupport (actualPotential d a x hx) ⊆
      Metric.closedBall x (actualCutoff d a x hx).bump.rOut := by
  rw [← (actualCutoff d a x hx).bump.tsupport_eq]
  exact bumpProduct_support _ _

theorem actualPotential_core_germ {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source)
    {y : E} (hy : y ∈ Metric.ball x (actualCutoff d a x hx).bump.rIn) :
    actualPotential d a x hx =ᶠ[𝓝 y] connection d a := by
  have h := (actualCutoff d a x hx).bump.eventuallyEq_one_of_mem_ball hy
  filter_upwards [h] with z hz
  have hone : (actualCutoff d a x hx).bump z = 1 := hz
  change (actualCutoff d a x hx).bump z • connection d a z = connection d a z
  rw [hone, one_smul]

theorem actualCurvature_core {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source)
    {y : E} (hy : y ∈ Metric.ball x (actualCutoff d a x hx).bump.rIn)
    (u v : E) :
    actualCurvature d a x hx y u v = orderedCurl (connection d a) y u v := by
  have hD := (actualPotential_core_germ d a x hx hy).fderiv_eq (𝕜 := ℝ)
  simp only [actualCurvature, orderedCurl, hD]

private theorem derivative_tsupport (A : E → A1) :
    tsupport (fderiv ℝ A) ⊆ tsupport A := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have he : A =ᶠ[𝓝 y] (0 : E → A1) := notMem_tsupport_iff_eventuallyEq.mp hn
  exact hy (by rw [he.fderiv_eq]; simp)

private theorem orderedCurl_tsupport (A : E → A1) (u v : E) :
    tsupport (fun y => orderedCurl A y u v) ⊆ tsupport (fderiv ℝ A) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have hz : fderiv ℝ A y = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hy (by simp [orderedCurl, hz])

theorem actualCurvature_tsupport {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) (u v : E) :
    tsupport (fun y => actualCurvature d a x hx y u v) ⊆
      Metric.closedBall x (actualCutoff d a x hx).bump.rOut :=
  (orderedCurl_tsupport _ u v).trans
    ((derivative_tsupport _).trans (actualPotential_tsupport d a x hx))

private theorem orderedCurl_smooth {A : E → A1} (hA : ContDiff ℝ ∞ A)
    (u v : E) : ContDiff ℝ ∞ (fun y => orderedCurl A y u v) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ A) := (contDiff_infty_iff_fderiv.mp hA).2
  have hUV : ContDiff ℝ ∞ (fun y => fderiv ℝ A y u v) :=
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  have hVU : ContDiff ℝ ∞ (fun y => fderiv ℝ A y v u) :=
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact hUV.sub hVU

theorem actualCurvature_smooth {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source) (u v : E) :
    ContDiff ℝ ∞ (fun y => actualCurvature d a x hx y u v) :=
  orderedCurl_smooth (actualPotential_smooth d a x hx) u v

/-- Keep the two compact-support L² arguments in their generic normed-space
setting. This is also the operator-norm L² bound for the full derivative,
not a coordinatewise integrability replacement. -/
private theorem smooth_compact_pair_memLp
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) [IsLocallyFiniteMeasure μ]
    {A : V → F} {L : Set V} (hL : IsCompact L)
    (hA : ContDiff ℝ ∞ A) (hS : tsupport A ⊆ L)
    (hDS : tsupport (fderiv ℝ A) ⊆ L) :
    MemLp A 2 μ ∧ MemLp (fderiv ℝ A) 2 μ := by
  have hAc : HasCompactSupport A :=
    hL.of_isClosed_subset (isClosed_tsupport A) hS
  have hDc : HasCompactSupport (fderiv ℝ A) :=
    hL.of_isClosed_subset (isClosed_tsupport _) hDS
  have hD : Continuous (fderiv ℝ A) :=
    (contDiff_infty_iff_fderiv.mp hA).2.continuous
  constructor
  · exact hA.continuous.memLp_of_hasCompactSupport hAc
  · exact hD.memLp_of_hasCompactSupport hDc

/-- The same derivative is L², including all directions in the operator norm.
The measure may be the chart volume or a locally finite native chart density. -/
theorem actualPotential_and_derivative_memLp {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] :
    MemLp (actualPotential d a x hx) 2 μ ∧ MemLp (fderiv ℝ (actualPotential d a x hx)) 2 μ := by
  let A := actualPotential d a x hx
  have hA : ContDiff ℝ ∞ A := actualPotential_smooth d a x hx
  have hK : IsCompact (Metric.closedBall x (actualCutoff d a x hx).bump.rOut) :=
    isCompact_closedBall _ _
  have hS : tsupport A ⊆ Metric.closedBall x (actualCutoff d a x hx).bump.rOut :=
    actualPotential_tsupport d a x hx
  have hDS : tsupport (fderiv ℝ A) ⊆
      Metric.closedBall x (actualCutoff d a x hx).bump.rOut :=
    (derivative_tsupport A).trans hS
  exact smooth_compact_pair_memLp (V := E) (F := A1) (A := A) μ hK hA hS hDS

theorem actualCurvature_memLp {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (u v : E) :
    MemLp (fun y => actualCurvature d a x hx y u v) 2 μ := by
  have hK : IsCompact (Metric.closedBall x (actualCutoff d a x hx).bump.rOut) :=
    isCompact_closedBall _ _
  exact (actualCurvature_smooth d a x hx u v).continuous.memLp_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) (actualCurvature_tsupport d a x hx u v))

/-- Exact collar term of the exterior product rule. Even for a closed gauge
term it must not be discarded in the annulus where the bump varies. -/
theorem orderedCurl_cutoff_rule {A : E → A1} {ψ : E → ℝ} {y : E}
    (hψ : DifferentiableAt ℝ ψ y) (hA : DifferentiableAt ℝ A y) (u v : E) :
    orderedCurl (fun z => ψ z • A z) y u v =
      ψ y * orderedCurl A y u v +
        (fderiv ℝ ψ y u * A y v - fderiv ℝ ψ y v * A y u) := by
  rw [orderedCurl, fderiv_fun_smul hψ hA]
  simp only [orderedCurl, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem actualCutoff_curvature_product {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (x : E) (hx : x ∈ (chart d a).source)
    {y : E} (hy : y ∈ (chart d a).source) (u v : E) :
    let b := ((actualCutoff d a x hx).bump : E → ℝ)
    actualCurvature d a x hx y u v =
      b y * orderedCurl (connection d a) y u v +
        (fderiv ℝ b y u * connection d a y v -
          fderiv ℝ b y v * connection d a y u) := by
  let b : ContDiffBump x := (actualCutoff d a x hx).bump
  have hbSmooth : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  have hb : DifferentiableAt ℝ (b : E → ℝ) y :=
    hbSmooth.contDiffAt.differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (connection d a) y :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      ((chart d a).open_source.mem_nhds hy)).differentiableAt (by simp)
  exact orderedCurl_cutoff_rule (A := connection d a) (ψ := (b : E → ℝ)) hb hA u v

/-- The fixed output: the compact support and L² ingredients stay on each
original completed d and its actual normal-frame chart. The equality on the
inner ball is a germ equality, so it identifies curvature as well as values. -/
theorem the_original_completed_normal_connection_has_its_actual_compact_chart_curvature
    {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source) :
      ∃ ψ : ContDiffBump x,
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let Q : Model 2 → Model 2 → Model 2 → ℝ :=
          fun y u v => fderiv ℝ P y u v - fderiv ℝ P y v u
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        U ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        L ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, Q y u v = fderiv ℝ A y u v - fderiv ℝ A y v u) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => Q y u v) ∧
          tsupport (fun y => Q y u v) ⊆ L ∧ MemLp (fun y => Q y u v) 2 volume) := by
  obtain ⟨hP, hDP⟩ := actualPotential_and_derivative_memLp d a x hx volume
  refine ⟨(actualCutoff d a x hx).bump, actualCore_subset_originalChart d a x hx, (actualCutoff d a x hx).contained,
    actualPotential_smooth d a x hx, actualPotential_tsupport d a x hx, hP, hDP,
    ?_, ?_⟩
  · intro y hy
    exact ⟨actualPotential_core_germ d a x hx hy, actualCurvature_core d a x hx hy⟩
  · intro u v
    exact ⟨actualCurvature_smooth d a x hx u v, actualCurvature_tsupport d a x hx u v,
      actualCurvature_memLp d a x hx volume u v⟩


/-- The exact stock formula renames only its unused internal proof binder.
The original public theorem retains the named API and all quantifiers. -/
private theorem stock_formula_for_preserved_named_normal_chart_api :
    ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d)
      (x : Model 2) (_hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source),
      ∃ ψ : ContDiffBump x,
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let Q : Model 2 → Model 2 → Model 2 → ℝ :=
          fun y u v => fderiv ℝ P y u v - fderiv ℝ P y v u
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        U ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        L ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, Q y u v = fderiv ℝ A y u v - fderiv ℝ A y v u) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => Q y u v) ∧
          tsupport (fun y => Q y u v) ⊆ L ∧ MemLp (fun y => Q y u v) 2 volume) :=
  @the_original_completed_normal_connection_has_its_actual_compact_chart_curvature

/-- Check the converse from the exact stock formula with the original named
public binder available. -/
private theorem named_normal_chart_api_from_stock_formula
    {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source) :
      ∃ ψ : ContDiffBump x,
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let Q : Model 2 → Model 2 → Model 2 → ℝ :=
          fun y u v => fderiv ℝ P y u v - fderiv ℝ P y v u
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        U ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        L ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, Q y u v = fderiv ℝ A y u v - fderiv ℝ A y v u) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => Q y u v) ∧
          tsupport (fun y => Q y u v) ⊆ L ∧ MemLp (fun y => Q y u v) 2 volume) :=
  stock_formula_for_preserved_named_normal_chart_api
    (K := K) (d := d) (a := a) (x := x) (_hx := hx)

/-- A directed named public invocation, not a check of an altered API. -/
private theorem directed_named_public_normal_chart_invocation
    {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source) :
      ∃ ψ : ContDiffBump x,
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let Q : Model 2 → Model 2 → Model 2 → ℝ :=
          fun y u v => fderiv ℝ P y u v - fderiv ℝ P y v u
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        U ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        L ⊆ (CompletionOrientedNormalFrame.surfaceChart d a).source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, Q y u v = fderiv ℝ A y u v - fderiv ℝ A y v u) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => Q y u v) ∧
          tsupport (fun y => Q y u v) ⊆ L ∧ MemLp (fun y => Q y u v) 2 volume) :=
  the_original_completed_normal_connection_has_its_actual_compact_chart_curvature
    (K := K) (d := d) (a := a) (x := x) (hx := hx)

end KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature
