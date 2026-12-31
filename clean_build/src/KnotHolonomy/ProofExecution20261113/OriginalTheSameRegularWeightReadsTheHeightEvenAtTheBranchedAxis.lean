import KnotHolonomy.ProofExecution20261113.OriginalTheIndividualPhysicalChartsAreLocalOnAnyOpenExterior

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open private completed_height_smooth_on_open_end openEnd_isOpenEmbedding from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularWeightReadsTheHeightEvenAtTheBranchedAxis

universe u

/-- The target condition places the inverse ordinary chart in its smooth domain.
The relevant end is chosen at the given point, separately for each chart value. -/
private theorem ordinary_height_at
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) (y : Model 4) :
    let c := extChartAt (𝓡 4) a
    let F := fun z => (c.symm z).val
    y ∈ c.target → 1 < actualCompletedHeight disk (F y) →
    ContDiffAt ℝ ∞ (actualCompletedHeight disk ∘ F) y := by
  intro c F hy hhigh
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨e, p, _, he⟩ := actual_completed_height_above_core_is_on_an_original_end
    disk 1 (by norm_num) (F y) hhigh
  let R := range (ASDGeometry.openEndMap (d := disk) e)
  have hR : IsOpen R := (openEnd_isOpenEmbedding G e).isOpen_range
  have hmem : F y ∈ R := ⟨p, he⟩
  have hval : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : ASDGeometry.Complement G => q.val) :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hinv : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm a y hy).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)
  have hF : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ F y :=
    hval.contMDiffAt.comp y hinv
  have hh := (completed_height_smooth_on_open_end G e (F y) hmem).contMDiffAt
    (hR.mem_nhds hmem)
  exact (hh.comp y hF).contDiffAt

/-- The full-axis time theorem applies on the open inverse image of the
strict end. Its scalar conclusion includes the axis itself. -/
private theorem branched_height_at
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hg : S.GeometryConditions)
    (s : Completion.Surface disk) (y : Model 4) :
    let G := S.completion
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let F := ASDGeometry.uniformizingMap G ν C
    y ∈ U → 1 < actualCompletedHeight disk (F y) →
    ContDiffAt ℝ ∞ (actualCompletedHeight disk ∘ F) y := by
  intro G C U F hy hhigh
  obtain ⟨e, p, hp, he⟩ := actual_completed_height_above_core_is_on_an_original_end
    disk 1 (by norm_num) (F y) hhigh
  let E := ASDGeometry.openEndMap (d := disk) e
  let D := U ∩ F ⁻¹' (E '' {w : UnitS3 × Completion.PositiveTime | 1 < w.2.val})
  obtain ⟨_, _, hOpen, hTime, _, _⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hg s e
  have hmem : y ∈ D := ⟨hy, p, hp, he⟩
  have hdiff : ContDiffOn ℝ ∞ (actualCompletedHeight disk ∘ F) D := hTime
  exact (hdiff y hmem).contDiffAt ((show IsOpen D from hOpen).mem_nhds hmem)

/-- The same scalar has smooth readings throughout every high normalized
window. The end and its inverse coordinates may vary with the point. -/
theorem the_same_regular_weight_reads_the_height_even_at_the_branched_axis :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (i : I) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
      (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
      ∀ O : Set X, IsOpen O →
      (∀ z ∈ O, α z ∈ valid₀ i ∧ 2 < actualCompletedHeight disk (proj i (α z))) →
      ContDiffOn ℝ ∞ (fun z => actualCompletedHeight disk (proj i (α z))) O := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P X I C χ ctr proj valid₀ hg i L₀ t α _ht hα O _ho hvalid
  have hαdiff : ContDiff ℝ ∞ (α : X → X) := by
    have heq : (α : X → X) =
        (L₀ : X → X) ∘ (fun z => L₀.symm (ctr i) + t • z) := funext hα
    rw [heq]
    exact L₀.contDiff.comp (contDiff_const.add (contDiff_id.const_smul t))
  intro z hz
  obtain ⟨hy, hhigh⟩ := hvalid z hz
  have hgt : 1 < actualCompletedHeight disk (proj i (α z)) :=
    lt_trans (by norm_num : (1 : ℝ) < 2) hhigh
  have htime : ContDiffAt ℝ ∞ (actualCompletedHeight disk ∘ proj i) (α z) := by
    cases i with
    | inl a => exact ordinary_height_at G a (α z) hy hgt
    | inr s => exact branched_height_at S hg s (α z) hy hgt
  exact (htime.comp z hαdiff.contDiffAt).contDiffWithinAt

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (i : I) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
      (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
      ∀ O : Set X, IsOpen O →
      (∀ z ∈ O, α z ∈ valid₀ i ∧ 2 < actualCompletedHeight disk (proj i (α z))) →
      ContDiffOn ℝ ∞ (fun z => actualCompletedHeight disk (proj i (α z))) O := the_same_regular_weight_reads_the_height_even_at_the_branched_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularWeightReadsTheHeightEvenAtTheBranchedAxis
