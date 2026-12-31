import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularWeightReadsTheHeightEvenAtTheBranchedAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothHeightAndRawEndReadingsServeEveryClock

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
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalTheSameRegularWeightReadsTheHeightEvenAtTheBranchedAxis
open scoped BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedBallCarriesTheSameHeightAndItsSmoothCutoff

universe u

/-- The physical clock, the lower cutoff and every frozen scalar ramp
all use the very same height throughout the given open set. -/
theorem every_high_normalized_ball_carries_the_same_height_and_its_smooth_cutoff :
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
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ j, ContDiff ℝ ∞ (q (Φ j))) →
    let hAmbient := actualCompletedHeight disk
    let b := aBase + 6
    ∀ (i : I) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
      (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
      ∀ O : Set X, IsOpen O →
      (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
      let T := fun z => hAmbient (proj i (α z))
      let w := fun z => tailCutoff ((aBase : ℝ) + 4) (T z)
      ContDiffOn ℝ ∞ T O ∧
      ContDiffOn ℝ ∞ w O ∧
      (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ O, (b : ℝ) ≤ T z → w z = 1) ∧
      (∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
        T z = hAmbient p.val ∧ w z = tailCutoff ((aBase : ℝ) + 4) (hAmbient p.val)) ∧
      ∀ j : ℕ,
        let Q := fun z => q (Φ j) (T z)
        ContDiffOn ℝ ∞ Q O ∧ ContDiffOn ℝ ∞ (fun z => 1 - Q z) O ∧
        ∀ R : X → ℝ, ContDiffOn ℝ ∞ R O →
          ContDiffOn ℝ ∞ (fun z => (1 - Q z) * R z + Q z) O := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P X I C χ ctr proj valid₀ hg aBase N Φ ha L j₀ θcut q hsafe hAmbient b
    i L₀ t α ht hα O ho hvalid T w
  have ha' : (1 : ℝ) ≤ (aBase : ℝ) := by exact_mod_cast ha
  have hT : ContDiffOn ℝ ∞ T O := by
    apply the_same_regular_weight_reads_the_height_even_at_the_branched_axis
      S hg i L₀ t α ht hα O ho
    intro z hz
    obtain ⟨hy, hh⟩ := hvalid z hz
    exact ⟨hy, lt_of_le_of_lt (by linarith only [ha'] : (2 : ℝ) ≤ (aBase : ℝ) + 1) hh⟩
  have hw : ContDiffOn ℝ ∞ w O :=
    (tailCutoff_contDiff ((aBase : ℝ) + 4)).comp_contDiffOn hT
  refine ⟨hT, hw, fun z _ => tailCutoff_bounds ((aBase : ℝ) + 4) (T z), ?_, ?_, ?_⟩
  · intro z _ hz
    refine tailCutoff_one ((aBase : ℝ) + 4) (T z) ?_
    dsimp only [b] at hz
    push_cast at hz
    linarith only [hz]
  · intro z _ p hp
    have he : T z = hAmbient p.val := congrArg hAmbient hp
    exact ⟨he, congrArg (tailCutoff ((aBase : ℝ) + 4)) he⟩
  · intro j Q
    have hQ : ContDiffOn ℝ ∞ Q O := (hsafe j).comp_contDiffOn hT
    have hsub : ContDiffOn ℝ ∞ (fun z => 1 - Q z) O := contDiffOn_const.sub hQ
    exact ⟨hQ, hsub, fun _ hR => (hsub.mul hR).add hQ⟩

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
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), 1 ≤ aBase →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ j, ContDiff ℝ ∞ (q (Φ j))) →
    let hAmbient := actualCompletedHeight disk
    let b := aBase + 6
    ∀ (i : I) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X), 0 < t →
      (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
      ∀ O : Set X, IsOpen O →
      (∀ z ∈ O, α z ∈ valid₀ i ∧ (aBase : ℝ) + 1 < hAmbient (proj i (α z))) →
      let T := fun z => hAmbient (proj i (α z))
      let w := fun z => tailCutoff ((aBase : ℝ) + 4) (T z)
      ContDiffOn ℝ ∞ T O ∧
      ContDiffOn ℝ ∞ w O ∧
      (∀ z ∈ O, w z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ O, (b : ℝ) ≤ T z → w z = 1) ∧
      (∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
        T z = hAmbient p.val ∧ w z = tailCutoff ((aBase : ℝ) + 4) (hAmbient p.val)) ∧
      ∀ j : ℕ,
        let Q := fun z => q (Φ j) (T z)
        ContDiffOn ℝ ∞ Q O ∧ ContDiffOn ℝ ∞ (fun z => 1 - Q z) O ∧
        ∀ R : X → ℝ, ContDiffOn ℝ ∞ R O →
          ContDiffOn ℝ ∞ (fun z => (1 - Q z) * R z + Q z) O := every_high_normalized_ball_carries_the_same_height_and_its_smooth_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryHighNormalizedBallCarriesTheSameHeightAndItsSmoothCutoff
