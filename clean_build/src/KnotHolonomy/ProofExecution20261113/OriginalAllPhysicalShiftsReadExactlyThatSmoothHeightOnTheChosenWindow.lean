import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterHasOneSmoothHeightAcrossItsEntireAxis
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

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

open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheSamePhysicalCenterHasOneSmoothHeightAcrossItsEntireAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalShiftsReadExactlyThatSmoothHeightOnTheChosenWindow

universe u

theorem all_physical_shifts_read_exactly_that_smooth_height_on_the_chosen_window :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let above := fun (j : I) (z : Model 4) (q : P) =>
      Sum.elim (fun a : P => (coord a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (chartAt s),
          ASDAdjoint.coverPoint ν (chartAt s) ⟨z, hz⟩ = q) j
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    ∀ θ : P → ℝ × EndBase K e,
      (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ (i : I) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      base i ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) →
      actualCompletedHeight disk (base i) ∈ Icc (3 : ℝ) 4 →
      (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) →
      ∃ O : Set (Model 4), ∃ s : Model 4 → ℝ,
        IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
        ContDiffOn ℝ ∞ s O ∧ MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
        s 0 = actualCompletedHeight disk (base i) ∧
        (∀ z ∈ O, ∀ p, above i (α z) p → s z = actualCompletedHeight disk p.val) ∧
        (∀ p ∈ nativeEndRegion G e, (θ p).1 = actualCompletedHeight disk p.val) ∧
        ∀ T : Set (Model 4), T ⊆ O →
        ∀ W : Set (Model 4), W ⊆ T →
        ∀ Q : Model 4 → P, MapsTo Q W (nativeEndRegion G e) →
          (∀ z ∈ W, above i (α z) (Q z)) →
        ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
          let π₀ := fun (n : ℕ) (z : Model 4) =>
            ((θ (Q z)).1 + ((t₀ n - 3 : ℕ) : ℝ), (θ (Q z)).2)
          ∀ n z, z ∈ W → (π₀ n z).1 = s z + (t₀ n : ℝ) - 3 := by
  intro K disk ν omega S hGeom hν e G P I chartAt base ctr coord above
    c hc θ hθ i L t α hα hnormal hend htime htarget
  obtain ⟨O, s, hO, hzero, hsize, hdiff, hband, hs0, hread⟩ :=
    the_same_physical_center_has_one_smooth_height_across_its_entire_axis
      S hGeom hν e i L t α hα hnormal hend htime htarget
  have hpoint : ∀ p ∈ nativeEndRegion G e,
      (θ p).1 = actualCompletedHeight disk p.val := by
    intro p hp
    obtain ⟨x, hx⟩ := c.surjective ⟨p, hp⟩
    have hxp : (c x).val = p := congrArg Subtype.val hx
    have hval : (c x).val.val = canonicalEndPoint (disk := disk) e x := hc.1 x
    rw [← hxp, hθ x, hval]
    unfold canonicalEndPoint
    exact (actualCompletedHeight_openEnd disk e
      (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)).symm
  refine ⟨O, s, hO, hzero, hsize, hdiff, hband, hs0, hread, hpoint, ?_⟩
  intro T hT W hW Q hQ habove t₀ ht π₀ n z hz
  have hzo : z ∈ O := hT (hW hz)
  have htimeQ : (θ (Q z)).1 = s z :=
    (hpoint (Q z) (hQ hz)).trans (hread z hzo (Q z) (habove z hz)).symm
  change (θ (Q z)).1 + ((t₀ n - 3 : ℕ) : ℝ) = s z + (t₀ n : ℝ) - 3
  rw [htimeQ, Nat.cast_sub (ht n), Nat.cast_ofNat, ← add_sub_assoc]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let above := fun (j : I) (z : Model 4) (q : P) =>
      Sum.elim (fun a : P => (coord a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (chartAt s),
          ASDAdjoint.coverPoint ν (chartAt s) ⟨z, hz⟩ = q) j
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    ∀ θ : P → ℝ × EndBase K e,
      (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ (i : I) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      base i ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) →
      actualCompletedHeight disk (base i) ∈ Icc (3 : ℝ) 4 →
      (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) →
      ∃ O : Set (Model 4), ∃ s : Model 4 → ℝ,
        IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
        ContDiffOn ℝ ∞ s O ∧ MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
        s 0 = actualCompletedHeight disk (base i) ∧
        (∀ z ∈ O, ∀ p, above i (α z) p → s z = actualCompletedHeight disk p.val) ∧
        (∀ p ∈ nativeEndRegion G e, (θ p).1 = actualCompletedHeight disk p.val) ∧
        ∀ T : Set (Model 4), T ⊆ O →
        ∀ W : Set (Model 4), W ⊆ T →
        ∀ Q : Model 4 → P, MapsTo Q W (nativeEndRegion G e) →
          (∀ z ∈ W, above i (α z) (Q z)) →
        ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
          let π₀ := fun (n : ℕ) (z : Model 4) =>
            ((θ (Q z)).1 + ((t₀ n - 3 : ℕ) : ℝ), (θ (Q z)).2)
          ∀ n z, z ∈ W → (π₀ n z).1 = s z + (t₀ n : ℝ) - 3 := all_physical_shifts_read_exactly_that_smooth_height_on_the_chosen_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalShiftsReadExactlyThatSmoothHeightOnTheChosenWindow
