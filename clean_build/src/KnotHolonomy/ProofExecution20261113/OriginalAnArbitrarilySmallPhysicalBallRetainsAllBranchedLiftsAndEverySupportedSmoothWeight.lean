import KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
open private ordinary_window axis_window from
  KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace
open private physical_projection_domains normalized_coordinate_domain restrict_all_normalized_lifts
  compact_normalized_restriction from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
set_option maxHeartbeats 840000000
set_option maxRecDepth 140000

namespace KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallPhysicalBallRetainsAllBranchedLiftsAndEverySupportedSmoothWeight

universe u

/-- Shrink in physical coordinates so that transport of the *closed*
ball still lies inside the prescribed normalized open ball. -/
private theorem physical_radius
    (α : Model 4 ≃ₜ Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (c : Model 4) (r : ℝ) (ha : ∀ z, α z = c + L z) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall c ρ ⊆ α '' Metric.ball 0 r := by
  have hopen := α.isOpenMap (Metric.ball 0 r) Metric.isOpen_ball
  have hzero : α 0 = c := by
    rw [ha, map_zero, add_zero]
  have hmem : c ∈ α '' Metric.ball 0 r :=
    ⟨0, Metric.mem_ball_self hr, hzero⟩
  exact Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)

/-- Retain the restriction formula for every compact subset of the
window. The second application will isolate the actual weight support. -/
private theorem compact_subwindows
    {M : Type} [TopologicalSpace M] [T2Space M]
    (α : Model 4 ≃ₜ Model 4) (U O : Set (Model 4))
    (p : Model 4 → M) (c : Model 4) (ρ : ℝ) (Z : Set M)
    (hu : IsOpen U) (hp : ContinuousOn p U)
    (hρ : Metric.closedBall c ρ ⊆ α '' O)
    (hvalid : α '' O ⊆ U)
    (himage : Z ⊆ p '' Metric.closedBall c ρ)
    (hall : ∀ z ∈ U, p z ∈ Z → z ∈ Metric.closedBall c ρ) :
    let D := α ⁻¹' U
    let q := p ∘ α
    O ⊆ D ∧ ∀ W : Set M, IsCompact W → W ⊆ Z →
      let Y := D ∩ q ⁻¹' W
      IsCompact Y ∧ q '' Y = W ∧ Y ⊆ O := by
  intro D q
  let T := α.symm '' Metric.closedBall c ρ
  obtain ⟨hOD, _, hq, hT, hTO, hTD⟩ :=
    normalized_coordinate_domain α U O p c ρ hu hp hρ hvalid
  refine ⟨hOD, ?_⟩
  intro W hw hwz Y
  have hcut : Y = T ∩ q ⁻¹' W ∧ q '' Y = W :=
    restrict_all_normalized_lifts α U p c ρ Z W himage hall hwz hTD
  obtain ⟨hc, hs⟩ :=
    compact_normalized_restriction D T O q W hq hT hTO hTD hw hcut.1
  exact ⟨hc, hcut.2, hs⟩

/-- On the open ball the extension agrees locally with the coordinate
read. Its support is already closed inside the ball, so the other
points, including the sphere, all have a neighborhood of vanishing. -/
private theorem smooth_extension
    {M : Type} [TopologicalSpace M]
    (O D : Set (Model 4)) (q : Model 4 → M) (ψ : M → ℝ)
    (ho : IsOpen O) (hod : O ⊆ D)
    (hs : ContDiffOn ℝ ∞ (ψ ∘ q) O)
    (hc : IsCompact (D ∩ q ⁻¹' tsupport ψ))
    (hin : D ∩ q ⁻¹' tsupport ψ ⊆ O) :
    let φ := O.indicator (ψ ∘ q)
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ D ∩ q ⁻¹' tsupport ψ ∧
      ∀ z ∈ O, φ z = ψ (q z) := by
  classical
  intro φ
  have heq (z : Model 4) (hz : z ∈ O) : φ z = ψ (q z) :=
    indicator_of_mem hz _
  have hoff (z : Model 4) (hz : z ∉ O) : φ z = 0 :=
    indicator_of_notMem hz _
  have hsub : Function.support φ ⊆ D ∩ q ⁻¹' tsupport ψ := by
    intro z hz
    change φ z ≠ 0 at hz
    have hzo : z ∈ O := by
      by_contra hout
      exact hz (hoff z hout)
    have hn : q z ∈ Function.support ψ := by
      change ψ (q z) ≠ 0
      rw [← heq z hzo]
      exact hz
    exact ⟨hod hzo, subset_closure hn⟩
  have hts : tsupport φ ⊆ D ∩ q ⁻¹' tsupport ψ :=
    closure_minimal hsub hc.isClosed
  have hcompact : HasCompactSupport φ :=
    hc.of_isClosed_subset (isClosed_tsupport φ) hts
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hcompact, hts, heq⟩
  intro z
  by_cases hz : z ∈ O
  · have hagree : φ =ᶠ[𝓝 z] ψ ∘ q := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact heq y hy
    exact (hs.contDiffAt (ho.mem_nhds hz)).congr_of_eventuallyEq hagree
  · have hzero : z ∉ tsupport φ := fun h => hz (hin (hts h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hzero)

/-- Linear isometries preserve membership on both sides of the sphere. -/
private theorem extension_invariant
    (r : ℝ) (f : Model 4 → ℝ) (A : Model 4 ≃ₗᵢ[ℝ] Model 4)
    (h : ∀ z ∈ Metric.ball (0 : Model 4) r, f (A z) = f z) :
    let φ := (Metric.ball (0 : Model 4) r).indicator f
    ∀ z, φ (A z) = φ z := by
  intro φ z
  let O := Metric.ball (0 : Model 4) r
  have hmem : A z ∈ O ↔ z ∈ O := by
    simp only [O, Metric.mem_ball, dist_zero_right, A.norm_map]
  change O.indicator f (A z) = O.indicator f z
  by_cases hz : z ∈ O
  · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
    exact h z hz
  · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]

theorem the_actual_compact_window_lifts_wholly_inside_the_requested_normalized_ball_and_its_weight_extends_by_zero_smoothly :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    let Smooth := fun ψ : M → ℝ =>
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧ (∀ p, ψ p ∈ Icc (0:ℝ) 1) ∧
      ∀ s : Completion.Surface disk,
        let F := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν F
        let f := ψ ∘ ASDGeometry.uniformizingMap G ν F
        ContDiffOn ℝ ∞ f U ∧ ∀ i : ℤ, EqOn (f ∘ ASDAdjoint.deckCoordinates ν i) f U
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (α : X ≃ₜ X) (L : X ≃L[ℝ] X) (r : ℝ),
      let O := Metric.ball (0 : X) r
      let D₁ := α ⁻¹' valid i
      let π₁ := proj i ∘ α
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      (∀ z, α z = ctr i + L z) → 0 < r → α '' O ⊆ valid i →
      ∃ Z : Set M, base i ∈ interior Z ∧ IsCompact Z ∧
        let Y₀ := D₁ ∩ π₁ ⁻¹' Z
        IsCompact Y₀ ∧ π₁ '' Y₀ = Z ∧ Y₀ ⊆ O ∧
        ∀ ψ : M → ℝ, Smooth ψ → tsupport ψ ⊆ Z →
          ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
            tsupport φ ⊆ Y₀ ∧ π₁ '' tsupport φ ⊆ tsupport ψ ∧
            (∀ z ∈ O, φ z = ψ (π₁ z)) ∧
            ∀ (A : ℤ → X ≃ₗᵢ[ℝ] X),
              Sum.elim (fun _ : P => ∀ k z, A k z = z)
                (fun _ => ∀ k z, α (A k z) = ASDAdjoint.deckCoordinates ν k (α z)) i →
              ∀ k z, φ (A k z) = φ z := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj M X Smooth hG hν i α L r O D₁ π₁
    haxis ha hr hvalid
  obtain ⟨ρ, hρ, hball⟩ := physical_radius α L (ctr i) r ha hr
  have hin : Metric.closedBall (ctr i) ρ ⊆ valid i :=
    hball.trans hvalid
  have window :
      ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧ IsCompact (closure W) ∧
        closure W ⊆ proj i '' Metric.closedBall (ctr i) ρ ∧
        ∀ z ∈ valid i, proj i z ∈ closure W → z ∈ Metric.closedBall (ctr i) ρ := by
    cases i with
    | inl a =>
      exact ordinary_window G a ρ hρ hin
    | inr s =>
      exact axis_window S hG hν s ρ hρ (haxis s rfl) hin
  obtain ⟨W, hw, hb, hc, himage, hall⟩ := window
  let Z := closure W
  have hbZ : base i ∈ interior Z :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (hw.mem_nhds hb) subset_closure)
  obtain ⟨hu, hp⟩ := physical_projection_domains S i
  obtain ⟨hod, hcuts⟩ :=
    compact_subwindows α (valid i) O (proj i) (ctr i) ρ Z
      hu hp hball hvalid himage hall
  obtain ⟨hY, honto, hinside⟩ := hcuts Z hc (Set.Subset.refl _)
  refine ⟨Z, hbZ, hc, ?_⟩
  intro Y₀
  refine ⟨hY, honto, hinside, ?_⟩
  intro ψ hψ hsub
  have hcompact : IsCompact (tsupport ψ) :=
    hc.of_isClosed_subset (isClosed_tsupport ψ) hsub
  obtain ⟨hsmall, _, hsmallO⟩ := hcuts (tsupport ψ) hcompact hsub

  -- Work first on the physical domain. The complement chart reads
  -- the restriction through the open embedding of the complement.
  have hread (j : I) : ContDiffOn ℝ ∞ (ψ ∘ proj j) (valid j) := by
    cases j with
    | inl a =>
      let b := fun p : P => ψ p.val
      have hmb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b :=
        hψ.1.comp
          (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
      let e := extChartAt (𝓡 4) a
      have hchart : ContDiffOn ℝ ∞ (b ∘ e.symm) e.target :=
        (hmb.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
      exact hchart
    | inr s =>
      exact (hψ.2.2 s).1
  have hα : ContDiff ℝ ∞ (fun z => α z) := by
    have he : (fun z => α z) = fun z => ctr i + L z := funext ha
    rw [he]
    exact contDiff_const.add L.contDiff
  have hm : MapsTo α O (valid i) := fun _ hz => hod hz
  have hs : ContDiffOn ℝ ∞ (ψ ∘ π₁) O :=
    (hread i).comp hα.contDiffOn hm
  let φ := O.indicator (ψ ∘ π₁)
  obtain ⟨hdiff, hcs, hts, heq⟩ :=
    smooth_extension O D₁ π₁ ψ Metric.isOpen_ball hod hs hsmall hsmallO
  have htsY : tsupport φ ⊆ Y₀ := by
    intro z hz
    obtain ⟨hzD, hzψ⟩ := hts hz
    exact ⟨hzD, hsub hzψ⟩
  have hproject : π₁ '' tsupport φ ⊆ tsupport ψ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hts hz).2
  refine ⟨φ, hdiff, hcs, htsY, hproject, heq, ?_⟩
  intro A hA k
  apply extension_invariant r (ψ ∘ π₁) (A k)
  intro z hz
  have hv : α z ∈ valid i := hm hz
  change ψ (proj i (α (A k z))) = ψ (proj i (α z))
  cases i with
  | inl a =>
    have hid : ∀ k z, A k z = z := hA
    rw [hid k z]
  | inr s =>
    have hdeck : ∀ k z, α (A k z) = ASDAdjoint.deckCoordinates ν k (α z) := hA
    rw [hdeck k z]
    exact (hψ.2.2 s).2 k hv

end KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallPhysicalBallRetainsAllBranchedLiftsAndEverySupportedSmoothWeight
