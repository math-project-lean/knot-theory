import KnotHolonomy.ProofExecution20261113.OriginalTwoTimeRaysAndTheClosedAxisDetermineTheUniformLimit
import KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder

noncomputable section

open Set Filter Manifold
open scoped _root_.Topology Manifold ContDiff EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
open OriginalTwoTimeRaysAndTheClosedAxisDetermineTheUniformLimit

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneKnotPoleMakesTheUniformEndLimitIndependentOfTheSpatialChartBounds

private theorem sphere_connected : PathConnectedSpace UnitS3 := by
  have hrank : 1 < Module.rank ℝ KnotHolonomy.Unknotting.SphereChart.E4 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank (0 : KnotHolonomy.Unknotting.SphereChart.E4)
      (r := 1) (by norm_num))

private theorem comparison_in_ball
    (x y : Model 3) (r A : ℝ) (hr : 0 < r)
    (hy : y ∈ Metric.ball x r) (f : Model 3 → ℝ)
    (hf : ∀ u ∈ Metric.ball x r,
      DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ A) :
    ‖f x - f y‖ ≤ A * ‖x - y‖ := by
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun u hu => (hf u hu).1) (fun u hu => (hf u hu).2) hy hx

private theorem local_decay
    (δ A B : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => A * Real.exp (-δ * t) * B) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ => δ * t) atTop atTop :=
    (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop hδ
  have he : Tendsto (fun t : ℝ => Real.exp (-(δ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa only [neg_mul, mul_zero, zero_mul] using (he.const_mul A).mul_const B

-- The chosen representative f can change with t. Only its values
-- at the two points in the chart are read.
private theorem local_comparison
    {Y : Type} [TopologicalSpace Y] (σ : Y → Model 3) (hσ : Continuous σ)
    (a : ℝ → Y → ℝ) (R δ : ℝ) (hδ : 0 < δ)
    (x : Y) (r Cx : ℝ) (hr : 0 < r)
    (hchart : ∀ t, R ≤ t → ∃ f : Model 3 → ℝ,
      (∀ y : Y, σ y ∈ Metric.ball (σ x) r → f (σ y) = a t y) ∧
      (∀ u ∈ Metric.ball (σ x) r,
        DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ Cx * Real.exp (-δ * t))) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun t => a t x - a t y) atTop (𝓝 0) := by
  have hnear : ∀ᶠ y in 𝓝 x, σ y ∈ Metric.ball (σ x) r :=
    (Metric.isOpen_ball.preimage hσ).mem_nhds (Metric.mem_ball_self hr)
  filter_upwards [hnear] with y hy
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_
    (local_decay δ Cx ‖σ x - σ y‖ hδ)
  filter_upwards [eventually_ge_atTop R] with t ht
  obtain ⟨f, hval, hf⟩ := hchart t ht
  have h := comparison_in_ball (σ x) (σ y) r (Cx * Real.exp (-δ * t)) hr hy f hf
  rw [hval x (Metric.mem_ball_self hr), hval y hy] at h
  exact h

private theorem lift_comparison
    {Z : Type} [TopologicalSpace Z] (O : Set Z) (hO : IsOpen O)
    (c : ℝ → Z → ℝ)
    (h : ∀ x : O, ∀ᶠ y in 𝓝 x,
      Tendsto (fun t => c t x.val - c t y.val) atTop (𝓝 0)) :
    ∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O →
      Tendsto (fun t => c t x - c t y) atTop (𝓝 0) := by
  intro x hx
  let X : O := ⟨x, hx⟩
  let U : Set O := {y | Tendsto (fun t => c t x - c t y.val) atTop (𝓝 0)}
  have hU : U ∈ 𝓝 X := h X
  have hV : Subtype.val '' U ∈ 𝓝 x :=
    hO.isOpenMap_subtype_val.image_mem_nhds hU
  filter_upwards [hV] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact fun _ => hz

private theorem positive_tail
    (c : ℝ → UnitS3 → ℝ) (R : ℝ)
    (h : TendstoUniformly c (fun _ => 1) atTop) :
    ∃ r₀ : ℝ, R ≤ r₀ ∧ ∀ t, r₀ ≤ t → ∀ x, 0 < 1 + c t x := by
  have he : ∀ᶠ t in atTop, ∀ x, dist (1 : ℝ) (c t x) < 1 :=
    Metric.tendstoUniformly_iff.mp h 1 zero_lt_one
  obtain ⟨r₀, hr⟩ := eventually_atTop.1 he
  refine ⟨max R r₀, le_max_left _ _, ?_⟩
  intro t ht x
  have hd := hr t ((le_max_right _ _).trans ht) x
  rw [Real.dist_eq] at hd
  linarith only [(abs_lt.mp hd).2]

theorem one_knot_pole_makes_the_uniform_end_limit_independent_of_the_spatial_chart_bounds :
    ∀ {K : Representative} {disk : ImmersedDisk K}
      (_G : Completion.Geometry disk) (e : Bool),
    let L := ASDGeometry.endKnot (K := K) e
    let O : Set UnitS3 := (range (fun z : Circle => L z))ᶜ
    let Y := EndBase K e
    let σ := fun y : Y => stereographic' 3 (L (1 : Circle)) y.val
    ∀ (c d : ℝ → UnitS3 → ℝ) (R δ C : ℝ), 0 < δ → 0 ≤ C →
    (∀ t, R ≤ t → Continuous (c t)) →
    (∀ t, R ≤ t → ∀ z ∉ O, c t z = 1) →
    (∀ x ∈ O, ∀ t, R ≤ t →
      HasDerivAt (fun s => c s x) (d t x) t ∧
      ‖d t x‖ ≤ C * Real.exp (-δ * t)) →
    (∀ x : Y, ∃ r Cx : ℝ, 0 < r ∧ 0 ≤ Cx ∧
      ∀ t, R ≤ t → ∃ f : Model 3 → ℝ,
        (∀ y : Y, σ y ∈ Metric.ball (σ x) r → f (σ y) = c t y.val) ∧
        (∀ u ∈ Metric.ball (σ x) r,
          DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ Cx * Real.exp (-δ * t))) →
    (∀ t, R ≤ t → ∀ x : UnitS3,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t)) ∧
    TendstoUniformly c (fun _ => 1) atTop ∧
    ∃ r₀ : ℝ, R ≤ r₀ ∧ ∀ t, r₀ ≤ t → ∀ x, 0 < 1 + c t x := by
  intro K disk G e L O Y σ c d R δ C hδ hC hc ha hd hchart
  letI : PathConnectedSpace UnitS3 := sphere_connected
  have hO : IsOpen O := (isCompact_range (show Continuous (fun z : Circle => L z) from map_continuous L)).isClosed.isOpen_compl
  have hproper : O ≠ univ := by
    intro heq
    have hp : L (1 : Circle) ∈ O := by
      rw [heq]
      exact mem_univ _
    exact hp ⟨1, rfl⟩
  have hσ : Continuous σ := by
    have h := the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder G e
    exact h.2.2.1.continuous
  have hnear : ∀ x : Y, ∀ᶠ y in 𝓝 x,
      Tendsto (fun t => c t x.val - c t y.val) atTop (𝓝 0) := by
    intro x
    obtain ⟨r, Cx, hr, _, hf⟩ := hchart x
    exact local_comparison σ hσ (fun t y => c t y.val) R δ hδ x r Cx hr hf
  have hlocal := lift_comparison O hO c hnear
  obtain ⟨_, hbound, hunif⟩ :=
    two_time_rays_and_the_closed_axis_determine_the_uniform_limit
      UnitS3 O hO hproper c d R δ C hδ hC hc ha hd hlocal
  exact ⟨hbound, hunif, positive_tail c R hunif⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
      (_G : Completion.Geometry disk) (e : Bool),
    let L := ASDGeometry.endKnot (K := K) e
    let O : Set UnitS3 := (range (fun z : Circle => L z))ᶜ
    let Y := EndBase K e
    let σ := fun y : Y => stereographic' 3 (L (1 : Circle)) y.val
    ∀ (c d : ℝ → UnitS3 → ℝ) (R δ C : ℝ), 0 < δ → 0 ≤ C →
    (∀ t, R ≤ t → Continuous (c t)) →
    (∀ t, R ≤ t → ∀ z ∉ O, c t z = 1) →
    (∀ x ∈ O, ∀ t, R ≤ t →
      HasDerivAt (fun s => c s x) (d t x) t ∧
      ‖d t x‖ ≤ C * Real.exp (-δ * t)) →
    (∀ x : Y, ∃ r Cx : ℝ, 0 < r ∧ 0 ≤ Cx ∧
      ∀ t, R ≤ t → ∃ f : Model 3 → ℝ,
        (∀ y : Y, σ y ∈ Metric.ball (σ x) r → f (σ y) = c t y.val) ∧
        (∀ u ∈ Metric.ball (σ x) r,
          DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ Cx * Real.exp (-δ * t))) →
    (∀ t, R ≤ t → ∀ x : UnitS3,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t)) ∧
    TendstoUniformly c (fun _ => 1) atTop ∧
    ∃ r₀ : ℝ, R ≤ r₀ ∧ ∀ t, r₀ ≤ t → ∀ x, 0 < 1 + c t x := one_knot_pole_makes_the_uniform_end_limit_independent_of_the_spatial_chart_bounds

end KnotHolonomy.ProofExecution20261113.OriginalOneKnotPoleMakesTheUniformEndLimitIndependentOfTheSpatialChartBounds
