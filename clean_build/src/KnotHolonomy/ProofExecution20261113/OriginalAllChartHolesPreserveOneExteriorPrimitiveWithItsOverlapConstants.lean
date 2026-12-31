import KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus
import KnotHolonomy.ProofExecution20261113.OriginalAContinuousExteriorPlacementKeepsExactlyTheChartIncrements

noncomputable section
open Set Filter
open scoped Classical _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllChartHolesPreserveOneExteriorPrimitiveWithItsOverlapConstants

universe u v w

private theorem difference_constant_on_overlap (A : Set E4) (hc : IsConnected A)
    (F h : E4 → ℝ) (he : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) :
    ∃ c : ℝ, ∀ x ∈ A, h x = F x + c := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  let d : E4 → ℝ := fun x => h x - F x
  have hlocal : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, d y = d x := by
    intro x hx
    filter_upwards [he x hx] with y hy
    change h y - F y = h x - F x
    exact sub_eq_sub_iff_sub_eq_sub.mp hy
  let S : Set E4 := {x | d x = d x₀}
  have hcover : A ⊆ interior S ∪ interior Sᶜ := by
    intro x hx
    by_cases heq : d x = d x₀
    · left
      apply mem_interior_iff_mem_nhds.mpr
      exact (hlocal x hx).mono fun _ hy => hy.trans heq
    · right
      apply mem_interior_iff_mem_nhds.mpr
      exact (hlocal x hx).mono fun _ hy hmem => heq (hy.symm.trans hmem)
  have hdisj : Disjoint (interior S) (interior Sᶜ) := by
    exact Set.disjoint_left.mpr fun _ hu hv => (interior_subset hv) (interior_subset hu)
  have hbase : (A ∩ interior S).Nonempty :=
    ⟨x₀, hx₀, mem_interior_iff_mem_nhds.mpr (hlocal x₀ hx₀)⟩
  have hsub : A ⊆ interior S :=
    hc.isPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
      hdisj hcover hbase
  refine ⟨d x₀, ?_⟩
  intro x hx
  have hxS : x ∈ S := interior_subset (hsub hx)
  have heq : h x - F x = d x₀ := hxS
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

private theorem unit_ball_simply_connected :
    IsSimplyConnected (Metric.ball (0 : E4) 1) := by
  let _ : ContractibleSpace ↥(Metric.ball (0 : E4) 1) :=
    (convex_ball (0 : E4) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(Metric.ball (0 : E4) 1))

theorem all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants :
  ∀ {κ : Type u} [Finite κ] (e : κ → OpenPartialHomeomorph E4 E4) (a b : κ → ℝ),
    (∀ i, 0 < a i ∧ a i < b i) →
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) →
    let K : κ → Set E4 := fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : κ → Set E4 := fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, K i
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    ∀ {ι : Type v} {Y : Type w} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : E4 → ℝ, (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ i, IsConnected (U ∩ V i) ∧ ∀ h : E4 → ℝ,
          (∀ x ∈ U ∩ V i, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) →
          ∃ c : ℝ, ∀ x ∈ U ∩ V i, h x = F x + c := by
  intro κ _ e a b hr hs K V U hv hd ι Y _ g hg O p ho hcover hdiff
  obtain ⟨hu, hopen, hfill, hoverlap⟩ :=
    OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus.every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus
      e a b hr hs hv hd
  have hub : U ⊆ Metric.ball (0 : E4) 1 := fun _ hx => hx.1
  have hsc : ∀ i, IsSimplyConnected (U ∩ V i) := fun i => (hoverlap i).2.1
  obtain ⟨F, hF⟩ :=
    OriginalAContinuousExteriorPlacementKeepsExactlyTheChartIncrements.a_continuous_exterior_placement_keeps_exactly_the_chart_increments
      (Metric.ball (0 : E4) 1) U V Metric.isOpen_ball unit_ball_simply_connected
      hu hub hopen hv hd hfill hsc g hg O p ho hcover hdiff
  refine ⟨F, hF, ?_⟩
  intro i
  have hc : IsConnected (U ∩ V i) := (hoverlap i).2.2
  exact ⟨hc, difference_constant_on_overlap (U ∩ V i) hc F⟩

private theorem checkedExpected :
  ∀ {κ : Type u} [Finite κ] (e : κ → OpenPartialHomeomorph E4 E4) (a b : κ → ℝ),
    (∀ i, 0 < a i ∧ a i < b i) →
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) →
    let K : κ → Set E4 := fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : κ → Set E4 := fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, K i
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    ∀ {ι : Type v} {Y : Type w} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : E4 → ℝ, (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ i, IsConnected (U ∩ V i) ∧ ∀ h : E4 → ℝ,
          (∀ x ∈ U ∩ V i, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) →
          ∃ c : ℝ, ∀ x ∈ U ∩ V i, h x = F x + c := all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalAllChartHolesPreserveOneExteriorPrimitiveWithItsOverlapConstants
