import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected

noncomputable section
open Set Filter
open scoped Classical _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
  (positiveAnnulus the_actual_positive_annuli_are_simply_connected)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus

universe u

private theorem finite_exterior {κ : Type u} [Finite κ] (B : Set E4)
    (K V : κ → Set E4) (hB : IsOpen B) (hc : ∀ i, IsCompact (K i))
    (hk : ∀ i, K i ⊆ V i) (hv : ∀ i, V i ⊆ B)
    (hd : Pairwise (fun i j => Disjoint (V i) (V j))) :
    IsOpen (B \ ⋃ i, K i) ∧
    B ⊆ (B \ ⋃ i, K i) ∪ ⋃ i, V i ∧
    ∀ i, (B \ ⋃ j, K j) ∩ V i = V i \ K i := by
  have hclosed : IsClosed (⋃ i, K i) :=
    isClosed_iUnion_of_finite fun i => (hc i).isClosed
  refine ⟨hB.sdiff hclosed, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, hk i hi⟩)
    · exact Or.inl ⟨hx, h⟩
  · intro i
    ext x
    constructor
    · rintro ⟨⟨_, hx⟩, hi⟩
      exact ⟨hi, fun h => hx (mem_iUnion.mpr ⟨i, h⟩)⟩
    · rintro ⟨hi, hki⟩
      refine ⟨⟨hv i hi, ?_⟩, hi⟩
      intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · subst j
        exact hki hj
      · exact Set.disjoint_left.mp (hd hij) hi (hk j hj)

private theorem one_chart_difference (e : OpenPartialHomeomorph E4 E4)
    (a b : ℝ) (hab : a < b) (hs : Metric.ball (0 : E4) b ⊆ e.source) :
    (e '' Metric.ball (0 : E4) b) \ (e '' Metric.closedBall (0 : E4) a) =
      e '' positiveAnnulus a b := by
  have hsmall : Metric.closedBall (0 : E4) a ⊆ Metric.ball (0 : E4) b :=
    Metric.closedBall_subset_ball hab
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    have hlow : a < ‖z‖ := by
      apply lt_of_not_ge
      intro h
      apply hn
      exact ⟨z, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using h), rfl⟩
    have hhigh : ‖z‖ < b := by
      simpa only [dist_zero_right] using Metric.mem_ball.mp hz
    exact ⟨z, ⟨hlow, hhigh⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzB : z ∈ Metric.ball (0 : E4) b :=
      Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2)
    refine ⟨⟨z, hzB, rfl⟩, ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwz : w = z := e.injOn (hs (hsmall hw)) (hs hzB) heq
    subst w
    have hle : ‖z‖ ≤ a := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp hw
    exact (not_lt_of_ge hle) hz.1

private theorem simply_connected_chart_annulus (e : OpenPartialHomeomorph E4 E4)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hs : Metric.ball (0 : E4) b ⊆ e.source) :
    IsSimplyConnected (e '' positiveAnnulus a b) := by
  have hsub : positiveAnnulus a b ⊆ e.source := by
    intro z hz
    apply hs
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2)
  let f : ↥(positiveAnnulus a b) ≃ₜ ↥(e '' positiveAnnulus a b) :=
    e.homeomorphOfImageSubsetSource hsub rfl
  have hsc : IsSimplyConnected (positiveAnnulus a b) :=
    (the_actual_positive_annuli_are_simply_connected a b ha hab).2
  exact f.toHomotopyEquiv.simplyConnectedSpace_iff.mp hsc.simplyConnectedSpace

theorem every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus :
  ∀ {κ : Type u} [Finite κ] (e : κ → OpenPartialHomeomorph E4 E4) (a b : κ → ℝ),
    (∀ i, 0 < a i ∧ a i < b i) →
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) →
    let K : κ → Set E4 := fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : κ → Set E4 := fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, K i
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    IsOpen U ∧ (∀ i, IsOpen (V i)) ∧ Metric.ball (0 : E4) 1 ⊆ U ∪ ⋃ i, V i ∧
      ∀ i, U ∩ V i = e i '' positiveAnnulus (a i) (b i) ∧
        IsSimplyConnected (U ∩ V i) ∧ IsConnected (U ∩ V i) := by
  intro κ _ e a b hr hs K V U hv hd
  have hsmall : ∀ i, Metric.closedBall (0 : E4) (a i) ⊆ Metric.ball (0 : E4) (b i) :=
    fun i => Metric.closedBall_subset_ball (hr i).2
  have hk : ∀ i, K i ⊆ V i := fun i => Set.image_mono (hsmall i)
  have hc : ∀ i, IsCompact (K i) := by
    intro i
    exact (isCompact_closedBall (0 : E4) (a i)).image_of_continuousOn
      ((e i).continuousOn.mono ((hsmall i).trans (hs i)))
  have ho : ∀ i, IsOpen (V i) :=
    fun i => (e i).isOpen_image_of_subset_source Metric.isOpen_ball (hs i)
  obtain ⟨hu, hcover, hdiff⟩ :=
    finite_exterior (Metric.ball (0 : E4) 1) K V Metric.isOpen_ball hc hk hv hd
  refine ⟨hu, ho, hcover, ?_⟩
  intro i
  have heq : U ∩ V i = e i '' positiveAnnulus (a i) (b i) :=
    (hdiff i).trans (one_chart_difference (e i) (a i) (b i) (hr i).2 (hs i))
  have hsc : IsSimplyConnected (U ∩ V i) := by
    rw [heq]
    exact simply_connected_chart_annulus (e i) (a i) (b i) (hr i).1 (hr i).2 (hs i)
  exact ⟨heq, hsc, hsc.isPathConnected.isConnected⟩

private theorem checkedExpected :
  ∀ {κ : Type u} [Finite κ] (e : κ → OpenPartialHomeomorph E4 E4) (a b : κ → ℝ),
    (∀ i, 0 < a i ∧ a i < b i) →
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) →
    let K : κ → Set E4 := fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : κ → Set E4 := fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, K i
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    IsOpen U ∧ (∀ i, IsOpen (V i)) ∧ Metric.ball (0 : E4) 1 ⊆ U ∪ ⋃ i, V i ∧
      ∀ i, U ∩ V i = e i '' positiveAnnulus (a i) (b i) ∧
        IsSimplyConnected (U ∩ V i) ∧ IsConnected (U ∩ V i) := every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus
