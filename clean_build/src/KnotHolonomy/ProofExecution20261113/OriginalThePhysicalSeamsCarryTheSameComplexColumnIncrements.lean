import KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus
import KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBlowupBallUsesTwoStarShapedPatchesAndOneOverlap
import KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime

noncomputable section
open Set Filter Function
open scoped Classical _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open private difference_constant_on_overlap glue_on_open_domain from KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis
open KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles
  (the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes)

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSeamsCarryTheSameComplexColumnIncrements

universe u v

private theorem unit_ball_simply_connected :
    IsSimplyConnected (Metric.ball (0 : E4) 1) := by
  let _ : ContractibleSpace ↥(Metric.ball (0 : E4) 1) :=
    (convex_ball (0 : E4) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(Metric.ball (0 : E4) 1))

private theorem all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants.{w} :
  ∀ {κ : Type u} [Finite κ] (e : κ → OpenPartialHomeomorph E4 E4) (a b : κ → ℝ),
    (∀ i, 0 < a i ∧ a i < b i) →
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) →
    let K : κ → Set E4 := fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : κ → Set E4 := fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, K i
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    ∀ {ι : Type v} {Y : Type w} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : E4 → (Additive (Units ℂ)), (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ i, IsConnected (U ∩ V i) ∧ ∀ h : E4 → (Additive (Units ℂ)),
          (∀ x ∈ U ∩ V i, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) →
          ∃ c : (Additive (Units ℂ)), ∀ x ∈ U ∩ V i, h x = F x + c := by
  intro κ _ e a b hr hs K V U hv hd ι Y _ g hg O p ho hcover hdiff
  obtain ⟨hu, hopen, hfill, hoverlap⟩ :=
    OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus.every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus
      e a b hr hs hv hd
  have hub : U ⊆ Metric.ball (0 : E4) 1 := fun _ hx => hx.1
  have hsc : ∀ i, IsSimplyConnected (U ∩ V i) := fun i => (hoverlap i).2.1
  obtain ⟨F, hF⟩ :=
    OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis.a_continuous_exterior_placement_keeps_exactly_the_chart_increments
      (Metric.ball (0 : E4) 1) U V Metric.isOpen_ball unit_ball_simply_connected
      hu hub hopen hv hd hfill hsc g hg O p ho hcover hdiff
  refine ⟨F, hF, ?_⟩
  intro i
  have hc : IsConnected (U ∩ V i) := (hoverlap i).2.2
  exact ⟨hc, difference_constant_on_overlap (U ∩ V i) hc F⟩

theorem every_continuous_placement_of_the_actual_exterior_has_the_required_primitive :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y
    ∀ {Y : Type u} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ {ι : Type v} (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ z in 𝓝 y, p i z - p j z = p i y - p j y) →
      ∃ F : E4 → (Additive (Units ℂ)), (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ y : ActualDoublePoint d,
          let V := (disjointDoublePointSites d y).chart ''
            Metric.ball (0 : E4) (disjointDoublePointSites d y).radius
          IsConnected (U ∩ V) ∧ ∀ h : E4 → (Additive (Units ℂ)),
            (∀ x ∈ U ∩ V, ∀ᶠ z in 𝓝 x, h z - h x = F z - F x) →
            ∃ c : (Additive (Units ℂ)), ∀ x ∈ U ∩ V, h x = F x + c := by
  intro K d U Y _ g hg ι O p ho hcover hdiff
  let e : Option (ActualDoublePoint d) → OpenPartialHomeomorph E4 E4 :=
    fun i => i.elim (punctureGeometry d).chart (fun y => (disjointDoublePointSites d y).chart)
  let a : Option (ActualDoublePoint d) → ℝ :=
    fun i => i.elim (punctureGeometry d).radius (gluingInnerRadius d)
  let b : Option (ActualDoublePoint d) → ℝ :=
    fun i => i.elim ((punctureGeometry d).radius + globalCollarWidth d)
      (fun y => (disjointDoublePointSites d y).radius)
  let C : Option (ActualDoublePoint d) → Set E4 :=
    fun i => e i '' Metric.closedBall (0 : E4) (a i)
  obtain ⟨hr, hs, hv, hd, heq, _⟩ :=
    the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes d
  change Metric.ball (0 : E4) 1 \ ⋃ i, C i = U at heq
  rw [← heq] at hg hcover ⊢
  obtain ⟨F, hF, hoverlap⟩ :=
    all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants
      e a b hr hs hv hd g hg O p ho hcover hdiff
  exact ⟨F, hF, fun y => hoverlap (some y)⟩

private theorem one_constant_connects_the_two_physical_blowup_primitives :
  ∀ b : ℝ, 0 < b →
    let H : Set LocalBlowup := {x | ‖realBlowdown x‖ < b}
    ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} (g : LocalBlowup → Y), ContinuousOn g H →
    ∀ (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ H, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : LocalBlowup → (Additive (Units ℂ)), ∀ i x, x ∈ H → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := by
  intro b hb H Y _ ι g hg O p ho hc hd
  let _ : LocallyPathConnectedSpace LocalBlowup :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ℂ) LocalBlowup
  let A := H ∩ northBlowupChart.source
  let B := H ∩ southBlowupChart.source
  obtain ⟨ha, hb', hu, hsa, hsb, hi⟩ :=
    OriginalThePhysicalBlowupBallUsesTwoStarShapedPatchesAndOneOverlap.the_physical_blowup_ball_uses_two_star_shaped_patches_and_one_overlap
      b hb
  change H = A ∪ B at hu
  have hopen : IsOpen H := by
    rw [hu]
    exact ha.union hb'
  let W : ι → Set LocalBlowup := fun i => H ∩ g ⁻¹' O i
  let f : ι → LocalBlowup → (Additive (Units ℂ)) := fun i x => p i (g x)
  have hw : ∀ i, IsOpen (W i) := fun i => hg.isOpen_inter_preimage hopen (ho i)
  have hall : H ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi'⟩ := hc x hx
    exact mem_iUnion.mpr ⟨i, show x ∈ H ∩ g ⁻¹' O i from ⟨hx, hi'⟩⟩
  have hdiff : ∀ i j x, x ∈ H → x ∈ W i → x ∈ W j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x := by
    intro i j x hx hi' hj
    change x ∈ H ∩ g ⁻¹' O i at hi'
    change x ∈ H ∩ g ⁻¹' O j at hj
    have ht : Tendsto g (𝓝 x) (𝓝 (g x)) := hg.continuousAt (hopen.mem_nhds hx)
    exact ht.eventually (hd i j (g x) hi'.2 hj.2)
  obtain ⟨F, hF⟩ := glue_on_open_domain A ha hsa W f hw
    (fun _ hx => hall hx.1) (fun i j x hx => hdiff i j x hx.1)
  obtain ⟨G, hG⟩ := glue_on_open_domain B hb' hsb W f hw
    (fun _ hx => hall hx.1) (fun i j x hx => hdiff i j x hx.1)
  have hagree : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, G y - G x = F y - F x := by
    intro x hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp (hall hx.1.1)
    filter_upwards [hG i x hx.2 hix, hF i x hx.1 hix] with y hy hy'
    exact hy.trans hy'.symm
  obtain ⟨c, hconst⟩ := difference_constant_on_overlap (A ∩ B) hi F G hagree
  let L : LocalBlowup → (Additive (Units ℂ)) := fun x => if x ∈ A then F x else G x - c
  have hLA : ∀ x ∈ A, L x = F x := by
    intro x hx
    exact ite_eq_left hx
  have hLB : ∀ x ∈ B, L x = G x - c := by
    intro x hx
    by_cases h : x ∈ A
    · rw [hLA x h, hconst x ⟨h, hx⟩, add_sub_cancel_right]
    · exact ite_eq_right h
  refine ⟨L, ?_⟩
  intro i x hx hix
  have hwx : x ∈ W i := ⟨hx, hix⟩
  change ∀ᶠ y in 𝓝 x, L y - L x = f i y - f i x
  rw [hu] at hx
  rcases hx with h | h
  · filter_upwards [ha.mem_nhds h, hF i x h hwx] with y hy hy'
    rw [hLA y hy, hLA x h]
    exact hy'
  · filter_upwards [hb'.mem_nhds h, hG i x h hwx] with y hy hy'
    rw [hLB y hy, hLB x h, sub_sub_sub_cancel_right]
    exact hy'

open Set Function Filter Manifold
open scoped Classical _root_.Topology Manifold
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private theorem glue_on_embedded_domain
    {X : Type} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {ι : Type u}
    (s : Y → X) (he : _root_.Topology.IsOpenEmbedding s)
    (hs : IsSimplyConnected (range s))
    (O : ι → Set X) (p : ι → X → (Additive (Units ℂ)))
    (ho : ∀ i, IsOpen (O i)) (hc : ∀ x, ∃ i, x ∈ O i)
    (hd : ∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) :
    ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ range s → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  let _ : SimplyConnectedSpace (range s) := hs.simplyConnectedSpace
  let _ : SimplyConnectedSpace Y :=
    he.toIsEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let W := fun i => s ⁻¹' O i
  let q : ι → Y → (Additive (Units ℂ)) := fun i z => p i (s z)
  have hw : ∀ i, IsOpen (W i) := fun i => (ho i).preimage he.continuous
  have hcov : ∀ z, ∃ i, z ∈ W i := fun z => hc (s z)
  have hdiff : ∀ i j z, z ∈ W i → z ∈ W j →
      ∀ᶠ t in 𝓝 z, q i t - q j t = q i z - q j z := by
    intro i j z hi hj
    have ht : Tendsto s (𝓝 z) (𝓝 (s z)) := he.continuous.continuousAt
    exact ht.eventually (hd i j (s z) hi hj)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨G, ⟨_, hG⟩, _⟩ :=
    OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants.the_local_primitives_glue_uniquely_on_the_actual_simply_connected_cover
      Y ι (Additive (Units ℂ)) W q hw hcov hdiff z₀ 0
  let F := Function.extend s G (fun _ => 0)
  have hF : ∀ z, F (s z) = G z := fun z => he.injective.extend_apply G (fun _ => 0) z
  refine ⟨F, ?_⟩
  rintro i x ⟨z, rfl⟩ hi
  rw [← he.map_nhds_eq z, eventually_map]
  filter_upwards [hG i z hi] with t ht
  change F (s t) - F (s z) = q i t - q i z
  rw [hF t, hF z]
  exact ht

private theorem the_actual_seam_increment_solutions_use_the_same_interior_overlap :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := UnitS3 × Completion.SeamTime d
    let s : Bool → H → Completion.Ambient d :=
      fun b => if b then Completion.outerSeam d else Completion.innerSeam d
    let U := Set.range (ambientInteriorMap d)
    let V : Bool → Set (Completion.Ambient d) := fun b => Set.range (s b)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    IsOpen U ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x, x ∈ U ∨ ∃ b, x ∈ V b) ∧
    ∀ b, IsOpen (V b) ∧ IsConnected (U ∩ V b) ∧
      ∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ V b → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d H s U V ι O p ho hc hd
  obtain ⟨hu, hpair, hcover, hseams⟩ :=
    OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime.the_two_seams_meet_the_interior_exactly_at_negative_time d
  refine ⟨hu, hpair, hcover, ?_⟩
  intro b
  obtain ⟨he, hv, hs, _, hconn⟩ := hseams b
  let _ : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : LocallyPathConnectedSpace UnitS3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) UnitS3
  let _ : LocallyPathConnectedSpace (Completion.SeamTime d) :=
    (Completion.seamTimeOpen d).isOpen.locallyPathConnectedSpace
  exact ⟨hv, hconn, glue_on_embedded_domain (s b) he hs O p ho hc hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y
    ∀ {Y : Type u} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ {ι : Type v} (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ z in 𝓝 y, p i z - p j z = p i y - p j y) →
      ∃ F : E4 → (Additive (Units ℂ)), (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ y : ActualDoublePoint d,
          let V := (disjointDoublePointSites d y).chart ''
            Metric.ball (0 : E4) (disjointDoublePointSites d y).radius
          IsConnected (U ∩ V) ∧ ∀ h : E4 → (Additive (Units ℂ)),
            (∀ x ∈ U ∩ V, ∀ᶠ z in 𝓝 x, h z - h x = F z - F x) →
            ∃ c : (Additive (Units ℂ)), ∀ x ∈ U ∩ V, h x = F x + c := every_continuous_placement_of_the_actual_exterior_has_the_required_primitive.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSeamsCarryTheSameComplexColumnIncrements
