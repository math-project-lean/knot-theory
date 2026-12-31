import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBlowupBallUsesTwoStarShapedPatchesAndOneOverlap
import KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants

noncomputable section
open Set Function Filter
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Classical _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantConnectsTheTwoPhysicalBlowupPrimitives

universe u v

private theorem glue_on_open_domain
    {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} (D : Set X) (hD : IsOpen D) (hs : IsSimplyConnected D)
    (O : ι → Set X) (f : ι → X → ℝ)
    (ho : ∀ i, IsOpen (O i)) (hc : D ⊆ ⋃ i, O i)
    (hd : ∀ i j x, x ∈ D → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) :
    ∃ F : X → ℝ, ∀ i x, x ∈ D → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
  let _ : SimplyConnectedSpace D := hs.simplyConnectedSpace
  let _ : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let W : ι → Set D := fun i => Subtype.val ⁻¹' O i
  let p : ι → D → ℝ := fun i x => f i x.val
  have hW : ∀ i, IsOpen (W i) := fun i => (ho i).preimage continuous_subtype_val
  have hcover : ∀ x : D, ∃ i, x ∈ W i := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
    exact ⟨i, hi⟩
  have hdiff : ∀ i j (x : D), x ∈ W i → x ∈ W j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x := by
    intro i j x hi hj
    have ht : Tendsto (Subtype.val : D → X) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt
    exact ht.eventually (hd i j x.val x.property hi hj)
  obtain ⟨a, ha⟩ := hs.isPathConnected.nonempty
  obtain ⟨G, ⟨_, hG⟩, _⟩ :=
    OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants.the_local_primitives_glue_uniquely_on_the_actual_simply_connected_cover
      D ι ℝ W p hW hcover hdiff ⟨a, ha⟩ 0
  let F : X → ℝ := Function.extend (Subtype.val : D → X) G (fun _ => 0)
  have hF : ∀ x : D, F x.val = G x :=
    fun x => Subtype.val_injective.extend_apply G (fun _ => 0) x
  refine ⟨F, ?_⟩
  intro i x hx hi
  rw [← hD.nhdsWithin_eq hx, nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  filter_upwards [hG i ⟨x, hx⟩ hi] with y hy
  change F y.val - F (⟨x, hx⟩ : D).val = p i y - p i ⟨x, hx⟩
  rw [hF y, hF ⟨x, hx⟩]
  exact hy

private theorem difference_constant_on_overlap (A : Set LocalBlowup) (hc : IsConnected A)
    (F h : LocalBlowup → ℝ) (he : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) :
    ∃ c : ℝ, ∀ x ∈ A, h x = F x + c := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  let d : LocalBlowup → ℝ := fun x => h x - F x
  have hlocal : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, d y = d x := by
    intro x hx
    filter_upwards [he x hx] with y hy
    change h y - F y = h x - F x
    exact sub_eq_sub_iff_sub_eq_sub.mp hy
  let S : Set LocalBlowup := {x | d x = d x₀}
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
  have hmem : x ∈ S := interior_subset (hsub hx)
  have heq : h x - F x = d x₀ := hmem
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

theorem one_constant_connects_the_two_physical_blowup_primitives :
  ∀ b : ℝ, 0 < b →
    let H : Set LocalBlowup := {x | ‖realBlowdown x‖ < b}
    ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} (g : LocalBlowup → Y), ContinuousOn g H →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ H, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : LocalBlowup → ℝ, ∀ i x, x ∈ H → g x ∈ O i →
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
  let f : ι → LocalBlowup → ℝ := fun i x => p i (g x)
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
  let L : LocalBlowup → ℝ := fun x => if x ∈ A then F x else G x - c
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

private theorem checkedExpected :
  ∀ b : ℝ, 0 < b →
    let H : Set LocalBlowup := {x | ‖realBlowdown x‖ < b}
    ∀ {Y : Type u} [TopologicalSpace Y] {ι : Type v} (g : LocalBlowup → Y), ContinuousOn g H →
    ∀ (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ H, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : LocalBlowup → ℝ, ∀ i x, x ∈ H → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := one_constant_connects_the_two_physical_blowup_primitives.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantConnectsTheTwoPhysicalBlowupPrimitives
