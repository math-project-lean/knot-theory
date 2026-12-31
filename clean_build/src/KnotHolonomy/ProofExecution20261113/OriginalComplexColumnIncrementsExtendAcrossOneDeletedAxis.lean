import KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall

noncomputable section
open Set Function Filter
open scoped Classical _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis

universe u v w z

private theorem difference_constant_on_overlap {X : Type u} [TopologicalSpace X]
    (A : Set X) (hc : IsConnected A)
    (F h : X → (Additive (Units ℂ))) (he : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y - h x = F y - F x) :
    ∃ c : (Additive (Units ℂ)), ∀ x ∈ A, h x = F x + c := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  let d : X → (Additive (Units ℂ)) := fun x => h x - F x
  have hlocal : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, d y = d x := by
    intro x hx
    filter_upwards [he x hx] with y hy
    change h y - F y = h x - F x
    exact sub_eq_sub_iff_sub_eq_sub.mp hy
  let S : Set X := {x | d x = d x₀}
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

private theorem glue_on_open_domain
    {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} (D : Set X) (hD : IsOpen D) (hs : IsSimplyConnected D)
    (O : ι → Set X) (f : ι → X → (Additive (Units ℂ)))
    (ho : ∀ i, IsOpen (O i)) (hc : D ⊆ ⋃ i, O i)
    (hd : ∀ i j x, x ∈ D → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) :
    ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ D → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
  let _ : SimplyConnectedSpace D := hs.simplyConnectedSpace
  let _ : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let W : ι → Set D := fun i => Subtype.val ⁻¹' O i
  let p : ι → D → (Additive (Units ℂ)) := fun i x => f i x.val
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
      D ι (Additive (Units ℂ)) W p hW hcover hdiff ⟨a, ha⟩ 0
  let F : X → (Additive (Units ℂ)) := Function.extend (Subtype.val : D → X) G (fun _ => 0)
  have hF : ∀ x : D, F x.val = G x :=
    fun x => Subtype.val_injective.extend_apply G (fun _ => 0) x
  refine ⟨F, ?_⟩
  intro i x hx hi
  rw [← hD.nhdsWithin_eq hx, nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  filter_upwards [hG i ⟨x, hx⟩ hi] with y hy
  change F y.val - F (⟨x, hx⟩ : D).val = p i y - p i ⟨x, hx⟩
  rw [hF y, hF ⟨x, hx⟩]
  exact hy

private theorem combined_overlap
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}
    (U : Set X) (V : κ → Set X) (O : ι → Set X)
    (f : ι → X → (Additive (Units ℂ))) (g : κ → X → (Additive (Units ℂ)))
    (hdisj : Pairwise (fun k l => Disjoint (V k) (V l)))
    (hd : ∀ i j x, x ∈ U → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x)
    (hg : ∀ k i x, x ∈ U ∩ V k → x ∈ O i →
      ∀ᶠ y in 𝓝 x, g k y - g k x = f i y - f i x) :
    ∀ a b : ι ⊕ κ, ∀ x : X,
      x ∈ Sum.elim (fun i => U ∩ O i) V a →
      x ∈ Sum.elim (fun i => U ∩ O i) V b →
      ∀ᶠ y in 𝓝 x, Sum.elim f g a y - Sum.elim f g b y =
        Sum.elim f g a x - Sum.elim f g b x := by
  intro a b x ha hb
  cases a with
  | inl i =>
    change x ∈ U ∩ O i at ha
    cases b with
    | inl j =>
      change x ∈ U ∩ O j at hb
      exact hd i j x ha.1 ha.2 hb.2
    | inr k =>
      change x ∈ V k at hb
      filter_upwards [hg k i x ⟨ha.1, hb⟩ ha.2] with y hy
      change f i y - g k y = f i x - g k x
      exact sub_eq_sub_iff_sub_eq_sub.mpr hy.symm
  | inr k =>
    change x ∈ V k at ha
    cases b with
    | inl i =>
      change x ∈ U ∩ O i at hb
      filter_upwards [hg k i x ⟨hb.1, ha⟩ hb.2] with y hy
      change g k y - f i y = g k x - f i x
      exact sub_eq_sub_iff_sub_eq_sub.mpr hy
    | inr l =>
      change x ∈ V l at hb
      have hkl : k = l := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) ha hb
      subst l
      change ∀ᶠ y in 𝓝 x, g k y - g k y = g k x - g k x
      exact Eventually.of_forall fun y => (sub_self (g k y)).trans (sub_self (g k x)).symm

private theorem one_disjoint_family_fills_all_holes_for_local_increments :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ (O : ι → Set X) (f : ι → X → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → U ⊆ ⋃ i, O i →
      (∀ i j x, x ∈ U → x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) →
      ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ U → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
  intro X _ _ ι κ B U V hB hs hU hUB hV _ hdisj hcover hUV O f ho hc hd
  have hlocal : ∀ k, ∃ G : X → (Additive (Units ℂ)), ∀ i x, x ∈ U ∩ V k → x ∈ O i →
      ∀ᶠ y in 𝓝 x, G y - G x = f i y - f i x := by
    intro k
    apply glue_on_open_domain (U ∩ V k) (hU.inter (hV k)) (hUV k) O f ho
    · exact fun _ hx => hc hx.1
    · exact fun i j x hx => hd i j x hx.1
  choose g hg using hlocal
  let W : ι ⊕ κ → Set X := Sum.elim (fun i => U ∩ O i) V
  have hopen : ∀ a, IsOpen (W a) := by
    rintro (i | k)
    · exact hU.inter (ho i)
    · exact hV k
  have hall : B ⊆ ⋃ a, W a := by
    intro x hx
    rcases hcover hx with hu | hv
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hu)
      exact mem_iUnion.mpr ⟨Sum.inl i, show x ∈ U ∩ O i from ⟨hu, hi⟩⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨Sum.inr k, hk⟩
  obtain ⟨F, hF⟩ :=
    glue_on_open_domain B hB hs W (Sum.elim f g) hopen hall
      (fun a b x _ => combined_overlap U V O f g hdisj hd hg a b x)
  refine ⟨F, ?_⟩
  intro i x hx hi
  exact hF (Sum.inl i) x (hUB hx) (show x ∈ U ∩ O i from ⟨hx, hi⟩)

theorem a_continuous_exterior_placement_keeps_exactly_the_chart_increments :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ {Y : Type z} [TopologicalSpace Y] (g : X → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := by
  intro X _ _ ι κ B U V hB hs hU hUB hV hVB hdisj hcover hUV Y _ g hg O p ho hc hd
  let W : ι → Set X := fun i => U ∩ g ⁻¹' O i
  let f : ι → X → (Additive (Units ℂ)) := fun i x => p i (g x)
  have hopen : ∀ i, IsOpen (W i) := fun i => hg.isOpen_inter_preimage hU (ho i)
  have hall : U ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_iUnion.mpr ⟨i, show x ∈ U ∩ g ⁻¹' O i from ⟨hx, hi⟩⟩
  have hdiff : ∀ i j x, x ∈ U → x ∈ W i → x ∈ W j →
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x := by
    intro i j x hx hi hj
    change x ∈ U ∩ g ⁻¹' O i at hi
    change x ∈ U ∩ g ⁻¹' O j at hj
    have ht : Tendsto g (𝓝 x) (𝓝 (g x)) := hg.continuousAt (hU.mem_nhds hx)
    exact ht.eventually (hd i j (g x) hi.2 hj.2)
  obtain ⟨F, hF⟩ :=
    one_disjoint_family_fills_all_holes_for_local_increments
      B U V hB hs hU hUB hV hVB hdisj hcover hUV W f hopen hall hdiff
  refine ⟨F, ?_⟩
  intro i x hx hi
  exact hF i x hx (show x ∈ U ∩ g ⁻¹' O i from ⟨hx, hi⟩)

private theorem traceOnConnectedPart
    {X : Type u} [TopologicalSpace X] {S : Set X} (hS : IsConnected S)
    (f : X → (Additive (Units ℂ))) (hf : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ a : (Additive (Units ℂ)), ∀ x ∈ S, f x = a := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.2
  have hc : IsLocallyConstant (fun x : S => f x.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro x
    exact (continuous_subtype_val.tendsto x).eventually (hf x.val x.property)
  obtain ⟨z, hz⟩ := hS.1
  exact ⟨f z, fun x hx => hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨z, hz⟩⟩

private theorem traceIsUnique
    {X : Type u} [TopologicalSpace X] {P : Set X}
    (hd : ∀ x : X, ∀ U ∈ 𝓝 x, (U ∩ P).Nonempty)
    {f : X → (Additive (Units ℂ))} {x : X} {a b : (Additive (Units ℂ))}
    (ha : ∀ᶠ y in 𝓝 x, y ∈ P → f y = a)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ P → f y = b) : a = b := by
  obtain ⟨z, ⟨hza, hzb⟩, hz⟩ := hd x
    {y | (y ∈ P → f y = a) ∧ (y ∈ P → f y = b)} (ha.and hb)
  exact (hza hz).symm.trans (hzb hz)

private theorem off_axis_differences_extend_to_one_ambient_increment_family :
∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set X) (p : ι → X → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ P → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ q : ι → X → (Additive (Units ℂ)), (∀ i, EqOn (q i) (p i) P) ∧
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, q i y - q j y = q i x - q j x) := by
  intro X _inst ι P _hP haxis O p ho hcover hloc
  have shrink : ∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ P) := by
    intro x hx U hu hxu
    obtain ⟨W, c, r, φ, hw, hxw, hwu, hc, hr, hφ⟩ := haxis x hx U hu hxu
    have hball :=
      OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall.same_actual_normal_axis_leaves_every_centered_ball_path_connected
        c hc r hr
    refine ⟨W, hw, hxw, hwu, ?_⟩
    rw [← hφ.2]
    exact hball.isConnected.image φ hφ.1
  have hd : ∀ x : X, ∀ U ∈ 𝓝 x, (U ∩ P).Nonempty := by
    intro x U hu
    by_cases hx : x ∈ P
    · exact ⟨x, mem_of_mem_nhds hu, hx⟩
    obtain ⟨V, hvu, hv, hxv⟩ := mem_nhds_iff.mp hu
    obtain ⟨W, _, _, hwv, hc⟩ := shrink x hx V hv hxv
    obtain ⟨z, hz, hp⟩ := hc.1
    exact ⟨z, hvu (hwv hz), hp⟩
  have atPoint : ∀ x : X, ∃ a : ι → (Additive (Units ℂ)),
      (x ∈ P → ∀ i, a i = p i x) ∧
      (∀ i j, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, y ∈ P → p i y - p j y = a i - a j) := by
    intro x
    by_cases hx : x ∈ P
    · refine ⟨fun i => p i x, fun _ _ => rfl, ?_⟩
      intro i j hi hj
      exact (hloc i j x hx hi hj).mono fun _ h _ => h
    obtain ⟨k, hk⟩ := hcover x
    have base : ∀ i, ∃ b : (Additive (Units ℂ)), x ∈ O i →
        ∀ᶠ y in 𝓝 x, y ∈ P → p i y - p k y = b := by
      intro i
      by_cases hi : x ∈ O i
      · obtain ⟨W, hw, hxw, hsub, hc⟩ :=
          shrink x hx (O i ∩ O k) ((ho i).inter (ho k)) ⟨hi, hk⟩
        obtain ⟨b, hb⟩ := traceOnConnectedPart hc (fun y => p i y - p k y)
          (fun y hy => hloc i k y hy.2 (hsub hy.1).1 (hsub hy.1).2)
        refine ⟨b, fun _ => ?_⟩
        filter_upwards [hw.mem_nhds hxw] with y hy
        exact fun hp => hb y ⟨hy, hp⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose a ha using base
    refine ⟨a, fun h => (hx h).elim, ?_⟩
    intro i j hi hj
    filter_upwards [ha i hi, ha j hj] with y hiy hjy
    intro hp
    rw [← hiy hp, ← hjy hp, sub_sub_sub_cancel_right]
  choose a ha using atPoint
  refine ⟨fun i x => a x i, fun i x hx => (ha x).1 hx i, ?_⟩
  intro i j x hi hj
  have ht : {y | y ∈ P → p i y - p j y = a x i - a x j} ∈ 𝓝 x := (ha x).2 i j hi hj
  obtain ⟨U, hU, hu, hxu⟩ := mem_nhds_iff.mp ht
  filter_upwards [hu.mem_nhds hxu, (ho i).mem_nhds hi, (ho j).mem_nhds hj] with y hy yi yj
  refine traceIsUnique hd (f := fun z => p i z - p j z) ((ha y).2 i j yi yj) ?_
  filter_upwards [hu.mem_nhds hy] with z hz
  exact hU hz

private theorem one_ambient_increment_solution_restricts_across_the_deleted_normal_axis :
∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  (∀ (O : ι → Set X) (p : ι → X → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
  ∀ (O : ι → Set X) (p : ι → ↥P → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → (Additive (Units ℂ)), ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro X _inst ι P hP haxis hGlue O p ho hcover hloc
  classical
  let g : ι → X → (Additive (Units ℂ)) := fun i x => if hx : x ∈ P then p i ⟨x, hx⟩ else 0
  have hg (i : ι) (x : ↥P) : g i x.val = p i x := by
    simp only [g, dite_eq_left x.property]
  have hdiff : ∀ i j x, x ∈ P → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x := by
    intro i j x hx hi hj
    let z : ↥P := ⟨x, hx⟩
    obtain ⟨U, hu, hsub⟩ := (mem_nhds_subtype P z
      {w | p i w - p j w = p i z - p j z}).mp (hloc i j z hi hj)
    change U ∈ 𝓝 x at hu
    filter_upwards [hu, hP.mem_nhds hx] with y hy hyp
    let w : ↥P := ⟨y, hyp⟩
    change g i w.val - g j w.val = g i z.val - g j z.val
    rw [hg i w, hg j w, hg i z, hg j z]
    exact @hsub w hy
  obtain ⟨q, hq, hlocal⟩ :=
    off_axis_differences_extend_to_one_ambient_increment_family
      P hP haxis O g ho hcover hdiff
  obtain ⟨F, hF⟩ := hGlue O q ho hcover hlocal
  have same (i : ι) (x : ↥P) : q i x.val = p i x :=
    (hq i x.property).trans (hg i x)
  refine ⟨fun x => F x.val, ?_⟩
  intro i x hx
  have h : ∀ᶠ y in 𝓝 x, F y.val - F x.val = q i y.val - q i x.val :=
    (continuous_subtype_val.tendsto x).eventually (hF i x.val hx)
  filter_upwards [h] with y hy
  rw [same i y, same i x] at hy
  exact hy

private theorem checkedExpected :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ {Y : Type z} [TopologicalSpace Y] (g : X → Y), ContinuousOn g U →
    ∀ (O : ι → Set Y) (p : ι → Y → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ w in 𝓝 y, p i w - p j w = p i y - p j y) →
      ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x) := a_continuous_exterior_placement_keeps_exactly_the_chart_increments.{u,v,w,z}

end KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis
