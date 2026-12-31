import KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants

noncomputable section
open Set Function Filter
open scoped Classical _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDisjointFamilyFillsAllHolesForLocalIncrements

universe u v w

private theorem glue_on_open_domain
    {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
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

private theorem combined_overlap
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}
    (U : Set X) (V : κ → Set X) (O : ι → Set X)
    (f : ι → X → ℝ) (g : κ → X → ℝ)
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

theorem one_disjoint_family_fills_all_holes_for_local_increments :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ (O : ι → Set X) (f : ι → X → ℝ),
      (∀ i, IsOpen (O i)) → U ⊆ ⋃ i, O i →
      (∀ i j x, x ∈ U → x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) →
      ∃ F : X → ℝ, ∀ i x, x ∈ U → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := by
  intro X _ _ ι κ B U V hB hs hU hUB hV _ hdisj hcover hUV O f ho hc hd
  have hlocal : ∀ k, ∃ G : X → ℝ, ∀ i x, x ∈ U ∩ V k → x ∈ O i →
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

private theorem checkedExpected :
  ∀ {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι : Type v} {κ : Type w} (B U : Set X) (V : κ → Set X),
    IsOpen B → IsSimplyConnected B → IsOpen U → U ⊆ B →
    (∀ k, IsOpen (V k)) → (∀ k, V k ⊆ B) →
    Pairwise (fun k l => Disjoint (V k) (V l)) →
    B ⊆ U ∪ ⋃ k, V k →
    (∀ k, IsSimplyConnected (U ∩ V k)) →
    ∀ (O : ι → Set X) (f : ι → X → ℝ),
      (∀ i, IsOpen (O i)) → U ⊆ ⋃ i, O i →
      (∀ i j x, x ∈ U → x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) →
      ∃ F : X → ℝ, ∀ i x, x ∈ U → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = f i y - f i x := one_disjoint_family_fills_all_holes_for_local_increments.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalOneDisjointFamilyFillsAllHolesForLocalIncrements
