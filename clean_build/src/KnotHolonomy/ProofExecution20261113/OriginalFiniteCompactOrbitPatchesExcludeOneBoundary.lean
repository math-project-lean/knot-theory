import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision
import KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary
import KnotHolonomy.ProofExecution20261113.OriginalCompactifiedReducerFindsItsActualBrokenTail
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary

universe u v w

open private quotEq openOriginalQuot from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

private theorem high_ambient
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (r : Y → Y → Prop) (hr : Equivalence r) (hc : Continuous ι)
    (hcl : IsClosed {z : Y × Y | r z.1 z.2})
    (hmove : ∀ a b, r (ι a) (ι b) →
      ∃ f : X → X, Continuous f ∧ f a = b ∧ ∀ x, r (ι x) (ι (f x))) :
    let R := fun a b : X => r (ι a) (ι b)
    let π₀ : X → Quot R := Quot.mk R
    T2Space (Quot R) ∧ IsOpenMap π₀ ∧ Continuous π₀ ∧
      (∀ a b, π₀ a = π₀ b ↔ r (ι a) (ι b)) := by
  intro R π₀
  have he : Equivalence R :=
    ⟨fun a => hr.refl (ι a), fun h => hr.symm h, fun h₁ h₂ => hr.trans h₁ h₂⟩
  have ho : IsOpenMap π₀ := openOriginalQuot he hmove
  have hq : IsOpenQuotientMap π₀ :=
    ⟨fun z => Quot.exists_rep z, continuous_quot_mk, ho⟩
  refine ⟨(t2Space_iff_of_isOpenQuotientMap hq).mpr ?_, ho, continuous_quot_mk,
    fun _ _ => quotEq he⟩
  have hs : {z : X × X | π₀ z.1 = π₀ z.2} =
      (Prod.map ι ι) ⁻¹' {z : Y × Y | r z.1 z.2} := Set.ext (fun _ => quotEq he)
  rw [hs]
  exact hcl.preimage (hc.prodMap hc)

private theorem old_compact
    {X : Type u} [TopologicalSpace X] (R : X → X → Prop) (Z : Set X)
    [CompactSpace (Quot (fun a b : Z => R a.val b.val))] :
    IsCompact (Quot.mk R '' Z) := by
  let Rz := fun a b : Z => R a.val b.val
  let f : Quot Rz → Quot R := Quot.lift (fun a : Z => Quot.mk R a.val) (fun _ _ h => Quot.sound h)
  have hc : Continuous f := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (Quot.mk R ∘ (Subtype.val : Z → X))
    exact continuous_quot_mk.comp continuous_subtype_val
  have hi : Quot.mk R '' Z = range f := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quot.mk Rz ⟨x,hx⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x,rfl⟩ := Quot.exists_rep z
      exact ⟨x.val, x.property, rfl⟩
  rw [hi]
  exact isCompact_range hc

private theorem fiber_compact
    {Q : Type u} {P : Type v} [TopologicalSpace Q] [TopologicalSpace P] [T1Space P]
    {T : Set (Q × P)} (hT : IsCompact T) (p : P) :
    IsCompact {q : Q | (q,p) ∈ T} := by
  have h : {q : Q | (q,p) ∈ T} =
      Prod.fst '' (T ∩ Prod.snd ⁻¹' {p}) := by
    ext q
    constructor
    · exact fun hq => ⟨(q,p), ⟨hq, rfl⟩, rfl⟩
    · rintro ⟨⟨q',p'⟩, ⟨ht,hp⟩, hq⟩
      change p' = p at hp
      change q' = q at hq
      subst p'
      subst q'
      exact ht
  rw [h]
  exact (hT.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

/- Only the compact closed charts and their ambient open windows enter.
   The union of all nearby zeros need not have a topology of its own. -/
private theorem finite_windows
    {Q : Type u} {P : Type v} {I : Type w} [TopologicalSpace Q] [TopologicalSpace P]
    [T2Space P] [Finite I] (p₀ : P) (T O L : I → Set (Q × P))
    (hT : ∀ i, IsCompact (T i)) (hO : ∀ i, IsOpen (O i))
    (h0 : ∀ q : Q, (q,p₀) ∈ (⋃ i, T i) → (q,p₀) ∈ (⋃ i, O i))
    (hagree : ∀ i a, a ∈ (⋃ k, T k) → a ∈ O i → a ∈ L i) :
    ∀ᶠ p in 𝓝 p₀,
      let M : Set Q := {q | (q,p) ∈ ⋃ i, T i}
      IsCompact M ∧ ∀ q ∈ M, ∃ i,
        (q,p) ∈ O i ∧ IsOpen {x : Q | (x,p) ∈ O i} ∧
        M ∩ {x : Q | (x,p) ∈ O i} ⊆ {x : Q | (x,p) ∈ L i} := by
  let C := ⋃ i, T i
  let U := ⋃ i, O i
  have hc : IsCompact C := isCompact_iUnion hT
  have ho : IsOpen U := isOpen_iUnion hO
  have hbad : IsClosed (Prod.snd '' (C \ U)) :=
    ((hc.diff ho).image continuous_snd).isClosed
  have hgood : p₀ ∈ (Prod.snd '' (C \ U))ᶜ := by
    rintro ⟨⟨q,p⟩,⟨ht,hu⟩,hp⟩
    change p = p₀ at hp
    subst p
    exact hu (h0 q ht)
  filter_upwards [hbad.isOpen_compl.mem_nhds hgood] with p hp
  refine ⟨fiber_compact hc p, fun q hq => ?_⟩
  have hu : (q,p) ∈ U := by
    by_contra h
    exact hp ⟨(q,p), ⟨hq,h⟩, rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  exact ⟨i, hi, (hO i).preimage (continuous_id.prodMk continuous_const),
    fun x hx => hagree i (x,p) hx.1 hx.2⟩

/- The same lemma reads both a regular slice and the fixed half-ray.
   D is the compact closed lift, U a window in the orbit space, W a
   neighborhood in the domain of the implicit equation. -/
private theorem chart_of_one_lift
    {Q : Type u} {E : Type v} {J : Type w}
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace E] [TopologicalSpace J]
    (M U : Set Q) (D W : Set E) (V : Set J) (φ : E → Q) (κ : E → J) (g : J → E)
    (hD : IsCompact D) (hU : IsOpen U) (hW : IsOpen W) (hV : IsOpen V)
    (hφ : ContinuousOn φ D) (hφW : ContinuousOn φ W)
    (hinj : InjOn φ D) (hinto : MapsTo φ D M) (hcover : M ∩ U ⊆ φ '' D)
    (hκ : Continuous κ) (hg : ContinuousOn g V)
    (hleft : ∀ x ∈ D, x ∈ W → κ x ∈ V ∧ g (κ x) = x)
    (hright : ∀ t ∈ V, g t ∈ W → g t ∈ D ∧ κ (g t) = t)
    (x₀ : E) (hd : x₀ ∈ D) (hw : x₀ ∈ W) (hu : φ x₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph M J,
      (⟨φ x₀,hinto hd⟩ : M) ∈ e.source ∧ e ⟨φ x₀,hinto hd⟩ = κ x₀ := by
  classical
  let A : Set E := D ∩ (W ∩ φ ⁻¹' U)
  let s : A → M := fun x => ⟨φ x.val, hinto x.property.1⟩
  let k : A → J := fun x => κ x.val
  have hs : IsOpenEmbedding s := by
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
    have he : IsEmbedding (fun x : D => φ x.val) := by
      have hf : Continuous (fun x : D => φ x.val) := continuousOn_iff_continuous_domRestrict.mp hφ
      exact (hf.isClosedEmbedding (fun x y h => Subtype.ext (hinj x.property y.property h))).isEmbedding
    have he' : IsEmbedding (fun x : A => φ x.val) :=
      he.comp (IsEmbedding.inclusion (show A ⊆ D from fun _ hx => hx.1))
    refine ⟨he'.codRestrict M (fun x => hinto x.property.1), ?_⟩
    have hr : range s = (Subtype.val : M → Q) ⁻¹' (U \ φ '' (D \ W)) := by
      ext q
      constructor
      · rintro ⟨x,rfl⟩
        refine ⟨x.property.2.2, ?_⟩
        rintro ⟨y,⟨hy,hn⟩,h⟩
        exact hn ((hinj hy x.property.1 h).symm ▸ x.property.2.1)
      · intro h
        obtain ⟨x,hx,heq⟩ := hcover ⟨q.property,h.1⟩
        have hw' : x ∈ W := by
          by_contra hn
          exact h.2 ⟨x,⟨hx,hn⟩,heq⟩
        have hU' : φ x ∈ U := by
          rw [heq]
          exact h.1
        exact ⟨⟨x,hx,hw',hU'⟩, Subtype.ext heq⟩
    rw [hr]
    have hc : IsCompact (φ '' (D \ W)) :=
      (hD.diff hW).image_of_continuousOn (hφ.mono sdiff_subset)
    exact (hU.sdiff hc.isClosed).preimage continuous_subtype_val
  have hk : IsOpenEmbedding k := by
    refine .of_continuous_injective_isOpenMap (hκ.comp continuous_subtype_val) ?_ ?_
    · intro x y h
      exact Subtype.ext ((hleft _ x.property.1 x.property.2.1).2.symm.trans
        ((congrArg g h).trans (hleft _ y.property.1 y.property.2.1).2))
    · intro B hB
      obtain ⟨L,hL,rfl⟩ := (isOpen_induced_iff (f := (Subtype.val : A → E))).mp hB
      have hr : k '' ((Subtype.val : A → E) ⁻¹' L) =
          V ∩ g ⁻¹' ((W ∩ φ ⁻¹' U) ∩ L) := by
        ext t
        constructor
        · rintro ⟨x,hx,rfl⟩
          obtain ⟨hv,he⟩ := hleft _ x.property.1 x.property.2.1
          refine ⟨hv, ?_⟩
          change g (κ x.val) ∈ (W ∩ φ ⁻¹' U) ∩ L
          rw [he]
          exact ⟨x.property.2,hx⟩
        · intro h
          obtain ⟨hx,he⟩ := hright t h.1 h.2.1.1
          exact ⟨⟨g t,hx,h.2.1⟩,h.2.2,he⟩
      rw [hr]
      exact hg.isOpen_inter_preimage hV ((hφW.isOpen_inter_preimage hW hU).inter hL)
  let a : A := ⟨x₀,hd,hw,hu⟩
  let _ : Nonempty A := ⟨a⟩
  let e := hs.toOpenPartialHomeomorph s
  let v := hk.toOpenPartialHomeomorph k
  have ha : a ∈ e.source := Set.mem_univ _
  have he : e.symm (s a) = a := hs.toOpenPartialHomeomorph_left_inv s
  refine ⟨e.symm.trans v, ⟨e.map_source ha, Set.mem_univ _⟩, ?_⟩
  change k (e.symm (s a)) = κ x₀
  rw [he]

/- e is exactly the implicit map of B5775M. The linear projection σ onto
   the range detects zero because the derivative at this p is onto. -/
private theorem chart_of_regular_window.{d,b,c}
    {Q : Type u} {E : Type v} {P : Type w} {J : Type d} {Y : Type b} {R : Type c}
    [TopologicalSpace Q] [T2Space Q] [TopologicalSpace E] [TopologicalSpace P]
    [TopologicalSpace J] [Zero Y] [TopologicalSpace R] [Zero R]
    (M U : Set Q) (B C : Set (E × P)) (p : P) (H : E × P → Y)
    (φ : E → Q) (κ : E → J) (σ : Y → R) (e : OpenPartialHomeomorph (E × P) ((J × R) × P))
    (hU : IsOpen U) (hB : IsOpen B) (hBC : B ⊆ C)
    (hφ : Continuous φ) (hκ : Continuous κ)
    (hσ : ∀ y, σ y = 0 ↔ y = 0) (he : ∀ a, e a = ((κ a.1, σ (H a)), a.2)) :
    let D := {x : E | (x,p) ∈ C ∧ H (x,p) = 0}
    IsCompact D → InjOn φ D → MapsTo φ D M → M ∩ U ⊆ φ '' D →
    ∀ q : M, q.val ∈ U → ∀ x₀ ∈ D, φ x₀ = q.val → (x₀,p) ∈ B → (x₀,p) ∈ e.source →
    ∃ a : OpenPartialHomeomorph M J, q ∈ a.source ∧ a q = κ x₀ := by
  intro D hD hi hm hc q hq x₀ hx hφx hb he₀
  let W := {x : E | (x,p) ∈ B ∩ e.source}
  let V := {t : J | ((t,(0:R)),p) ∈ e.target}
  let g : J → E := fun t => (e.symm ((t,0),p)).1
  have hW : IsOpen W := (hB.inter e.open_source).preimage
    (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t : J => ((t,(0:R)),p)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hV : IsOpen V := e.open_target.preimage hv
  have hg : ContinuousOn g V :=
    (e.symm.continuousOn.comp hv.continuousOn (fun _ h => h)).fst
  have hl (x : E) (hd : x ∈ D) (hw : x ∈ W) : κ x ∈ V ∧ g (κ x) = x := by
    have h : e (x,p) = ((κ x,0),p) := by
      rw [he]
      exact congrArg (fun y : R => ((κ x,y),p)) ((hσ _).mpr hd.2)
    change ((κ x,(0:R)),p) ∈ e.target ∧ (e.symm ((κ x,0),p)).1 = x
    rw [← h, e.left_inv hw.2]
    exact ⟨e.map_source hw.2,rfl⟩
  have hr (t : J) (ht : t ∈ V) (hw : g t ∈ W) : g t ∈ D ∧ κ (g t) = t := by
    have h := e.right_inv (show ((t,(0:R)),p) ∈ e.target from ht)
    rw [he] at h
    have hz : e.symm ((t,0),p) = (g t,p) := Prod.ext rfl (congrArg (fun z : (J × R) × P => z.2) h)
    rw [hz] at h
    exact ⟨⟨hBC hw.1,(hσ _).mp (congrArg (fun z : (J × R) × P => z.1.2) h)⟩,
      congrArg (fun z : (J × R) × P => z.1.1) h⟩
  obtain ⟨a,ha,ha'⟩ := chart_of_one_lift M U D W V φ κ g hD hU hW hV
    hφ.continuousOn hφ.continuousOn hi hm hc hκ hg hl hr x₀ hx ⟨hb,he₀⟩
    (show φ x₀ ∈ U by rw [hφx]; exact hq)
  have eq : (⟨φ x₀,hm hx⟩ : M) = q := Subtype.ext hφx
  rw [eq] at ha ha'
  exact ⟨a,ha,ha'⟩

open OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision (actualAtlas)
open private expToNNRealChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary

private theorem no_single_boundary
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (z₀ : M) (r : OpenPartialHomeomorph M NNReal) (hz : z₀ ∈ r.source) (hr : r z₀ = 0)
    (h : ∀ m : M, m ≠ z₀ → ∃ a : OpenPartialHomeomorph M ℝ, m ∈ a.source) : False := by
  classical
  have localChart (m : M) : ∃ a : OpenPartialHomeomorph M NNReal,
      m ∈ a.source ∧ ∀ y ∈ a.source, a y = 0 ↔ y ∈ ({z₀} : Set M) := by
    by_cases hm : m = z₀
    · subst m
      refine ⟨r,hz,fun y hy => ?_⟩
      rw [mem_singleton_iff]
      exact ⟨fun he => r.injOn hy hz (he.trans hr.symm), fun he => (congrArg r he).trans hr⟩
    · obtain ⟨e,he⟩ := h m hm
      let b := e.restrOpen {z₀}ᶜ isClosed_singleton.isOpen_compl
      have hb : m ∈ b.source := by
        dsimp only [b]
        rw [OpenPartialHomeomorph.restrOpen_source]
        exact ⟨he,hm⟩
      refine ⟨b.trans expToNNRealChart, ⟨hb, Set.mem_univ _⟩, fun y hy => ?_⟩
      constructor
      · intro heq
        have hf : Real.exp (b y) = 0 := congrArg (fun t : NNReal => (t : ℝ)) heq
        exact ((Real.exp_pos _).ne' hf).elim
      · intro hyz
        have hby : y ∈ b.source := hy.1
        dsimp only [b] at hby
        rw [OpenPartialHomeomorph.restrOpen_source] at hby
        exact (hby.2 hyz).elim
  choose chart hsource hchart using localChart
  have ha : actualAtlas {z₀} chart := fun m => ⟨hsource m,hchart m⟩
  obtain ⟨n,arcs,V,k,cells,hsub⟩ :=
    OriginalCompactifiedOrbitsHaveTheirActualFiniteArcSubdivision.the_actual_compact_atlas_has_its_finite_arc_subdivision
      M {z₀} chart ha
  obtain ⟨_,y,hy,hne,_⟩ :=
    OriginalCompactifiedReducerFindsItsActualBrokenTail.the_same_boundary_component_has_its_actual_second_boundary
      M chart {z₀} n k arcs V cells z₀ ha hsub (Set.mem_singleton _)
  exact hne (Set.mem_singleton_iff.mp hy)

theorem finite_compact_orbit_patches_exclude_one_boundary :
    ∀ {Q : Type u} {P : Type v} {I : Type w} [TopologicalSpace Q] [T2Space Q]
      [TopologicalSpace P] [T2Space P] [Finite I] (p₀ : P) (T O L : I → Set (Q × P)),
      (∀ i, IsCompact (T i)) → (∀ i, IsOpen (O i)) →
      (∀ q : Q, (q,p₀) ∈ (⋃ i, T i) → (q,p₀) ∈ (⋃ i, O i)) →
      (∀ i a, a ∈ (⋃ k, T k) → a ∈ O i → a ∈ L i) →
      ∀ᶠ p in 𝓝 p₀,
        let M : Set Q := {q | (q,p) ∈ ⋃ i, T i}
        ∀ (z₀ : M) (r : OpenPartialHomeomorph M NNReal), z₀ ∈ r.source → r z₀ = 0 →
          (∀ m : M, m ≠ z₀ → ∀ i, (m.val,p) ∈ O i →
            IsOpen {x : Q | (x,p) ∈ O i} →
            M ∩ {x : Q | (x,p) ∈ O i} ⊆ {x : Q | (x,p) ∈ L i} →
            ∃ a : OpenPartialHomeomorph M ℝ, m ∈ a.source) → False := by
  intro Q P I _ _ _ _ _ p₀ T O L hT hO h0 hagree
  filter_upwards [finite_windows p₀ T O L hT hO h0 hagree] with p hp
  intro M z₀ r hz hr hreg
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hp.1
  apply no_single_boundary z₀ r hz hr
  intro m hm
  obtain ⟨i,hi,ho,hl⟩ := hp.2 m.val m.property
  exact hreg m hm i hi ho hl

private theorem checkedExpected :
  ∀ {Q : Type u} {P : Type v} {I : Type w} [TopologicalSpace Q] [T2Space Q]
      [TopologicalSpace P] [T2Space P] [Finite I] (p₀ : P) (T O L : I → Set (Q × P)),
      (∀ i, IsCompact (T i)) → (∀ i, IsOpen (O i)) →
      (∀ q : Q, (q,p₀) ∈ (⋃ i, T i) → (q,p₀) ∈ (⋃ i, O i)) →
      (∀ i a, a ∈ (⋃ k, T k) → a ∈ O i → a ∈ L i) →
      ∀ᶠ p in 𝓝 p₀,
        let M : Set Q := {q | (q,p) ∈ ⋃ i, T i}
        ∀ (z₀ : M) (r : OpenPartialHomeomorph M NNReal), z₀ ∈ r.source → r z₀ = 0 →
          (∀ m : M, m ≠ z₀ → ∀ i, (m.val,p) ∈ O i →
            IsOpen {x : Q | (x,p) ∈ O i} →
            M ∩ {x : Q | (x,p) ∈ O i} ⊆ {x : Q | (x,p) ∈ L i} →
            ∃ a : OpenPartialHomeomorph M ℝ, m ∈ a.source) → False := finite_compact_orbit_patches_exclude_one_boundary.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
