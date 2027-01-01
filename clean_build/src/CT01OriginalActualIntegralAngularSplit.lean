import CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalActualIntegralAngularSplit
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

private theorem connected_range_in_one_seam {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    [PreconnectedSpace T] (f : C(T,X)) (U V : Set X)
    (uo : IsOpen U) (vo : IsOpen V) (sep : Disjoint U V) (sub : range f ⊆ U ∪ V) :
    range f ⊆ U ∨ range f ⊆ V := by
  classical
  by_cases hU : (range f ∩ U).Nonempty
  · left
    intro p hp
    by_contra h
    have hv : p ∈ V := (sub hp).resolve_left h
    obtain ⟨q,_,hqU,hqV⟩ := (isPreconnected_range f.continuous) U V uo vo sub hU ⟨p,hp,hv⟩
    exact Set.disjoint_left.mp sep hqU hqV
  · right
    intro p hp
    exact (sub hp).resolve_left (fun h => hU ⟨p,hp,h⟩)

/-- Original integral singular chains supported in the two disjoint literal
seams split as exact chain terms, not only after taking homology. Each
simplex is classified by connectedness of its actual geometric image. -/
theorem literal_integral_chain_split_two_open_seams {X : Type} [TopologicalSpace X]
    (n : ℕ) [PreconnectedSpace (Convexity.StdSimplex ℝ (Fin (n+1)))]
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (sep : Disjoint U V)
    (b : Chain n X) (supp : SupportedIn n (U ∪ V) b) :
    ∃ bu : Chain n U, ∃ bv : Chain n V,
      ((integralSingularChainMap (singularSubspaceInclusion U)).f n).hom bu +
      ((integralSingularChainMap (singularSubspaceInclusion V)).f n).hom bv = b := by
  let A := integralSingularChainsIn n U
  let B := integralSingularChainsIn n V
  have hM : b ∈ A ⊔ B := by
    change b ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion (U ∪ V))).f n).hom at supp
    rw [← integralSingularChainsIn_eq_range,integralSingularChainsIn_eq_span_basis] at supp
    apply (Submodule.span_le.mpr ?_) supp
    rintro _ ⟨σ,hσ,rfl⟩
    rcases connected_range_in_one_seam (integralSingularSimplexEquiv n X σ) U V uo vo sep hσ with h|h
    · apply le_sup_left (a:=A) (b:=B)
      change integralSingularChainBasis n X σ ∈ integralSingularChainsIn n U
      rw [integralSingularChainsIn_eq_span_basis]
      exact Submodule.subset_span ⟨σ,h,rfl⟩
    · apply le_sup_right (a:=A) (b:=B)
      change integralSingularChainBasis n X σ ∈ integralSingularChainsIn n V
      rw [integralSingularChainsIn_eq_span_basis]
      exact Submodule.subset_span ⟨σ,h,rfl⟩
  obtain ⟨a,ha,c,hc,eq⟩ := Submodule.mem_sup.mp hM
  change a ∈ integralSingularChainsIn n U at ha
  change c ∈ integralSingularChainsIn n V at hc
  rw [integralSingularChainsIn_eq_range] at ha hc
  obtain ⟨bu,rfl⟩ := ha
  obtain ⟨bv,rfl⟩ := hc
  exact ⟨bu,bv,eq⟩

abbrev OriginalAnnulusIntrinsicBoundary {K : Representative} (d : ImmersedDisk K) :=
  (modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d)
def originalAnnulusBoundaryClock {K : Representative} (d : ImmersedDisk K)
    (p : OriginalAnnulusIntrinsicBoundary d) : ℝ :=
  ((actualSourceAnnulusHomeomorph d p.val).2).val
def originalAnnulusBoundaryZeroEnd {K : Representative} (d : ImmersedDisk K) :
    Set (OriginalAnnulusIntrinsicBoundary d) := {p | originalAnnulusBoundaryClock d p < 1/2}
def originalAnnulusBoundaryOneEnd {K : Representative} (d : ImmersedDisk K) :
    Set (OriginalAnnulusIntrinsicBoundary d) := {p | 1/2 < originalAnnulusBoundaryClock d p}

theorem originalAnnulusBoundaryClock_endpoints {K : Representative} (d : ImmersedDisk K)
    (p : OriginalAnnulusIntrinsicBoundary d) :
    originalAnnulusBoundaryClock d p = 0 ∨ originalAnnulusBoundaryClock d p = 1 := by
  let E := actualSourceAnnulusHomeomorph d
  let w := E p.val
  have h : E.symm w ∈ OriginalAnnulusIntrinsicBoundary d :=
    (E.symm_apply_apply p.val).symm ▸ p.property
  change actualSourceAnnulusParametrization d (w.1,w.2) ∈ OriginalAnnulusIntrinsicBoundary d at h
  rcases (originalAnnulusParametrization_boundary_iff d w.1 w.2).mp h with z|z
  · exact Or.inl (congrArg Subtype.val z)
  · exact Or.inr (congrArg Subtype.val z)

theorem originalAnnulusBoundary_endPartition {K : Representative} (d : ImmersedDisk K) :
    IsOpen (originalAnnulusBoundaryZeroEnd d) ∧ IsOpen (originalAnnulusBoundaryOneEnd d) ∧
      Disjoint (originalAnnulusBoundaryZeroEnd d) (originalAnnulusBoundaryOneEnd d) ∧
      originalAnnulusBoundaryZeroEnd d ∪ originalAnnulusBoundaryOneEnd d = univ := by
  have cv : Continuous (originalAnnulusBoundaryClock d) :=
    continuous_subtype_val.comp (continuous_snd.comp
      ((actualSourceAnnulusHomeomorph d).continuous.comp continuous_subtype_val))
  refine ⟨isOpen_lt cv continuous_const,isOpen_lt continuous_const cv,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro p hp hq
    change originalAnnulusBoundaryClock d p < 1/2 at hp
    change 1/2 < originalAnnulusBoundaryClock d p at hq
    exact lt_asymm hp hq
  · apply eq_univ_of_forall
    intro p
    rcases originalAnnulusBoundaryClock_endpoints d p with z|z
    · left
      change originalAnnulusBoundaryClock d p < 1/2
      rw [z]
      norm_num
    · right
      change 1/2 < originalAnnulusBoundaryClock d p
      rw [z]
      norm_num

private theorem literal_chain_support_univ {X : Type} [TopologicalSpace X] (n : ℕ) (b : Chain n X) :
    SupportedIn n (univ : Set X) b := by
  let J : C(X,↥(univ : Set X)) := ⟨fun x => ⟨x,mem_univ _⟩,continuous_id.subtype_mk _⟩
  let F := singularSubspaceInclusion (univ : Set X)
  have e : F.comp J = ContinuousMap.id X := by ext x; rfl
  refine ⟨(integralSingularChainMap J).f n b,?_⟩
  have comp := ConcreteCategory.congr_hom
    (congrArg (fun k => HomologicalComplex.Hom.f k n) (integralSingularChainMap_comp J F)) b
  rw [e,integralSingularChainMap_id] at comp
  exact comp.symm

/-- For EVERY given original relative source chain satisfying the frozen
SourceFundamentalCycle hypothesis, its exact differential splits along
the two actual intrinsic annular endpoint one-chains. Their subsequent
physical reparametrizations and cap fillings are separate. -/
theorem original_source_boundary_exact_two_end_chains {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (orig : SourceFundamentalCycle d z) :
    let D := OriginalAnnulusIntrinsicBoundary d
    let Z := originalAnnulusBoundaryZeroEnd d
    let O := originalAnnulusBoundaryOneEnd d
    let j := singularSubspaceInclusion D
    ∃ b₀ : Chain 1 Z, ∃ b₁ : Chain 1 O,
      (integralSingularChainMap (j.comp (singularSubspaceInclusion Z))).f 1 b₀ +
      (integralSingularChainMap (j.comp (singularSubspaceInclusion O))).f 1 b₁ =
        (integralSingularChains (PuncturedSource d)).d 2 1 z := by
  dsimp only
  let D := OriginalAnnulusIntrinsicBoundary d
  let Z := originalAnnulusBoundaryZeroEnd d
  let O := originalAnnulusBoundaryOneEnd d
  let J := integralSingularChainMap (singularSubspaceInclusion D)
  obtain ⟨b,hb⟩ := orig.1
  obtain ⟨zOpen,oOpen,sep,cover⟩ := originalAnnulusBoundary_endPartition d
  have supp : SupportedIn 1 (Z ∪ O) b := by
    rw [cover]
    exact literal_chain_support_univ 1 b
  obtain ⟨b₀,b₁,rel⟩ := literal_integral_chain_split_two_open_seams 1 Z O zOpen oOpen sep b supp
  refine ⟨b₀,b₁,?_⟩
  have e := congrArg (J.f 1).hom rel
  rw [map_add] at e
  have c₀ := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.Hom.f m 1)
      (integralSingularChainMap_comp (singularSubspaceInclusion Z) (singularSubspaceInclusion D))) b₀
  have c₁ := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.Hom.f m 1)
      (integralSingularChainMap_comp (singularSubspaceInclusion O) (singularSubspaceInclusion D))) b₁
  exact (congrArg₂ (· + ·) c₀ c₁).trans (e.trans hb)

open CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusComparison
open CT01OutgoingSameSeamSupportedChain

private theorem end_time {K : Representative} (d : ImmersedDisk K) (s : Bool)
    (p : (if s then originalAnnulusBoundaryOneEnd d else originalAnnulusBoundaryZeroEnd d : Set _)) :
    ((actualSourceAnnulusHomeomorph d) p.val.val).2 =
      (if s then (1:unitInterval) else 0) := by
  apply Subtype.ext
  rcases originalAnnulusBoundaryClock_endpoints d p.val with h|h <;> cases s
  · exact h
  · have hp := p.property
    change 1/2 < originalAnnulusBoundaryClock d p.val at hp
    linarith
  · have hp := p.property
    change originalAnnulusBoundaryClock d p.val < 1/2 at hp
    linarith
  · exact h

private theorem end_chain_as_angular {K : Representative} (d : ImmersedDisk K) (s : Bool)
    (v : Chain 1 (if s then originalAnnulusBoundaryOneEnd d else originalAnnulusBoundaryZeroEnd d : Set _)) :
    ∃ b : Chain 1 Circle,
      (push (sourceAnnulusSlice d (if s then (1:unitInterval) else 0))).f 1 b =
        (integralSingularChainMap
          ((singularSubspaceInclusion (OriginalAnnulusIntrinsicBoundary d)).comp
           (singularSubspaceInclusion (if s then originalAnnulusBoundaryOneEnd d else originalAnnulusBoundaryZeroEnd d)))).f 1 v := by
  let E := if s then originalAnnulusBoundaryOneEnd d else originalAnnulusBoundaryZeroEnd d
  let j := (singularSubspaceInclusion (OriginalAnnulusIntrinsicBoundary d)).comp
    (singularSubspaceInclusion E)
  let f := (sourceAnnulusAngle d).comp j
  let g := sourceAnnulusSlice d (if s then (1:unitInterval) else 0)
  have h : g.comp f = j := by
    apply ContinuousMap.ext
    intro p
    change (actualSourceAnnulusHomeomorph d).symm
      (((actualSourceAnnulusHomeomorph d) p.val.val).1,if s then (1:unitInterval) else 0) = p.val.val
    rw [← end_time d s p]
    exact (actualSourceAnnulusHomeomorph d).symm_apply_apply p.val.val
  refine ⟨(push f).f 1 v,?_⟩
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 1) (integralSingularChainMap_comp f g)) v
  rw [h] at eq
  exact eq.symm

private theorem sliceSupport {K : Representative} (d : ImmersedDisk K) (i : ℕ) (s : unitInterval)
    (v : (chains Circle).X i) :
    (push (sourceAnnulusSlice d s)).f i v ∈ integralSingularChainsIn i (range (sourceAnnulusSlice d s)) := by
  let f := sourceAnnulusSlice d s
  let A := range f
  let g : C(Circle,↥A) := ⟨fun θ => ⟨f θ,⟨θ,rfl⟩⟩,f.continuous.subtype_mk _⟩
  let j : C(↥A,PuncturedSource d) := singularSubspaceInclusion A
  rw [integralSingularChainsIn_eq_range]
  refine ⟨(push g).f i v,?_⟩
  exact (ConcreteCategory.congr_hom (congrArg (fun m => m.f i)
    (integralSingularChainMap_comp g j)) v).symm

private theorem bothClockRangeDisjoint {K : Representative} (d : ImmersedDisk K) :
    Disjoint (range (sourceAnnulusSlice d 0)) (range (sourceAnnulusSlice d 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  have e := congrArg (fun p => (actualSourceAnnulusHomeomorph d p).2) h
  change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (b,1))).2 =
    ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (a,0))).2 at e
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at e
  have hh := congrArg Subtype.val e
  change (1:ℝ) = 0 at hh
  norm_num at hh

private theorem angularZeroInjective {K : Representative} (d : ImmersedDisk K) (s : unitInterval) :
    Function.Injective ((push (sourceAnnulusSlice d s)).f 0).hom := by
  intro a b hab
  let r := sourceAnnulusAngle d
  let f := sourceAnnulusSlice d s
  have h : r.comp f = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro θ
    change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (θ,s))).1 = θ
    rw [Homeomorph.apply_symm_apply]
  have e := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 0) (integralSingularChainMap_comp f r))
  have ra := e a
  have rb := e b
  rw [h,integralSingularChainMap_id] at ra rb
  exact (ra.trans (congrArg ((push r).f 0).hom hab)).trans rb.symm

/-- Exact integral split of the arbitrary native z into the same two
literal physical angular parameters. Each outgoing and incoming term
is separately closed; no rational coefficients or canonical z replacement. -/
theorem original_actual_angular_cycle_split {K : Representative} (d : ImmersedDisk K)
    (z : (chains (PuncturedSource d)).X 2) (hz : SourceFundamentalCycle d z) :
    ∃ a b : (chains Circle).X 1,
      (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
      (chains (PuncturedSource d)).d 2 1 z =
        (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b := by
  obtain ⟨v₀,v₁,hv⟩ := original_source_boundary_exact_two_end_chains d z hz
  obtain ⟨a,ha⟩ := end_chain_as_angular d false v₀
  obtain ⟨b,hb⟩ := end_chain_as_angular d true v₁
  have he : (chains (PuncturedSource d)).d 2 1 z =
      (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b := by
    change (chains (PuncturedSource d)).d 2 1 z =
      (push (sourceAnnulusSlice d (if false then (1:unitInterval) else 0))).f 1 a +
      (push (sourceAnnulusSlice d (if true then (1:unitInterval) else 0))).f 1 b
    rw [ha,hb]
    exact hv.symm
  let C := chains (PuncturedSource d)
  let J := push (sourceAnnulusSlice d 0)
  let L := push (sourceAnnulusSlice d 1)
  let da := (chains Circle).d 1 0 a
  let db := (chains Circle).d 1 0 b
  have e₀ := ConcreteCategory.congr_hom (J.comm 1 0) a
  have e₁ := ConcreteCategory.congr_hom (L.comm 1 0) b
  have e := congrArg (C.d 1 0).hom he
  rw [map_add] at e
  change C.d 1 0 (C.d 2 1 z) = C.d 1 0 (J.f 1 a) + C.d 1 0 (L.f 1 b) at e
  have zero : C.d 1 0 (C.d 2 1 z) = 0 :=
    ConcreteCategory.congr_hom (C.d_comp_d 2 1 0) z
  change C.d 1 0 (J.f 1 a) = J.f 0 da at e₀
  change C.d 1 0 (L.f 1 b) = L.f 0 db at e₁
  rw [zero,e₀,e₁] at e
  have shift : J.f 0 da = L.f 0 (-db) := by
    change J.f 0 da = (L.f 0).hom (-db)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left e.symm
  have h0 := sliceSupport d 0 0 da
  have h1 := sliceSupport d 0 1 (-db)
  change L.f 0 (-db) ∈ _ at h1
  rw [←shift] at h1
  have both : J.f 0 da ∈ integralSingularChainsIn 0 (range (sourceAnnulusSlice d 0)) ⊓
      integralSingularChainsIn 0 (range (sourceAnnulusSlice d 1)) := ⟨h0,h1⟩
  have sep := Set.disjoint_iff_inter_eq_empty.mp (bothClockRangeDisjoint d)
  rw [←integralSingularChainsIn_inter,sep,integralSingularChainsIn_empty] at both
  have a0 : J.f 0 da = 0 := by simpa using both
  rw [a0,zero_add] at e
  have b0 : L.f 0 db = 0 := e.symm
  refine ⟨a,b,?_,?_,he⟩
  · apply angularZeroInjective d 0
    change J.f 0 da = (J.f 0).hom 0
    rw [map_zero,a0]
  · apply angularZeroInjective d 1
    change L.f 0 db = (L.f 0).hom 0
    rw [map_zero,b0]

#print axioms original_actual_angular_cycle_split
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalActualIntegralAngularSplit
