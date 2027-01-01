import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSourceAnnulusRationalNormalization
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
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

#print axioms literal_integral_chain_split_two_open_seams
#print axioms originalAnnulusBoundary_endPartition
#print axioms original_source_boundary_exact_two_end_chains
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
