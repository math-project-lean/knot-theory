import KnotHolonomy.ContractRevision20261109.SourceRationalOrientedLocalThom

/-! Actual rational classes of the Thom pair of an oriented bundle over a
compact base.  Finite Mayer--Vietoris supplies the gluing.  The prescribed
model class is explicit; no original cube normalization is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Bundle CategoryTheory Set Module TauCeti
open scoped Topology
universe w

namespace KnotHolonomy.ContractRevision20261109.SourceRationalCompactOrientedThom
open SourceRationalThomFiniteGluing SourceOrientedFiberModel SourceRationalOrientedLocalThom

variable {B : Type w} [TopologicalSpace B] [CompactSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {R M : ModuleCat.{w} ℚ}

theorem compact_fiber_ext
    {u v : (thomPair F E).singularCohomology R ℚ M (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ v) : u = v := by
  classical
  let W (b : B) := (trivializationAt F E b).baseSet
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W
    (fun b => (trivializationAt F E b).open_baseSet)
    (fun b _ => mem_iUnion.mpr ⟨b,mem_baseSet_trivializationAt F E b⟩)
  have hcov : (⋃ b ∈ s, W b) = univ := univ_subset_iff.mp hs
  have hext : ∀ a b : (thomPairOver F E (⋃ i ∈ s, W i)).singularCohomology
      R ℚ M (finrank ℝ F),
      (∀ p (hp : p ∈ ⋃ i ∈ s, W i),
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hp) _ a =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hp) _ b) → a = b := by
    intro a b hab
    exact singularCohomology_thomPairOver_biUnion_ext s
      (fun i _ => (trivializationAt F E i).open_baseSet)
      (fun i _ => ⟨trivializationAt F E i,inferInstance,subset_rfl⟩) hab
  rw [hcov] at hext
  have heq : TopPair.singularCohomologyMap (thomPairOverUnivIso F E).hom _ u =
      TopPair.singularCohomologyMap (thomPairOverUnivIso F E).hom _ v := by
    apply hext
    intro b hb
    simpa only [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairOverMap_comp_thomPairOverUnivIso_hom] using h b
  have hinv := congrArg
    (fun z => TopPair.singularCohomologyMap (thomPairOverUnivIso F E).inv (finrank ℝ F) z) heq
  simpa [← TopPair.singularCohomologyMap_comp_apply] using hinv

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  (hι : Fintype.card ι = finrank ℝ F) (o : VectorBundleOrientation F E ι)
  (ω : Orientation ℝ F ι)
  (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
    R ℚ M (finrank ℝ F))

theorem existsUnique_compact_oriented_class :
    ∃! v : (thomPair F E).singularCohomology R ℚ M (finrank ℝ F),
      ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ v =
        orientedFiberClass hι o ω g b := by
  classical
  choose W hWo hcW hWe u hu using exists_local_oriented_class hι o ω g
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun b _ => mem_iUnion.mpr ⟨b,hcW b⟩)
  obtain ⟨v,hv⟩ := exists_singularCohomology_thomPairOver_biUnion s
    (fun i _ => hWo i)
    (fun i _ => ⟨trivializationAt F E i,inferInstance,hWe i⟩) u
    (fun i _ j _ b hi hj => (hu i b hi).trans (hu j b hj).symm)
  let z := TopPair.singularCohomologyMap
    ((thomPairOverUnivIso F E).inv ≫ thomPairOverMap F E hs) (finrank ℝ F) v
  have hz (b : B) : TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ z =
      orientedFiberClass hι o ω g b := by
    obtain ⟨i,hi,hbi⟩ := mem_iUnion₂.mp (hs (mem_univ b))
    dsimp only [z]
    rw [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairMap_comp_thomPairOverUnivIso_inv_comp_thomPairOverMap
        F E hs (Finset.subset_set_biUnion_of_mem hi) hbi,
      TopPair.singularCohomologyMap_comp_apply, hv i hi, hu i b hbi]
  exact ⟨z,hz,fun z' hz' => compact_fiber_ext (fun b => (hz' b).trans (hz b).symm)⟩

def compactOrientedClass : (thomPair F E).singularCohomology R ℚ M (finrank ℝ F) :=
  (existsUnique_compact_oriented_class hι o ω g).exists.choose

theorem compactOrientedClass_fiber (b : B) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _
      (compactOrientedClass hι o ω g) = orientedFiberClass hι o ω g b :=
  (existsUnique_compact_oriented_class hι o ω g).exists.choose_spec b

theorem compactOrientedClass_positive_coordinates (b : B) (a : E b ≃L[ℝ] F)
    (ha : Orientation.map ι a.toLinearEquiv (o b) = ω) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _
      (compactOrientedClass hι o ω g) =
      TopPair.singularCohomologyMap a.complZeroPairIso.hom _ g := by
  rw [compactOrientedClass_fiber]
  exact (orientedFiberClass_eq hι o ω g b a ha).symm

end KnotHolonomy.ContractRevision20261109.SourceRationalCompactOrientedThom
