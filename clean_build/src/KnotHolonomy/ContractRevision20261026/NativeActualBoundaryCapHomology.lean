import KnotHolonomy.FullContracts20261013.ExceptionalPairing

/-!
Actual boundary topology and boundary caps for the ORIGINAL compact blow-up.

The two original time-zero collar maps parametrize the entire intrinsic
boundary.  They are not new boundary data.  Their disjoint compact images
are open in that same boundary and are homeomorphic to the actual unit S³.
Original integral open excision and the exact pair sequence then supply
the missing boundary H1/H2 and original absolute-to-relative H2 bijection.

The following actual chain construction caps the boundary of the SAME
proper-transform source chain inside the SAME intrinsic ambient boundary.
No fundamental cycle, intersection form, Euler number, desired self-pairing,
or full Raw construction is invented or assumed as a substitute conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel

namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

universe u

variable {K : Representative}

abbrev OriginalBoundary (d : ImmersedDisk K) :=
  (𝓡∂ 4).boundary (GlobalBlowup d)

/-- The original outgoing collar at its original time zero, now typed in the
literal intrinsic boundary. -/
def originalOuterBoundaryMap (d : ImmersedDisk K) (s : UnitS3) : OriginalBoundary d :=
  ⟨globalOuterCollar d (s, globalCollarTimeZero d),
    (globalOuterCollar_boundary_iff_zero d _).mpr rfl⟩

/-- The original incoming collar at its original time zero. -/
def originalInnerBoundaryMap (d : ImmersedDisk K) (s : UnitS3) : OriginalBoundary d :=
  ⟨globalInnerCollar d (s, globalCollarTimeZero d),
    (globalInnerCollar_boundary_iff_zero d _).mpr rfl⟩

theorem originalOuterBoundaryMap_continuous (d : ImmersedDisk K) :
    Continuous (originalOuterBoundaryMap d) :=
  ((globalOuterCollar_smooth d).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem originalInnerBoundaryMap_continuous (d : ImmersedDisk K) :
    Continuous (originalInnerBoundaryMap d) :=
  ((globalInnerCollar_smooth d).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem originalOuterBoundaryMap_injective (d : ImmersedDisk K) :
    Injective (originalOuterBoundaryMap d) := by
  intro a b h
  exact congrArg Prod.fst ((globalOuterCollar_isOpenEmbedding d).injective
    (congrArg Subtype.val h))

theorem originalInnerBoundaryMap_injective (d : ImmersedDisk K) :
    Injective (originalInnerBoundaryMap d) := by
  intro a b h
  exact congrArg Prod.fst ((globalInnerCollar_isOpenEmbedding d).injective
    (congrArg Subtype.val h))

def originalOuterBoundaryHomeomorph (d : ImmersedDisk K) :
    UnitS3 ≃ₜ range (originalOuterBoundaryMap d) :=
  ((originalOuterBoundaryMap_continuous d).isClosedEmbedding
    (originalOuterBoundaryMap_injective d)).isEmbedding.toHomeomorph

def originalInnerBoundaryHomeomorph (d : ImmersedDisk K) :
    UnitS3 ≃ₜ range (originalInnerBoundaryMap d) :=
  ((originalInnerBoundaryMap_continuous d).isClosedEmbedding
    (originalInnerBoundaryMap_injective d)).isEmbedding.toHomeomorph

theorem originalBoundaryRanges_disjoint (d : ImmersedDisk K) :
    Disjoint (range (originalOuterBoundaryMap d)) (range (originalInnerBoundaryMap d)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨s, hs⟩ ⟨t, ht⟩
  have ho : q.val ∈ range (globalOuterCollar d) :=
    ⟨(s, globalCollarTimeZero d), congrArg Subtype.val hs⟩
  have hi : q.val ∈ range (globalInnerCollar d) :=
    ⟨(t, globalCollarTimeZero d), congrArg Subtype.val ht⟩
  exact Set.disjoint_left.mp (global_collar_ranges_disjoint d) ho hi

theorem originalBoundaryRanges_cover (d : ImmersedDisk K) :
    range (originalOuterBoundaryMap d) ∪ range (originalInnerBoundaryMap d) = univ := by
  apply Set.eq_univ_of_forall
  intro q
  have hq : q.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) := q.property
  rw [global_boundary_collar_ends d] at hq
  rcases hq with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, Subtype.ext hs⟩
  · exact Or.inr ⟨s, Subtype.ext hs⟩

theorem originalOuterBoundaryRange_isOpen (d : ImmersedDisk K) :
    IsOpen (range (originalOuterBoundaryMap d)) := by
  have hcomp : range (originalOuterBoundaryMap d) =
      (range (originalInnerBoundaryMap d))ᶜ := by
    ext q
    constructor
    · intro ho hi
      exact Set.disjoint_left.mp (originalBoundaryRanges_disjoint d) ho hi
    · intro hi
      have hq : q ∈ range (originalOuterBoundaryMap d) ∪
          range (originalInnerBoundaryMap d) := by rw [originalBoundaryRanges_cover]; trivial
      exact hq.resolve_right hi
  rw [hcomp]
  exact ((originalInnerBoundaryMap_continuous d).isClosedEmbedding
    (originalInnerBoundaryMap_injective d)).isClosed_range.isOpen_compl

theorem originalInnerBoundaryRange_isOpen (d : ImmersedDisk K) :
    IsOpen (range (originalInnerBoundaryMap d)) := by
  have hcomp : range (originalInnerBoundaryMap d) =
      (range (originalOuterBoundaryMap d))ᶜ := by
    ext q
    constructor
    · intro hi ho
      exact Set.disjoint_left.mp (originalBoundaryRanges_disjoint d) ho hi
    · intro ho
      have hq : q ∈ range (originalOuterBoundaryMap d) ∪
          range (originalInnerBoundaryMap d) := by rw [originalBoundaryRanges_cover]; trivial
      exact hq.resolve_left ho
  rw [hcomp]
  exact ((originalOuterBoundaryMap_continuous d).isClosedEmbedding
    (originalOuterBoundaryMap_injective d)).isClosed_range.isOpen_compl

/-- There are no actual chains supported in the empty subspace. This uses
the original carrier theorem already present in the exact baseline. -/
private theorem originalEmptyChainMap_zero (X : Type*) [TopologicalSpace X] :
    integralSingularChainMap (singularSubspaceInclusion (∅ : Set X)) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have hc : (integralSingularChainMap (singularSubspaceInclusion (∅ : Set X))).f n c ∈
      integralSingularChainsIn n (∅ : Set X) := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨c, rfl⟩
  rw [integralSingularChainsIn_empty] at hc
  exact hc

/-- The actual empty-subspace quotient map is an isomorphism, because its
defining chain map is zero. The source-only `RelativeEmpty` file was not a
native baseline owner; this small bridge is proved here in the new owner. -/
private def originalAbsoluteToRelativeEmptyEquiv (n : ℕ) (X : Type*) [TopologicalSpace X] :
    integralSingularHomology n X ≃ₗ[ℤ] integralRelativeHomology n (∅ : Set X) := by
  let π := (integralRelativeChainSequence (∅ : Set X)).g
  have hπ : IsIso π := by
    change IsIso (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (∅ : Set X))))
    rw [originalEmptyChainMap_zero]
    infer_instance
  have hi : IsIso (HomologicalComplex.homologyMap π n) := inferInstance
  exact LinearEquiv.ofBijective (integralAbsoluteToRelative n (∅ : Set X))
    ((ConcreteCategory.isIso_iff_bijective _).mp hi)

/-- This exact-sequence step is applied below with the actual two boundary
components, whose cover, separation and homology are all proved. -/
private theorem originalIntegralHomology_vanishes_of_disjoint_open_cover
    {X : Type*} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (hd : Disjoint A B)
    [Subsingleton (integralSingularHomology n A)]
    [Subsingleton (integralSingularHomology n B)] :
    Subsingleton (integralSingularHomology n X) := by
  have hAB : subspaceIntersection A B = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact Set.disjoint_left.mp hd hb b.property
  let : Subsingleton (integralRelativeHomology n (subspaceIntersection A B)) := by
    rw [hAB]
    exact ⟨fun a b => (originalAbsoluteToRelativeEmptyEquiv n B).symm.injective
      (Subsingleton.elim _ _)⟩
  let e := (integralRelativeOpenExcisionIso n A B hA hB hcover).toLinearEquiv
  let : Subsingleton (integralRelativeHomology n A) :=
    ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  obtain ⟨c, hc⟩ := (integralRelative_exact_absolute n A (a - b)).mp
    (Subsingleton.elim _ _)
  have hcz : c = 0 := Subsingleton.elim _ _
  simpa only [hcz, map_zero] using hc.symm

/-- Actual integral homology of the original intrinsic boundary vanishes in
every positive degree other than three.  The sphere model is proved above. -/
theorem originalBoundaryHomology_subsingleton (d : ImmersedDisk K)
    (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3) :
    Subsingleton (integralSingularHomology n (OriginalBoundary d)) := by
  let : Subsingleton (integralSingularHomology n UnitS3) :=
    integralSphereHomology_subsingleton 3 n E4 (by simp) hn hn3
  let eo := integralSingularHomologyHomotopyEquiv n
    (originalOuterBoundaryHomeomorph d).toHomotopyEquiv
  let ei := integralSingularHomologyHomotopyEquiv n
    (originalInnerBoundaryHomeomorph d).toHomotopyEquiv
  let : Subsingleton (integralSingularHomology n (range (originalOuterBoundaryMap d))) :=
    ⟨fun a b => eo.symm.injective (Subsingleton.elim _ _)⟩
  let : Subsingleton (integralSingularHomology n (range (originalInnerBoundaryMap d))) :=
    ⟨fun a b => ei.symm.injective (Subsingleton.elim _ _)⟩
  exact originalIntegralHomology_vanishes_of_disjoint_open_cover n
    (range (originalOuterBoundaryMap d)) (range (originalInnerBoundaryMap d))
    (originalOuterBoundaryRange_isOpen d) (originalInnerBoundaryRange_isOpen d)
    (originalBoundaryRanges_cover d) (originalBoundaryRanges_disjoint d)

theorem originalBoundaryH1ZeroGoal : IntegralTopology.BoundaryH1ZeroGoal := by
  intro K d
  exact originalBoundaryHomology_subsingleton d 1 (by decide) (by decide)

theorem originalBoundaryH2ZeroGoal : IntegralTopology.BoundaryH2ZeroGoal := by
  intro K d
  exact originalBoundaryHomology_subsingleton d 2 (by decide) (by decide)

/-- The actual quotient-induced map in the original contract is bijective;
no new homology carrier or replacement map is introduced. -/
theorem originalAbsoluteToRelativeH2_bijective (d : ImmersedDisk K) :
    Bijective (integralAbsoluteToRelative 2 ((𝓡∂ 4).boundary (GlobalBlowup d))) := by
  let := originalBoundaryHomology_subsingleton d 1 (by decide) (by decide)
  let := originalBoundaryHomology_subsingleton d 2 (by decide) (by decide)
  exact ⟨absoluteToRelative_injective_of_vanishingZ 2 _,
    absoluteToRelative_surjective_of_inclusion_injectiveZ 1 _
      (fun _ _ _ => Subsingleton.elim _ _)⟩

theorem originalAbsoluteToRelativeH2BijectiveGoal :
    IntegralTopology.AbsoluteToRelativeH2BijectiveGoal := by
  intro K d
  exact originalAbsoluteToRelativeH2_bijective d

open ExceptionalPairing

private theorem originalChainMap_boundary
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (i j : ℕ) (c : Chain i X) :
    (integralSingularChains Y).d i j ((integralSingularChainMap f).f i c) =
      (integralSingularChainMap f).f j ((integralSingularChains X).d i j c) := by
  exact congrArg
    (fun k : (integralSingularChains X).X i ⟶ (integralSingularChains Y).X j => k c)
    ((integralSingularChainMap f).comm i j)

private theorem originalBoundary_boundary
    {X : Type*} [TopologicalSpace X] (c : Chain 2 X) :
    (integralSingularChains X).d 1 0 ((integralSingularChains X).d 2 1 c) = 0 := by
  exact congrArg
    (fun k : (integralSingularChains X).X 2 ⟶ (integralSingularChains X).X 0 => k c)
    ((integralSingularChains X).d_comp_d 2 1 0)

/-- Every actual relative two-cycle in this original ambient manifold has
its actual boundary filled by an integral two-chain in the actual boundary.
The filler is constructed from the proved boundary H1, not postulated. -/
theorem originalAmbientTwoChain_has_boundary_cap (d : ImmersedDisk K)
    (q : Chain 2 (GlobalBlowup d))
    (hq : SupportedIn 1 ((𝓡∂ 4).boundary (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 2 1 q)) :
    ∃ a : Chain 2 (OriginalBoundary d),
      (integralSingularChains (GlobalBlowup d)).d 2 1 q =
        (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 1
          ((integralSingularChains (OriginalBoundary d)).d 2 1 a) := by
  obtain ⟨b, hb⟩ := hq
  have hbcycle : (integralSingularChains (OriginalBoundary d)).d 1 0 b = 0 := by
    apply integralSingularChainInclusion_injective 0 (OriginalBoundary d)
    rw [map_zero]
    calc
      (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 0
          ((integralSingularChains (OriginalBoundary d)).d 1 0 b) =
        (integralSingularChains (GlobalBlowup d)).d 1 0
          ((integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 1 b) :=
        (originalChainMap_boundary _ 1 0 b).symm
      _ = (integralSingularChains (GlobalBlowup d)).d 1 0
          ((integralSingularChains (GlobalBlowup d)).d 2 1 q) := by rw [hb]
      _ = 0 := originalBoundary_boundary q
  obtain ⟨a, ha⟩ := (integralSingularHomology_vanishing_iff 0 (OriginalBoundary d)).mp
    (originalBoundaryHomology_subsingleton d 1 (by decide) (by decide)) b hbcycle
  exact ⟨a, by rw [ha]; exact hb.symm⟩

/-- The original proper transform carries the SAME source boundary chain
into the intrinsic ambient boundary; chain naturality supplies the boundary
of the actual pushed-forward chain. -/
theorem originalSourceChain_boundary_supported (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d))
    (hz : SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 z)) :
    SupportedIn 1 ((𝓡∂ 4).boundary (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 2 1
        ((integralSingularChainMap (globalProperTransform d)).f 2 z)) := by
  rw [originalChainMap_boundary]
  change (integralSingularChainMap (globalProperTransform d)).f 1
      ((integralSingularChains (PuncturedSource d)).d 2 1 z) ∈
    LinearMap.range ((integralSingularChainMap
      (singularSubspaceInclusion ((𝓡∂ 4).boundary (GlobalBlowup d)))).f 1).hom
  rw [← integralSingularChainsIn_eq_range]
  apply integralSingularChainsIn_map 1 (globalProperTransform d)
  · intro p hp
    have hpre := Set.ext_iff.mp (globalProperTransform_boundary_preimage d) p
    exact hpre.mpr hp
  · rw [integralSingularChainsIn_eq_range]
    exact hz

/-- Actual capped cycle and original integral class for the SAME source
chain.  The cap is in the original ambient boundary, so every original
relative cocycle evaluates this cycle exactly as the proper-transform chain.
No local intersection number or normal Euler identity is asserted here. -/
theorem exists_originalSourceClass_with_boundary_cap (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d))
    (hz : SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 z)) :
    ∃ (a : Chain 2 (OriginalBoundary d)) (c : Chain 2 (GlobalBlowup d))
      (s : integralSingularHomology 2 (GlobalBlowup d)),
      c = (integralSingularChainMap (globalProperTransform d)).f 2 z -
        (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 2 a ∧
      RepresentsH2 c s ∧
      HomologousModulo 2 ((𝓡∂ 4).boundary (GlobalBlowup d))
        ((integralSingularChainMap (globalProperTransform d)).f 2 z) c ∧
      ∀ φ : Cochain 2 (GlobalBlowup d),
        RelativeCochain 2 ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
        φ c = φ ((integralSingularChainMap (globalProperTransform d)).f 2 z) := by
  let q := (integralSingularChainMap (globalProperTransform d)).f 2 z
  obtain ⟨a, ha⟩ := originalAmbientTwoChain_has_boundary_cap d q
    (originalSourceChain_boundary_supported d z hz)
  let c : Chain 2 (GlobalBlowup d) := q -
    (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 2 a
  have hc : (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 := by
    dsimp only [c]
    rw [map_sub, originalChainMap_boundary
      (singularSubspaceInclusion (OriginalBoundary d)) 2 1 a, ← ha, sub_self]
  let s : integralSingularHomology 2 (GlobalBlowup d) :=
    (integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).symm
      (Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles 1 (GlobalBlowup d)))
  refine ⟨a, c, s, rfl, ⟨hc, ?_⟩, ?_, ?_⟩
  · exact (integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).apply_symm_apply _
  · refine ⟨0, ?_⟩
    change q - c - (integralSingularChains (GlobalBlowup d)).d 3 2 0 ∈
      LinearMap.range ((integralSingularChainMap
        (singularSubspaceInclusion (OriginalBoundary d))).f 2).hom
    refine ⟨a, ?_⟩
    dsimp only [c]
    simp only [map_zero, sub_zero, sub_sub_cancel]
  · intro φ hφ
    have hcap : φ ((integralSingularChainMap
        (singularSubspaceInclusion (OriginalBoundary d))).f 2 a) = 0 :=
      hφ _ ⟨a, rfl⟩
    change φ (q - _) = φ q
    rw [map_sub, hcap, sub_zero]

/-- The original surface-class existence condition is supplied for every
actual source fundamental chain, using the constructed integral boundary cap. -/
theorem originalRepresentsSurfaceClass_exists (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z) :
    ∃ s : integralSingularHomology 2 (GlobalBlowup d), RepresentsSurfaceClass d z s := by
  obtain ⟨a, c, s, _, hclass, hrelative, _⟩ :=
    exists_originalSourceClass_with_boundary_cap d z hz.1
  exact ⟨s, c, hclass, hrelative⟩

/-- The same actual cap construction supplies the original class and connects
any original cap-realizing Q directly to evaluation on the same source chain.
The local signed intersection-to-evaluation theorem remains a separate duty. -/
theorem originalSourceClass_cap_evaluation (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z) :
    ∃ s : integralSingularHomology 2 (GlobalBlowup d),
      RepresentsSurfaceClass d z s ∧
      ∀ (zW : Chain 4 (GlobalBlowup d)) (Q : IntersectionForm d),
        RealizesIntersection d zW Q →
        ∀ (φ : Cochain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
          RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
          RepresentsH2 (capTwoFour (GlobalBlowup d) φ zW) h →
          Q h s = φ ((integralSingularChainMap (globalProperTransform d)).f 2 z) := by
  obtain ⟨a, c, s, _, hclass, hrelative, heval⟩ :=
    exists_originalSourceClass_with_boundary_cap d z hz.1
  refine ⟨s, ⟨c, hclass, hrelative⟩, ?_⟩
  intro zW Q hQ φ h hφ hcap
  exact (hQ.2 φ h s c hφ hcap hclass).trans (heval φ hφ.1)

private theorem originalThreeChain_boundary_boundary
    {X : Type*} [TopologicalSpace X] (b : Chain 3 X) :
    (integralSingularChains X).d 2 1 ((integralSingularChains X).d 3 2 b) = 0 := by
  exact congrArg
    (fun k : (integralSingularChains X).X 3 ⟶ (integralSingularChains X).X 1 => k b)
    ((integralSingularChains X).d_comp_d 3 2 1)

private theorem originalRepresentsH2_eq_of_actual_boundary
    {X : Type*} [TopologicalSpace X] {c e : Chain 2 X}
    {h k : integralSingularHomology 2 X}
    (hc : RepresentsH2 c h) (he : RepresentsH2 e k)
    (b : Chain 3 X) (hb : (integralSingularChains X).d 3 2 b = c - e) : h = k := by
  obtain ⟨hc, hcclass⟩ := hc
  obtain ⟨he, heclass⟩ := he
  apply (integralSingularHomologyCycleEquiv 1 X).injective
  rw [hcclass, heclass]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨b, ?_⟩
  apply Subtype.ext
  exact hb

/-- The actual vanishing of boundary H2 removes the cap ambiguity: original
cycles which agree modulo the original boundary represent the SAME original
absolute integral homology class.  The proof fills the actual boundary cycle
by an integral three-chain and exhibits an actual ambient boundary. -/
theorem originalRepresentsH2_eq_of_homologousModulo (d : ImmersedDisk K)
    {c e : Chain 2 (GlobalBlowup d)} {h k : integralSingularHomology 2 (GlobalBlowup d)}
    (hc : RepresentsH2 c h) (he : RepresentsH2 e k)
    (hce : HomologousModulo 2 ((𝓡∂ 4).boundary (GlobalBlowup d)) c e) : h = k := by
  obtain ⟨b, a, ha⟩ := hce
  have hacycle : (integralSingularChains (OriginalBoundary d)).d 2 1 a = 0 := by
    apply integralSingularChainInclusion_injective 1 (OriginalBoundary d)
    rw [map_zero]
    calc
      (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 1
          ((integralSingularChains (OriginalBoundary d)).d 2 1 a) =
        (integralSingularChains (GlobalBlowup d)).d 2 1
          ((integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 2 a) :=
        (originalChainMap_boundary _ 2 1 a).symm
      _ = (integralSingularChains (GlobalBlowup d)).d 2 1
          (c - e - (integralSingularChains (GlobalBlowup d)).d 3 2 b) := by rw [ha]
      _ = 0 := by
        rw [map_sub, map_sub, hc.choose, he.choose, originalThreeChain_boundary_boundary,
          sub_self, sub_self]
  obtain ⟨t, ht⟩ := (integralSingularHomology_vanishing_iff 1 (OriginalBoundary d)).mp
    (originalBoundaryHomology_subsingleton d 2 (by decide) (by decide)) a hacycle
  apply originalRepresentsH2_eq_of_actual_boundary hc he
    (b + (integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f 3 t)
  rw [map_add, originalChainMap_boundary, ht, ha]
  abel

/-- The original `RepresentsSurfaceClass` predicate determines one class;
choices of integral boundary cap cannot change the target of later pairing
or Euler comparisons.  This uses proved boundary H2, with no numerical
self-intersection or Euler assumption. -/
theorem originalRepresentsSurfaceClass_unique (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d))
    {s t : integralSingularHomology 2 (GlobalBlowup d)}
    (hs : RepresentsSurfaceClass d z s) (ht : RepresentsSurfaceClass d z t) : s = t := by
  obtain ⟨c, hc, b, a, ha⟩ := hs
  obtain ⟨e, he, b', a', ha'⟩ := ht
  apply originalRepresentsH2_eq_of_homologousModulo d hc he
  refine ⟨b' - b, a' - a, ?_⟩
  rw [map_sub, ha', ha, map_sub]
  abel

/-- Existence and uniqueness for the original predicate, supplied by actual
integral caps in the original boundary.  Source fundamental-chain existence
and the local Thom/intersection comparison remain distinct obligations. -/
theorem originalRepresentsSurfaceClass_existsUnique (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z) :
    ∃! s : integralSingularHomology 2 (GlobalBlowup d), RepresentsSurfaceClass d z s := by
  obtain ⟨s, hs⟩ := originalRepresentsSurfaceClass_exists d z hz
  exact ⟨s, hs, fun t ht => originalRepresentsSurfaceClass_unique d z ht hs⟩

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
