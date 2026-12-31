import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Actual relative H2 relations localize to a larger finite open union

SOURCE_ONLY_NOT_LEAN_CHECKED. The full original standard relative models,
integerCoefficient.u, arbitrary universe and literal inclusion maps are kept.
Only the finite compact simplex images of an actual degree3 boundary and an
actual A-degree2 correction are localized; no whole-space compactness,
genuine basis, relative H1 zero or relative inclusion injectivity is assumed.
This is a draft for future registration, not a kernel/canonical proof.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial BigOperators

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionRelationLocalization

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304ActualBarycentricChains Task0304ActualSmallChainFiniteSupport
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualRelativeMayerVietoris

private abbrev Rel (X : Type u) [TopologicalSpace X] (A : Set X) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (actualSingularPair X A).chainComplex integerCoefficient.{u}

private abbrev subsetChainMap (X : Type u) [TopologicalSpace X] (W : Set X) :
    actualChains ↥W ⟶ actualChains X :=
  SSet.chainComplexMap (TopCat.toSSet.map (actualSubsetInclusion X W))
    integerCoefficient.{u}

private abbrev nestedLeftChainMap (X : Type u) [TopologicalSpace X] (W A : Set X) :
    actualChains ↥(actualIntersectionInU X W A) ⟶ actualChains ↥A :=
  SSet.chainComplexMap (TopCat.toSSet.map (actualIntersectionToA X W A))
    integerCoefficient.{u}

private instance subsetChainMap_component_mono
    (X : Type u) [TopologicalSpace X] (W : Set X) (n : ℕ) :
    Mono ((subsetChainMap X W).f n) := by
  change Mono ((SSet.chainComplexMap (actualSingularPair X W).hom
    integerCoefficient.{u}).f n)
  infer_instance

private instance actualSimplexCompact (n : ℕ) :
    CompactSpace (SimplexCategory.toTop.{u}.obj ⦋n⦌) := by
  change CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n + 1))))
  infer_instance

/-- A literal lift of the SAME continuous singular simplex. -/
private def simplexLift (X : Type u) [TopologicalSpace X] (W : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ W) :
    (actualSingularSet ↥W) _⦋n⦌ :=
  ULift.up (TopCat.ofHom
    ⟨fun t => ⟨σ.down.hom t, h t⟩, σ.down.hom.continuous.subtype_mk h⟩)

private theorem simplexLift_map
    (X : Type u) [TopologicalSpace X] (W : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ W) :
    (TopCat.toSSet.map (actualSubsetInclusion X W)).app (op ⦋n⦌)
      (simplexLift X W σ h) = σ := by
  apply ULift.ext
  exact TopCat.ext (fun _ => rfl)

private theorem simplexLift_generator
    (X : Type u) [TopologicalSpace X] (W : Set X) {n : ℕ}
    (σ : (actualSingularSet X) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ W)
    (a : integerCoefficient.{u}) :
    ((subsetChainMap X W).f n).hom
      ((actualSingularSet ↥W).ιChainComplex (R := integerCoefficient.{u}) (simplexLift X W σ h) a) =
        (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ a := by
  have hm := SSet.ι_chainComplexMap_f (actualSingularSet ↥W)
    (actualSingularSet X) (TopCat.toSSet.map (actualSubsetInclusion X W))
    integerCoefficient.{u} (simplexLift X W σ h)
  rw [simplexLift_map] at hm
  exact congrArg (fun f : integerCoefficient.{u} ⟶ (actualChains X).X n => f.hom a) hm

/-- The A-simplex is lifted to the EXACT nested source of the pair (W,A∩W). -/
private def nestedSimplexLift (X : Type u) [TopologicalSpace X] (W A : Set X) {n : ℕ}
    (σ : (actualSingularSet ↥A) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, (σ.down.hom t : X) ∈ W) :
    (actualSingularSet ↥(actualIntersectionInU X W A)) _⦋n⦌ :=
  ULift.up (TopCat.ofHom
    ⟨fun t => ⟨⟨(σ.down.hom t : X), h t⟩, (σ.down.hom t).property⟩,
      (((continuous_subtype_val.comp σ.down.hom.continuous).subtype_mk h).subtype_mk _)⟩)

private theorem nestedSimplexLift_map
    (X : Type u) [TopologicalSpace X] (W A : Set X) {n : ℕ}
    (σ : (actualSingularSet ↥A) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, (σ.down.hom t : X) ∈ W) :
    (TopCat.toSSet.map (actualIntersectionToA X W A)).app (op ⦋n⦌)
      (nestedSimplexLift X W A σ h) = σ := by
  apply ULift.ext
  exact TopCat.ext (fun _ => rfl)

private theorem nestedSimplexLift_generator
    (X : Type u) [TopologicalSpace X] (W A : Set X) {n : ℕ}
    (σ : (actualSingularSet ↥A) _⦋n⦌)
    (h : ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, (σ.down.hom t : X) ∈ W)
    (a : integerCoefficient.{u}) :
    ((nestedLeftChainMap X W A).f n).hom
      ((actualSingularSet ↥(actualIntersectionInU X W A)).ιChainComplex (R := integerCoefficient.{u})
        (nestedSimplexLift X W A σ h) a) =
          (actualSingularSet ↥A).ιChainComplex (R := integerCoefficient.{u}) σ a := by
  have hm := SSet.ι_chainComplexMap_f
    (actualSingularSet ↥(actualIntersectionInU X W A))
    (actualSingularSet ↥A) (TopCat.toSSet.map (actualIntersectionToA X W A))
    integerCoefficient.{u} (nestedSimplexLift X W A σ h)
  rw [nestedSimplexLift_map] at hm
  exact congrArg (fun f : integerCoefficient.{u} ⟶ (actualChains ↥A).X n => f.hom a) hm

private theorem finite_chain_lift
    (X : Type u) [TopologicalSpace X] (W : Set X) (n : ℕ)
    (s : Finset ((actualSingularSet X) _⦋n⦌))
    (a : (actualSingularSet X) _⦋n⦌ → integerCoefficient.{u})
    (h : ∀ σ ∈ s, ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, σ.down.hom t ∈ W) :
    ∃ d : (actualChains ↥W).X n,
      ((subsetChainMap X W).f n).hom d =
        ∑ σ ∈ s, (actualSingularSet X).ιChainComplex (R := integerCoefficient.{u}) σ (a σ) := by
  classical
  let d : (actualChains ↥W).X n := ∑ σ ∈ s,
    if hσ : σ ∈ s then
      (actualSingularSet ↥W).ιChainComplex (R := integerCoefficient.{u}) (simplexLift X W σ (h σ hσ)) (a σ)
    else 0
  refine ⟨d, ?_⟩
  change ((subsetChainMap X W).f n).hom
    (∑ σ ∈ s, if hσ : σ ∈ s then
      (actualSingularSet ↥W).ιChainComplex (R := integerCoefficient.{u}) (simplexLift X W σ (h σ hσ)) (a σ)
    else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [dif_pos hσ]
  exact simplexLift_generator X W σ (h σ hσ) (a σ)

private theorem finite_nested_chain_lift
    (X : Type u) [TopologicalSpace X] (W A : Set X) (n : ℕ)
    (s : Finset ((actualSingularSet ↥A) _⦋n⦌))
    (a : (actualSingularSet ↥A) _⦋n⦌ → integerCoefficient.{u})
    (h : ∀ σ ∈ s, ∀ t : SimplexCategory.toTop.{u}.obj ⦋n⦌, (σ.down.hom t : X) ∈ W) :
    ∃ d : (actualChains ↥(actualIntersectionInU X W A)).X n,
      ((nestedLeftChainMap X W A).f n).hom d =
        ∑ σ ∈ s, (actualSingularSet ↥A).ιChainComplex (R := integerCoefficient.{u}) σ (a σ) := by
  classical
  let d : (actualChains ↥(actualIntersectionInU X W A)).X n := ∑ σ ∈ s,
    if hσ : σ ∈ s then
      (actualSingularSet ↥(actualIntersectionInU X W A)).ιChainComplex (R := integerCoefficient.{u})
        (nestedSimplexLift X W A σ (h σ hσ)) (a σ)
    else 0
  refine ⟨d, ?_⟩
  change ((nestedLeftChainMap X W A).f n).hom
    (∑ σ ∈ s, if hσ : σ ∈ s then
      (actualSingularSet ↥(actualIntersectionInU X W A)).ιChainComplex (R := integerCoefficient.{u})
        (nestedSimplexLift X W A σ (h σ hσ)) (a σ)
    else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [dif_pos hσ]
  exact nestedSimplexLift_generator X W A σ (h σ hσ) (a σ)

private def coverUnion (X : Type u) (L : List (Set X)) : Set X :=
  ⋃₀ (fun U : Set X => U ∈ L)

private theorem compact_finite_union
    (X : Type u) [TopologicalSpace X] (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ U ∈ F, IsOpen U) (hcover : ⋃₀ F = Set.univ)
    (K : Set X) (hK : IsCompact K) :
    ∃ L : List (Set X), L ≠ [] ∧ (∀ U ∈ L, U ∈ F) ∧ K ⊆ coverUnion X L := by
  classical
  let U : ↥F → Set X := Subtype.val
  have hKU : K ⊆ ⋃ i : ↥F, U i := by
    intro x hx
    have hxF : x ∈ ⋃₀ F := by rw [hcover]; exact Set.mem_univ x
    obtain ⟨V,hVF,hxV⟩ := Set.mem_sUnion.mp hxF
    exact Set.mem_iUnion.mpr ⟨⟨V,hVF⟩,hxV⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun i => hopen i.val i.property) hKU
  obtain ⟨U0,hU0⟩ := hF
  let i0 : ↥F := ⟨U0,hU0⟩
  let t' : Finset ↥F := insert i0 t
  let L : List (Set X) := t'.toList.map Subtype.val
  have hmem (i : ↥F) (hi : i ∈ t') : i.val ∈ L :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · intro hnil
    have hi := hmem i0 (Finset.mem_insert_self i0 t)
    simpa only [hnil, List.not_mem_nil] using hi
  · intro V hVL
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hVL
    exact i.property
  · intro x hx
    obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_sUnion.mpr
      ⟨i.val, hmem i (Finset.mem_insert_of_mem hit), hxi⟩


/-- Adjoin all old cover members to a finite cover of both boundary supports. -/
private theorem boundary_chains_localize_enlarge
    (X : Type u) [TopologicalSpace X] (A : Set X)
    (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ U ∈ F, IsOpen U) (hcover : ⋃₀ F = Set.univ)
    (L0 : List (Set X)) (hL0F : ∀ U ∈ L0, U ∈ F)
    (c : (actualChains X).X 3) (a : (actualChains ↥A).X 2) :
    ∃ L : List (Set X), L ≠ [] ∧ (∀ U ∈ L, U ∈ F) ∧
      (∀ U ∈ L0, U ∈ L) ∧
      ∃ cW : (actualChains ↥(coverUnion X L)).X 3,
      ∃ aW : (actualChains ↥(actualIntersectionInU X (coverUnion X L) A)).X 2,
        ((subsetChainMap X (coverUnion X L)).f 3).hom cW = c ∧
        ((nestedLeftChainMap X (coverUnion X L) A).f 2).hom aW = a := by
  classical
  obtain ⟨s, b, hc⟩ := actualChain_finite_expression X 3 c
  obtain ⟨t, d, ha⟩ := actualChain_finite_expression ↥A 2 a
  letI : CompactSpace ↥(unop ((SimplexCategory.toTop.{u}.op).obj (op ⦋3⦌))) := by
    change CompactSpace (SimplexCategory.toTop.{u}.obj ⦋3⦌)
    exact actualSimplexCompact 3
  letI : CompactSpace ↥(unop ((SimplexCategory.toTop.{u}.op).obj (op ⦋2⦌))) := by
    change CompactSpace (SimplexCategory.toTop.{u}.obj ⦋2⦌)
    exact actualSimplexCompact 2
  let KX : Set X := ⋃ σ ∈ s, Set.range (fun q => σ.down.hom q)
  let KA : Set X := ⋃ σ ∈ t, Set.range (fun q => (σ.down.hom q : X))
  have hKX : IsCompact KX := s.isCompact_biUnion
    (fun σ _ => isCompact_range σ.down.hom.continuous)
  have hKA : IsCompact KA := t.isCompact_biUnion
    (fun σ _ => isCompact_range (continuous_subtype_val.comp σ.down.hom.continuous))
  obtain ⟨N,hN,hNF,hKN⟩ := compact_finite_union X F hF hopen hcover
    (KX ∪ KA) (hKX.union hKA)
  let L : List (Set X) := L0 ++ N
  have hNIn : ∀ U ∈ N, U ∈ L := fun U hU => List.mem_append.mpr (Or.inr hU)
  have hOld : ∀ U ∈ L0, U ∈ L := fun U hU => List.mem_append.mpr (Or.inl hU)
  have hKL : KX ∪ KA ⊆ coverUnion X L := by
    intro x hx
    obtain ⟨U,hUN,hxU⟩ := Set.mem_sUnion.mp (hKN hx)
    exact Set.mem_sUnion.mpr ⟨U,hNIn U hUN,hxU⟩
  have hcValues : ∀ σ ∈ s, ∀ q : SimplexCategory.toTop.{u}.obj ⦋3⦌,
      σ.down.hom q ∈ coverUnion X L := by
    intro σ hσ q
    exact hKL (Or.inl (Set.mem_iUnion₂.mpr ⟨σ,hσ,Set.mem_range_self q⟩))
  have haValues : ∀ σ ∈ t, ∀ q : SimplexCategory.toTop.{u}.obj ⦋2⦌,
      (σ.down.hom q : X) ∈ coverUnion X L := by
    intro σ hσ q
    exact hKL (Or.inr (Set.mem_iUnion₂.mpr ⟨σ,hσ,Set.mem_range_self q⟩))
  obtain ⟨cW,hcW⟩ := finite_chain_lift X (coverUnion X L) 3 s b hcValues
  obtain ⟨aW,haW⟩ := finite_nested_chain_lift X (coverUnion X L) A 2 t d haValues
  refine ⟨L, ?_, ?_, hOld, cW, aW, hcW.trans hc.symm, haW.trans ha.symm⟩
  · intro hnil
    have hNs : N = [] := (List.append_eq_nil_iff.mp hnil).2
    exact hN hNs
  · intro U hUL
    rcases List.mem_append.mp hUL with hU | hU
    · exact hL0F U hU
    · exact hNF U hU

/-- A zero class has a genuine relative degree-three boundary representative. -/
private theorem cycle_zero_has_boundary
    (Q : ChainComplex (ModuleCat.{u} ℤ) ℕ) (r : Q.cycles 2)
    (hr : (Q.homologyπ 2).hom r = 0) :
    ∃ b : Q.X 3, (Q.d 3 2).hom b = (Q.iCycles 2).hom r := by
  let S : ShortComplex (ModuleCat.{u} ℤ) :=
    ShortComplex.mk (Q.toCycles 3 2) (Q.homologyπ 2) (Q.toCycles_comp_homologyπ 3 2)
  have hExact : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (Q.homologyIsCokernel 3 2 ((ComplexShape.down ℕ).prev_eq' (by decide)))
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hExact r hr
  have hi := congrArg (fun f : Q.X 3 ⟶ Q.X 2 => f.hom b) (Q.toCycles_i 3 2)
  refine ⟨b, ?_⟩
  calc
    (Q.d 3 2).hom b = (Q.iCycles 2).hom ((Q.toCycles 3 2).hom b) := hi.symm
    _ = (Q.iCycles 2).hom r := by rw [hb]

/-- Conversely an actual relative boundary has zero original homology class. -/
private theorem cycle_boundary_has_zero
    (Q : ChainComplex (ModuleCat.{u} ℤ) ℕ) (r : Q.cycles 2) (b : Q.X 3)
    (hb : (Q.d 3 2).hom b = (Q.iCycles 2).hom r) :
    (Q.homologyπ 2).hom r = 0 := by
  have hcycle : (Q.toCycles 3 2).hom b = r := by
    apply (ModuleCat.mono_iff_injective (Q.iCycles 2)).mp inferInstance
    have hi := congrArg (fun f : Q.X 3 ⟶ Q.X 2 => f.hom b) (Q.toCycles_i 3 2)
    exact hi.trans hb
  have hz := congrArg (fun f : Q.X 3 ⟶ Q.homology 2 => f.hom b)
    (Q.toCycles_comp_homologyπ 3 2)
  calc
    (Q.homologyπ 2).hom r =
        (Q.homologyπ 2).hom ((Q.toCycles 3 2).hom b) := by rw [hcycle]
    _ = 0 := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using hz

private theorem projection_naturality {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    SSet.chainComplexMap f.right integerCoefficient.{u} ≫ Q.chainComplexπ integerCoefficient.{u} =
      P.chainComplexπ integerCoefficient.{u} ≫ SSetPair.chainComplexMap f integerCoefficient.{u} :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app integerCoefficient.{u}).naturality f

private theorem absolute_pair_square
    (X : Type u) [TopologicalSpace X] (W A : Set X) :
    SSet.chainComplexMap (actualSubsetSourcePair X W A).hom integerCoefficient.{u} ≫
        subsetChainMap X W =
      nestedLeftChainMap X W A ≫
        SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u} := by
  let f := actualSubsetPairMap X W A
  symm
  change SSet.chainComplexMap f.left integerCoefficient.{u} ≫
      SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u} =
    SSet.chainComplexMap (actualSubsetSourcePair X W A).hom integerCoefficient.{u} ≫
      SSet.chainComplexMap f.right integerCoefficient.{u}
  simpa only [SSet.chainComplexMap, Functor.map_comp, Functor.id_map] using
    congrArg
      (fun g => ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
        integerCoefficient.{u}).map g) f.w

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf, hg, h]
  · exact h

private theorem subset_to_global
    (X : Type u) [TopologicalSpace X] (W0 W A : Set X) (h : W0 ⊆ W) :
    actualRelativeSubsetMap X W0 W A h ≫ actualSubsetPairMap X W A =
      actualSubsetPairMap X W0 A := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem absolute_between_square
    (X : Type u) [TopologicalSpace X] (W0 W A : Set X) (h : W0 ⊆ W) :
    SSet.chainComplexMap (actualRelativeSubsetMap X W0 W A h).right integerCoefficient.{u} ≫
        subsetChainMap X W = subsetChainMap X W0 := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
  change F.map (actualRelativeSubsetMap X W0 W A h).right ≫
      F.map (TopCat.toSSet.map (actualSubsetInclusion X W)) =
    F.map (TopCat.toSSet.map (actualSubsetInclusion X W0))
  rw [← Functor.map_comp]
  congr 1

/-- A globally zero local class has an absolute boundary plus an A correction. -/
private theorem zero_image_absolute_witness
    (X : Type u) [TopologicalSpace X] (W0 A : Set X)
    (z : ((actualSubsetSourcePair X W0 A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ))
    (hz : (SSetPair.homologyMap (actualSubsetPairMap X W0 A)
      integerCoefficient.{u} 2).hom z = 0) :
    ∃ r0 : ((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).cycles 2,
    ∃ c0 : (actualChains ↥W0).X 2,
    ∃ c3 : (actualChains X).X 3,
    ∃ a2 : (actualChains ↥A).X 2,
      ((((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).homologyπ 2).hom r0 = z) ∧
      ((((actualSubsetSourcePair X W0 A).chainComplexπ integerCoefficient.{u}).f 2).hom c0 =
        (((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).iCycles 2).hom r0) ∧
      ((subsetChainMap X W0).f 2).hom c0 - ((actualChains X).d 3 2).hom c3 =
        ((SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 2).hom a2 := by
  let P0 := actualSubsetSourcePair X W0 A
  let P := actualSingularPair X A
  let Q0 := P0.chainComplex integerCoefficient.{u}
  let Q := P.chainComplex integerCoefficient.{u}
  let π0 := P0.chainComplexπ integerCoefficient.{u}
  let π := P.chainComplexπ integerCoefficient.{u}
  let i := SSet.chainComplexMap P.hom integerCoefficient.{u}
  let j0 := subsetChainMap X W0
  let f := actualSubsetPairMap X W0 A
  let ρ := SSetPair.chainComplexMap f integerCoefficient.{u}
  obtain ⟨r0,hr0⟩ := (ModuleCat.epi_iff_surjective (Q0.homologyπ 2)).mp inferInstance z
  obtain ⟨c0,hc0⟩ := (ModuleCat.epi_iff_surjective (π0.f 2)).mp inferInstance
    ((Q0.iCycles 2).hom r0)
  let r : Q.cycles 2 := (HomologicalComplex.cyclesMap ρ 2).hom r0
  have hπcycle := congrArg
    (fun g : Q0.cycles 2 ⟶ Q.homology 2 => g.hom r0)
    (HomologicalComplex.homologyπ_naturality ρ 2)
  have hr : (Q.homologyπ 2).hom r = 0 := by
    calc
      (Q.homologyπ 2).hom r =
          (SSetPair.homologyMap f integerCoefficient.{u} 2).hom
            ((Q0.homologyπ 2).hom r0) := hπcycle.symm
      _ = 0 := by rw [hr0]; exact hz
  obtain ⟨b3,hb3⟩ := cycle_zero_has_boundary Q r hr
  obtain ⟨c3,hc3⟩ := (ModuleCat.epi_iff_surjective (π.f 3)).mp inferInstance b3
  have hProjection : (π.f 2).hom ((j0.f 2).hom c0) = (Q.iCycles 2).hom r := by
    have hp := congrArg
      (fun g : actualChains ↥W0 ⟶ Q => (g.f 2).hom c0) (projection_naturality f)
    have hi := congrArg
      (fun g : Q0.cycles 2 ⟶ Q.X 2 => g.hom r0) (HomologicalComplex.cyclesMap_i ρ 2)
    calc
      (π.f 2).hom ((j0.f 2).hom c0) = (ρ.f 2).hom ((π0.f 2).hom c0) := hp
      _ = (Q.iCycles 2).hom r := by rw [hc0]; exact hi.symm
  have hProjectionD : (π.f 2).hom (((actualChains X).d 3 2).hom c3) =
      (Q.iCycles 2).hom r := by
    have hn := congrArg
      (fun g : (actualChains X).X 3 ⟶ Q.X 2 => g.hom c3) (π.comm 3 2).symm
    calc
      (π.f 2).hom (((actualChains X).d 3 2).hom c3) =
          (Q.d 3 2).hom ((π.f 3).hom c3) := hn
      _ = (Q.iCycles 2).hom r := by rw [hc3]; exact hb3
  have hker : (π.f 2).hom
      ((j0.f 2).hom c0 - ((actualChains X).d 3 2).hom c3) = 0 := by
    rw [map_sub, hProjection, hProjectionD, sub_self]
  let S : ShortComplex (ModuleCat.{u} ℤ) :=
    ShortComplex.mk (i.f 2) (π.f 2) (P.chainComplex_condition_f integerCoefficient.{u} 2)
  have hExact : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (P.isColimitCokernelCoforkChainComplexX integerCoefficient.{u} 2)
  obtain ⟨a2,ha2⟩ := (ShortComplex.moduleCat_exact_iff S).mp hExact
    ((j0.f 2).hom c0 - ((actualChains X).d 3 2).hom c3) hker
  exact ⟨r0,c0,c3,a2,hr0,hc0,ha2.symm⟩

/-- The finite lifted boundary kills the SAME source class after enlargement. -/
private theorem localized_boundary_kills_image
    (X : Type u) [TopologicalSpace X] (W0 W A : Set X) (hIncl : W0 ⊆ W)
    (r0 : ((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).cycles 2)
    (c0 : (actualChains ↥W0).X 2)
    (c3 : (actualChains X).X 3) (a2 : (actualChains ↥A).X 2)
    (hc0 : (((actualSubsetSourcePair X W0 A).chainComplexπ integerCoefficient.{u}).f 2).hom c0 =
      (((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).iCycles 2).hom r0)
    (hrel : ((subsetChainMap X W0).f 2).hom c0 - ((actualChains X).d 3 2).hom c3 =
      ((SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 2).hom a2)
    (c3W : (actualChains ↥W).X 3)
    (a2W : (actualChains ↥(actualIntersectionInU X W A)).X 2)
    (hc3W : ((subsetChainMap X W).f 3).hom c3W = c3)
    (ha2W : ((nestedLeftChainMap X W A).f 2).hom a2W = a2) :
    (SSetPair.homologyMap (actualRelativeSubsetMap X W0 W A hIncl)
      integerCoefficient.{u} 2).hom
        ((((actualSubsetSourcePair X W0 A).chainComplex integerCoefficient.{u}).homologyπ 2).hom r0) = 0 := by
  let P0 := actualSubsetSourcePair X W0 A
  let PW := actualSubsetSourcePair X W A
  let P := actualSingularPair X A
  let Q0 := P0.chainComplex integerCoefficient.{u}
  let QW := PW.chainComplex integerCoefficient.{u}
  let π0 := P0.chainComplexπ integerCoefficient.{u}
  let πW := PW.chainComplexπ integerCoefficient.{u}
  let iW := SSet.chainComplexMap PW.hom integerCoefficient.{u}
  let i := SSet.chainComplexMap P.hom integerCoefficient.{u}
  let f := actualRelativeSubsetMap X W0 W A hIncl
  let ρ := SSetPair.chainComplexMap f integerCoefficient.{u}
  let k := SSet.chainComplexMap f.right integerCoefficient.{u}
  let j := subsetChainMap X W
  let j0 := subsetChainMap X W0
  let l := nestedLeftChainMap X W A
  let cW : (actualChains ↥W).X 2 := (k.f 2).hom c0
  have hLocal : cW - ((actualChains ↥W).d 3 2).hom c3W = (iW.f 2).hom a2W := by
    apply (ModuleCat.mono_iff_injective (j.f 2)).mp inferInstance
    have hk := congrArg
      (fun g : actualChains ↥W0 ⟶ actualChains X => (g.f 2).hom c0)
      (absolute_between_square X W0 W A hIncl)
    have hj := congrArg
      (fun g : (actualChains ↥W).X 3 ⟶ (actualChains X).X 2 => g.hom c3W)
      (j.comm 3 2)
    have hs := congrArg
      (fun g : (actualChains ↥(actualIntersectionInU X W A)).X 2 ⟶
        (actualChains X).X 2 => g.hom a2W)
      (congrArg (fun g => g.f 2) (absolute_pair_square X W A))
    change (j.f 2).hom ((k.f 2).hom c0) = (j0.f 2).hom c0 at hk
    change ((actualChains X).d 3 2).hom ((j.f 3).hom c3W) =
      (j.f 2).hom (((actualChains ↥W).d 3 2).hom c3W) at hj
    change (j.f 2).hom ((iW.f 2).hom a2W) =
      (i.f 2).hom ((l.f 2).hom a2W) at hs
    calc
      (j.f 2).hom (cW - ((actualChains ↥W).d 3 2).hom c3W) =
          (j.f 2).hom cW - (j.f 2).hom (((actualChains ↥W).d 3 2).hom c3W) := map_sub _ _ _
      _ = (j0.f 2).hom c0 - ((actualChains X).d 3 2).hom c3 := by
        change (j.f 2).hom ((k.f 2).hom c0) -
          (j.f 2).hom (((actualChains ↥W).d 3 2).hom c3W) = _
        rw [hk, hj.symm, hc3W]
      _ = (i.f 2).hom a2 := hrel
      _ = (i.f 2).hom ((l.f 2).hom a2W) := by rw [ha2W]
      _ = (j.f 2).hom ((iW.f 2).hom a2W) := hs.symm
  let rW : QW.cycles 2 := (HomologicalComplex.cyclesMap ρ 2).hom r0
  have hCycleImage : (QW.iCycles 2).hom rW = (πW.f 2).hom cW := by
    have hi := congrArg
      (fun g : Q0.cycles 2 ⟶ QW.X 2 => g.hom r0)
      (HomologicalComplex.cyclesMap_i ρ 2)
    have hp := congrArg
      (fun g : actualChains ↥W0 ⟶ QW => (g.f 2).hom c0)
      (projection_naturality f)
    calc
      (QW.iCycles 2).hom rW = (ρ.f 2).hom ((Q0.iCycles 2).hom r0) := hi
      _ = (ρ.f 2).hom ((π0.f 2).hom c0) := by rw [hc0]
      _ = (πW.f 2).hom cW := hp.symm
  have hProjectionRel : (πW.f 2).hom cW =
      (πW.f 2).hom (((actualChains ↥W).d 3 2).hom c3W) := by
    have hz := congrArg
      (fun g : (actualChains ↥(actualIntersectionInU X W A)).X 2 ⟶ QW.X 2 => g.hom a2W)
      (PW.chainComplex_condition_f integerCoefficient.{u} 2)
    have hp : (πW.f 2).hom (cW - ((actualChains ↥W).d 3 2).hom c3W) = 0 := by
      rw [hLocal]
      exact hz
    exact sub_eq_zero.mp (by simpa only [map_sub] using hp)
  have hBoundary : (QW.d 3 2).hom ((πW.f 3).hom c3W) = (QW.iCycles 2).hom rW := by
    have hd := congrArg
      (fun g : (actualChains ↥W).X 3 ⟶ QW.X 2 => g.hom c3W) (πW.comm 3 2)
    calc
      (QW.d 3 2).hom ((πW.f 3).hom c3W) =
          (πW.f 2).hom (((actualChains ↥W).d 3 2).hom c3W) := hd
      _ = (πW.f 2).hom cW := hProjectionRel.symm
      _ = (QW.iCycles 2).hom rW := hCycleImage.symm
  have hZero : (QW.homologyπ 2).hom rW = 0 :=
    cycle_boundary_has_zero QW rW ((πW.f 3).hom c3W) hBoundary
  have hn := congrArg
    (fun g : Q0.cycles 2 ⟶ QW.homology 2 => g.hom r0)
    (HomologicalComplex.homologyπ_naturality ρ 2)
  change (HomologicalComplex.homologyMap ρ 2).hom ((Q0.homologyπ 2).hom r0) = 0
  calc
    (HomologicalComplex.homologyMap ρ 2).hom ((Q0.homologyπ 2).hom r0) =
        (QW.homologyπ 2).hom rW := hn
    _ = 0 := hZero

/-- A relation that vanishes in the whole space vanishes in a larger finite
union of ORIGINAL cover members, while retaining every originally chosen one. -/
theorem actual_relative_h2_finite_open_union_relation_localization :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (F : Set (Set X)) (hF : F.Nonempty)
      (hopen : ∀ U ∈ F, IsOpen U) (hcover : ⋃₀ F = Set.univ)
      (L0 : List (Set X)) (hne0 : L0 ≠ []) (hL0F : ∀ U ∈ L0, U ∈ F)
      (z : ((actualSubsetSourcePair X (⋃₀ (fun U : Set X => U ∈ L0)) A).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ))
      (hz : (SSetPair.homologyMap
        (actualSubsetPairMap X (⋃₀ (fun U : Set X => U ∈ L0)) A)
        integerCoefficient.{u} 2).hom z = 0),
      ∃ L : List (Set X), L ≠ [] ∧ (∀ U ∈ L, U ∈ F) ∧
        (∀ U ∈ L0, U ∈ L) ∧
        ∃ hIncl : (⋃₀ (fun U : Set X => U ∈ L0)) ⊆ (⋃₀ (fun U : Set X => U ∈ L)),
          (SSetPair.homologyMap
            (actualRelativeSubsetMap X (⋃₀ (fun U : Set X => U ∈ L0))
              (⋃₀ (fun U : Set X => U ∈ L)) A hIncl)
            integerCoefficient.{u} 2).hom z = 0 := by
  intro X _ A F hF hopen hcover L0 hne0 hL0F z hz
  classical
  let W0 : Set X := coverUnion X L0
  obtain ⟨r0,c0,c3,a2,hr0,hc0,hrel⟩ := zero_image_absolute_witness X W0 A z hz
  obtain ⟨L,hne,hLF,hOld,c3W,a2W,hc3W,ha2W⟩ :=
    boundary_chains_localize_enlarge X A F hF hopen hcover L0 hL0F c3 a2
  have hIncl : W0 ⊆ coverUnion X L := by
    intro x hx
    obtain ⟨U,hUL0,hxU⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨U,hOld U hUL0,hxU⟩
  refine ⟨L,hne,hLF,hOld,hIncl,?_⟩
  have hZero := localized_boundary_kills_image X W0 (coverUnion X L) A hIncl
    r0 c0 c3 a2 hc0 hrel c3W a2W hc3W ha2W
  rw [hr0] at hZero
  exact hZero

end KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionRelationLocalization
