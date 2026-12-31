import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Actual relative H2 localization to a finite open union

SOURCE_ONLY: complete proof draft, not registered, elaborated, kernel checked,
independently reviewed, or adopted. The pair is the original singular-subset
pair, with the original universe-u integer coefficient and literal inclusions.
Only compact images of the two finite chain expressions are used. No genuine
basis, connectedness, or relative H1 vanishing is a premise of localization.

The open family is nonempty, including when the actual ambient space is empty.
This supplies a nonempty finite list even for a zero chain. No assertion about
an empty-index family, local meridian functional, or global Thom gluing occurs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial BigOperators

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionLocalization

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304ActualBarycentricChains Task0304ActualSmallChainFiniteSupport
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge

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

/-- The SAME selected finite union contains BOTH absolute and A-boundary chains. -/
private theorem two_chains_localize
    (X : Type u) [TopologicalSpace X] (A : Set X)
    (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ U ∈ F, IsOpen U) (hcover : ⋃₀ F = Set.univ)
    (c : (actualChains X).X 2) (a : (actualChains ↥A).X 1) :
    ∃ L : List (Set X), L ≠ [] ∧ (∀ U ∈ L, U ∈ F) ∧
      ∃ cW : (actualChains ↥(coverUnion X L)).X 2,
      ∃ aW : (actualChains ↥(actualIntersectionInU X (coverUnion X L) A)).X 1,
        ((subsetChainMap X (coverUnion X L)).f 2).hom cW = c ∧
        ((nestedLeftChainMap X (coverUnion X L) A).f 1).hom aW = a := by
  classical
  obtain ⟨s, b, hc⟩ := actualChain_finite_expression X 2 c
  obtain ⟨t, d, ha⟩ := actualChain_finite_expression ↥A 1 a
  letI : CompactSpace ↥(unop ((SimplexCategory.toTop.{u}.op).obj (op ⦋2⦌))) := by
    change CompactSpace (SimplexCategory.toTop.{u}.obj ⦋2⦌)
    exact actualSimplexCompact 2
  letI : CompactSpace ↥(unop ((SimplexCategory.toTop.{u}.op).obj (op ⦋1⦌))) := by
    change CompactSpace (SimplexCategory.toTop.{u}.obj ⦋1⦌)
    exact actualSimplexCompact 1
  let KX : Set X := ⋃ σ ∈ s, Set.range (fun q => σ.down.hom q)
  let KA : Set X := ⋃ σ ∈ t, Set.range (fun q => (σ.down.hom q : X))
  have hKX : IsCompact KX := s.isCompact_biUnion
    (fun σ _ => isCompact_range σ.down.hom.continuous)
  have hKA : IsCompact KA := t.isCompact_biUnion
    (fun σ _ => isCompact_range (continuous_subtype_val.comp σ.down.hom.continuous))
  obtain ⟨L,hL,hLF,hKL⟩ := compact_finite_union X F hF hopen hcover
    (KX ∪ KA) (hKX.union hKA)
  have hcValues : ∀ σ ∈ s, ∀ q : SimplexCategory.toTop.{u}.obj ⦋2⦌,
      σ.down.hom q ∈ coverUnion X L := by
    intro σ hσ q
    apply hKL
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨σ,hσ,Set.mem_range_self q⟩)
  have haValues : ∀ σ ∈ t, ∀ q : SimplexCategory.toTop.{u}.obj ⦋1⦌,
      (σ.down.hom q : X) ∈ coverUnion X L := by
    intro σ hσ q
    apply hKL
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨σ,hσ,Set.mem_range_self q⟩)
  obtain ⟨cW,hcW⟩ := finite_chain_lift X (coverUnion X L) 2 s b hcValues
  obtain ⟨aW,haW⟩ := finite_nested_chain_lift X (coverUnion X L) A 1 t d haValues
  exact ⟨L,hL,hLF,cW,aW,hcW.trans hc.symm,haW.trans ha.symm⟩

private theorem relative_representative
    (X : Type u) [TopologicalSpace X] (A : Set X)
    (z : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)) :
    ∃ r : (Rel X A).cycles 2,
    ∃ c : (actualChains X).X 2,
    ∃ a : (actualChains ↥A).X 1,
      ((Rel X A).homologyπ 2).hom r = z ∧
      (((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 2).hom c =
        ((Rel X A).iCycles 2).hom r ∧
      ((SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 1).hom a =
        ((actualChains X).d 2 1).hom c := by
  let P := actualSingularPair X A
  let Q := Rel X A
  let π := P.chainComplexπ integerCoefficient.{u}
  let i := SSet.chainComplexMap P.hom integerCoefficient.{u}
  obtain ⟨r,hr⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ 2)).mp inferInstance z
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective (π.f 2)).mp inferInstance
    ((Q.iCycles 2).hom r)
  have hClosed : (Q.d 2 1).hom ((Q.iCycles 2).hom r) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg
      (fun f : Q.cycles 2 ⟶ Q.X 1 => f.hom r) (Q.iCycles_d 2 1)
  have hπd : (π.f 1).hom (((actualChains X).d 2 1).hom c) = 0 := by
    have hn := congrArg
      (fun f : (actualChains X).X 2 ⟶ Q.X 1 => f.hom c) (π.comm 2 1).symm
    calc
      (π.f 1).hom (((actualChains X).d 2 1).hom c) =
          (Q.d 2 1).hom ((π.f 2).hom c) := hn
      _ = 0 := by rw [hc]; exact hClosed
  let S : ShortComplex (ModuleCat.{u} ℤ) :=
    ShortComplex.mk (i.f 1) (π.f 1) (P.chainComplex_condition_f integerCoefficient.{u} 1)
  have hExact : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (P.isColimitCokernelCoforkChainComplexX integerCoefficient.{u} 1)
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hExact
    (((actualChains X).d 2 1).hom c) hπd
  exact ⟨r,c,a,hr,hc,ha⟩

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

/-- Construct the actual restricted relative cycle, then compare its actual class. -/
private theorem class_from_local_chains
    (X : Type u) [TopologicalSpace X] (W A : Set X)
    (r : (Rel X A).cycles 2)
    (c : (actualChains X).X 2) (a : (actualChains ↥A).X 1)
    (hc : (((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 2).hom c =
      ((Rel X A).iCycles 2).hom r)
    (ha : ((SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 1).hom a =
      ((actualChains X).d 2 1).hom c)
    (cW : (actualChains ↥W).X 2)
    (aW : (actualChains ↥(actualIntersectionInU X W A)).X 1)
    (hcW : ((subsetChainMap X W).f 2).hom cW = c)
    (haW : ((nestedLeftChainMap X W A).f 1).hom aW = a) :
    ∃ w : ((actualSubsetSourcePair X W A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ),
      (SSetPair.homologyMap (actualSubsetPairMap X W A) integerCoefficient.{u} 2).hom w =
        ((Rel X A).homologyπ 2).hom r := by
  let P := actualSingularPair X A
  let PW := actualSubsetSourcePair X W A
  let Q := Rel X A
  let QW := PW.chainComplex integerCoefficient.{u}
  let πW := PW.chainComplexπ integerCoefficient.{u}
  let iW := SSet.chainComplexMap PW.hom integerCoefficient.{u}
  let j := subsetChainMap X W
  let l := nestedLeftChainMap X W A
  let i := SSet.chainComplexMap P.hom integerCoefficient.{u}
  let f := actualSubsetPairMap X W A
  let ρ := SSetPair.chainComplexMap f integerCoefficient.{u}
  have hAbs : ((actualChains ↥W).d 2 1).hom cW = (iW.f 1).hom aW := by
    apply (ModuleCat.mono_iff_injective (j.f 1)).mp inferInstance
    have hj := congrArg
      (fun g : (actualChains ↥W).X 2 ⟶ (actualChains X).X 1 => g.hom cW)
      (j.comm 2 1)
    have hs := congrArg
      (fun g : (actualChains ↥(actualIntersectionInU X W A)).X 1 ⟶
          (actualChains X).X 1 => g.hom aW)
      (congrArg (fun g => g.f 1) (absolute_pair_square X W A))
    calc
      (j.f 1).hom (((actualChains ↥W).d 2 1).hom cW) =
          ((actualChains X).d 2 1).hom ((j.f 2).hom cW) := hj.symm
      _ = (i.f 1).hom a := by rw [hcW,ha]
      _ = (i.f 1).hom ((l.f 1).hom aW) := by rw [haW]
      _ = (j.f 1).hom ((iW.f 1).hom aW) := hs.symm
  let qW : QW.X 2 := (πW.f 2).hom cW
  have hqW : (QW.d 2 1).hom qW = 0 := by
    have hn := congrArg
      (fun g : (actualChains ↥W).X 2 ⟶ QW.X 1 => g.hom cW) (πW.comm 2 1)
    have hz := congrArg
      (fun g : (actualChains ↥(actualIntersectionInU X W A)).X 1 ⟶ QW.X 1 => g.hom aW)
      (PW.chainComplex_condition_f integerCoefficient.{u} 1)
    calc
      (QW.d 2 1).hom qW = (πW.f 1).hom (((actualChains ↥W).d 2 1).hom cW) := hn
      _ = 0 := by rw [hAbs]; exact hz
  have hnext : (ComplexShape.down ℕ).next 2 = 1 :=
    (ComplexShape.down ℕ).next_eq' (by decide)
  let rW : QW.cycles 2 := QW.cyclesMk qW 1 hnext hqW
  have hrW : (QW.iCycles 2).hom rW = qW :=
    QW.i_cyclesMk qW 1 hnext hqW
  have hProjection : (ρ.f 2).hom qW = (Q.iCycles 2).hom r := by
    have hn := congrArg
      (fun g : actualChains ↥W ⟶ Q => (g.f 2).hom cW)
      (projection_naturality f).symm
    calc
      (ρ.f 2).hom qW =
          (((P.chainComplexπ integerCoefficient.{u}).f 2).hom ((j.f 2).hom cW)) := hn
      _ = (Q.iCycles 2).hom r := by rw [hcW]; exact hc
  have hCycle : (HomologicalComplex.cyclesMap ρ 2).hom rW = r := by
    apply (ModuleCat.mono_iff_injective (Q.iCycles 2)).mp inferInstance
    have hn := congrArg
      (fun g : QW.cycles 2 ⟶ Q.X 2 => g.hom rW)
      (HomologicalComplex.cyclesMap_i ρ 2)
    calc
      (Q.iCycles 2).hom ((HomologicalComplex.cyclesMap ρ 2).hom rW) =
          (ρ.f 2).hom ((QW.iCycles 2).hom rW) := hn
      _ = (Q.iCycles 2).hom r := by rw [hrW]; exact hProjection
  refine ⟨(QW.homologyπ 2).hom rW, ?_⟩
  have hn := congrArg
    (fun g : QW.cycles 2 ⟶ Q.homology 2 => g.hom rW)
    (HomologicalComplex.homologyπ_naturality ρ 2)
  change (HomologicalComplex.homologyMap ρ 2).hom ((QW.homologyπ 2).hom rW) = _
  calc
    (HomologicalComplex.homologyMap ρ 2).hom ((QW.homologyπ 2).hom rW) =
        (Q.homologyπ 2).hom ((HomologicalComplex.cyclesMap ρ 2).hom rW) := hn
    _ = (Q.homologyπ 2).hom r := by rw [hCycle]

/-- Every original relative H2 class localizes to the union of a finite
nonempty list of members of any nonempty actual open family covering X. -/
theorem actual_relative_h2_finite_open_union_localization :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (F : Set (Set X)) (hF : F.Nonempty)
      (hopen : ∀ U ∈ F, IsOpen U) (hcover : ⋃₀ F = Set.univ)
      (z : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ L : List (Set X), L ≠ [] ∧ (∀ U ∈ L, U ∈ F) ∧
        ∃ w : ((actualSubsetSourcePair X (⋃₀ (fun U : Set X => U ∈ L)) A).homology
            integerCoefficient.{u} 2 : ModuleCat.{u} ℤ),
          (SSetPair.homologyMap
            (actualSubsetPairMap X (⋃₀ (fun U : Set X => U ∈ L)) A)
            integerCoefficient.{u} 2).hom w = z := by
  intro X _ A F hF hopen hcover z
  classical
  obtain ⟨r,c,a,hr,hc,ha⟩ := relative_representative X A z
  obtain ⟨L,hL,hLF,cW,aW,hcW,haW⟩ := two_chains_localize X A F hF hopen hcover c a
  obtain ⟨w,hw⟩ := class_from_local_chains X (coverUnion X L) A r c a hc ha cW aW hcW haW
  exact ⟨L,hL,hLF,w,hw.trans hr⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionLocalization
