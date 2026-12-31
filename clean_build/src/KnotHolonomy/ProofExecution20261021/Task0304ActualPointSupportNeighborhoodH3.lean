import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Compactness.Compact
import Batteries.Tactic.OpenPrivate

/-! M697 source-only draft. Actual point-support H3 vanishing spreads to an
open support neighborhood and a smaller closed physical ball. No global
compact-support detection or H4 compact-support vanishing is asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open scoped Simplicial BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open private M566SmallChainIntersection.degreeCoordinates
  M566SmallChainIntersection.actualChainInclusion
  M566SmallChainIntersection.actualSimplexSubsetMap
  M566SmallChainIntersection.actualSimplexSubsetMap_injective
  M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
  M566SmallChainIntersection.mem_actualChain_range_iff_coordinates
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
open private M669H3Internal.m669_homologyPi_eq_zero_iff_boundary3
  from KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision

namespace M697LocalSupportContinuity

private abbrev coefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj coefficient.{u}
private abbrev supportComplex (X : Type u) [TopologicalSpace X] (K : Set X) :=
  (actualSingularPair X Kᶜ).chainComplex (C := ModuleCat.{u} ℚ) coefficient.{u}

/-- The image of a genuine punctured-space chain can be represented in the
complement of an open neighborhood. The finite carrier is constructed from the
actual M566SmallChainIntersection.degreeCoordinates equivalence, not supplied as an extra input. -/
private theorem punctured_chain_avoids_open_neighborhood
    (X : Type u) [TopologicalSpace X] [T2Space X] (x : X)
    (a : (actualChains X).X 3)
    (ha : a ∈ LinearMap.range
      ((M566SmallChainIntersection.actualChainInclusion X (Set.ofPred (fun p : X => p ≠ x))).f 3).hom) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      a ∈ LinearMap.range ((M566SmallChainIntersection.actualChainInclusion X Uᶜ).f 3).hom := by
  classical
  let d := M566SmallChainIntersection.degreeCoordinates X 3 a
  let e (σ : (actualSingularSet X).obj (Opposite.op ⦋3⦌)) :
      C(StdSimplex ℝ (Fin 4), X) :=
    TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋3⦌) σ
  let T : Set X := ⋃ σ ∈ d.support, Set.range (e σ)
  have hT : IsCompact T :=
    d.support.isCompact_biUnion (fun σ _ => isCompact_range (e σ).continuous)
  have hd : d ∈ Set.range
      (Finsupp.mapDomain
        (M566SmallChainIntersection.actualSimplexSubsetMap X (Set.ofPred (fun p : X => p ≠ x)) (Opposite.op ⦋3⦌))) :=
    (M566SmallChainIntersection.mem_actualChain_range_iff_coordinates X (Set.ofPred (fun p : X => p ≠ x)) 3 a).mp ha
  have hσrange : ∀ σ ∈ d.support,
      σ ∈ Set.range (M566SmallChainIntersection.actualSimplexSubsetMap X (Set.ofPred (fun p : X => p ≠ x)) (Opposite.op ⦋3⦌)) := by
    intro σ hσ
    by_contra hnot
    have hz := (Finsupp.mem_range_mapDomain_iff
      (M566SmallChainIntersection.actualSimplexSubsetMap X (Set.ofPred (fun p : X => p ≠ x)) (Opposite.op ⦋3⦌))
      (M566SmallChainIntersection.actualSimplexSubsetMap_injective X (Set.ofPred (fun p : X => p ≠ x)) (Opposite.op ⦋3⦌)) d).mp
      hd σ hnot
    exact (Finsupp.mem_support_iff.mp hσ) hz
  have hxT : x ∉ T := by
    intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨σ, hσ, t, ht⟩
    have havoid :=
      (M566SmallChainIntersection.actualSimplexSubsetMap_range_iff X (Set.ofPred (fun p : X => p ≠ x))
        (Opposite.op ⦋3⦌) σ).mp (hσrange σ hσ) t
    exact havoid ht
  refine ⟨Tᶜ, hT.isClosed.isOpen_compl, hxT, ?_⟩
  apply (M566SmallChainIntersection.mem_actualChain_range_iff_coordinates X (Tᶜ)ᶜ 3 a).mpr
  change d ∈ Set.range
    (Finsupp.mapDomain (M566SmallChainIntersection.actualSimplexSubsetMap X (Tᶜ)ᶜ (Opposite.op ⦋3⦌)))
  apply (Finsupp.mem_range_mapDomain_iff
    (M566SmallChainIntersection.actualSimplexSubsetMap X (Tᶜ)ᶜ (Opposite.op ⦋3⦌))
    (M566SmallChainIntersection.actualSimplexSubsetMap_injective X (Tᶜ)ᶜ (Opposite.op ⦋3⦌)) d).mpr
  intro σ hnot
  by_contra hnz
  apply hnot
  apply (M566SmallChainIntersection.actualSimplexSubsetMap_range_iff X (Tᶜ)ᶜ (Opposite.op ⦋3⦌) σ).mpr
  intro t
  have ht : e σ t ∈ T :=
    Set.mem_iUnion₂.mpr ⟨σ, Finsupp.mem_support_iff.mpr hnz, t, rfl⟩
  exact fun hnotT => hnotT ht

private def subsetMap (X : Type u) [TopologicalSpace X]
    (A B : Set X) (hAB : A ⊆ B) : TopCat.of ↥A ⟶ TopCat.of ↥B :=
  TopCat.ofHom
    ⟨fun p => ⟨p.val, hAB p.property⟩,
      continuous_subtype_val.subtype_mk (fun p => hAB p.property)⟩

/-- Every actual chain carried by a subspace B is killed by the relative
quotient for B; the inclusion A -> B is constructed literally. -/
private theorem inclusion_quotient_zero
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    M566SmallChainIntersection.actualChainInclusion X A ≫
      (actualSingularPair X B).chainComplexπ (C := ModuleCat.{u} ℚ) coefficient = 0 := by
  have hi : subsetMap X A B hAB ≫ actualSubsetInclusion X B =
      actualSubsetInclusion X A := by
    ext p
    rfl
  have hfac : M566SmallChainIntersection.actualChainInclusion X A =
      chainFunctor.map (subsetMap X A B hAB) ≫ M566SmallChainIntersection.actualChainInclusion X B := by
    change chainFunctor.map (actualSubsetInclusion X A) =
      chainFunctor.map (subsetMap X A B hAB) ≫
        chainFunctor.map (actualSubsetInclusion X B)
    rw [← Functor.map_comp, hi]
  rw [hfac, Category.assoc]
  have hzero : M566SmallChainIntersection.actualChainInclusion X B ≫
      (actualSingularPair X B).chainComplexπ coefficient = 0 :=
    (actualSingularPair X B).chainComplex_condition coefficient
  rw [hzero, comp_zero]

/-- The quotient map for an actual inclusion A ⊆ B in the denominator. -/
private theorem actual_relative_restriction
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    ∃ r : (actualSingularPair X A).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
        (actualSingularPair X B).chainComplex (C := ModuleCat.{u} ℚ) coefficient,
      (actualSingularPair X A).chainComplexπ coefficient ≫ r =
        (actualSingularPair X B).chainComplexπ coefficient := by
  have hzero : SSet.chainComplexMap (actualSingularPair X A).hom coefficient ≫
      (actualSingularPair X B).chainComplexπ coefficient = 0 :=
    inclusion_quotient_zero X A B hAB
  let f := CokernelCofork.IsColimit.desc'
    ((actualSingularPair X A).isColimitCokernelCoforkChainComplex coefficient)
    ((actualSingularPair X B).chainComplexπ coefficient) hzero
  exact ⟨f.val, f.property⟩

/-- Canonical support restriction, with its literal quotient equation. -/
private theorem actual_support_restriction
    (X : Type u) [TopologicalSpace X] (K L : Set X) (hLK : L ⊆ K) :
    ∃ r : supportComplex X K ⟶ supportComplex X L,
      (actualSingularPair X Kᶜ).chainComplexπ coefficient ≫ r =
        (actualSingularPair X Lᶜ).chainComplexπ coefficient := by
  exact actual_relative_restriction X Kᶜ Lᶜ (by
    intro p hp hpL
    exact hp (hLK hpL))

private theorem homology_map_cycle
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L) (ζ : K.cycles 3) :
    HomologicalComplex.homologyMap f 3 (K.homologyπ 3 ζ) =
      L.homologyπ 3 (HomologicalComplex.cyclesMap f 3 ζ) := by
  change ((K.homologyπ 3 ≫ HomologicalComplex.homologyMap f 3) ζ) =
    ((HomologicalComplex.cyclesMap f 3 ≫ L.homologyπ 3) ζ)
  rw [HomologicalComplex.homologyπ_naturality]

private theorem cycle_map_underlying
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L) (ζ : K.cycles 3) :
    L.iCycles 3 (HomologicalComplex.cyclesMap f 3 ζ) = f.f 3 (K.iCycles 3 ζ) := by
  change ((HomologicalComplex.cyclesMap f 3 ≫ L.iCycles 3) ζ) =
    ((K.iCycles 3 ≫ f.f 3) ζ)
  rw [HomologicalComplex.cyclesMap_i]

/-- The local chain argument works for any Hausdorff X. No compactness,
local contractibility, local H4 vanishing, or all-higher vanishing is used. -/
private theorem point_zero_shrinks_generic
    (X : Type u) [TopologicalSpace X] [T2Space X] (K : Set X) (x : X) (hx : x ∈ K) :
    ∃ rPoint : supportComplex X K ⟶
        (actualSingularPair X (Set.ofPred (fun p : X => p ≠ x))).chainComplex coefficient,
      (actualSingularPair X Kᶜ).chainComplexπ coefficient ≫ rPoint =
        (actualSingularPair X (Set.ofPred (fun p : X => p ≠ x))).chainComplexπ coefficient ∧
      ∀ z : (supportComplex X K).homology (C := ModuleCat.{u} ℚ) 3,
        (HomologicalComplex.homologyMap rPoint 3).hom z = 0 →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          ∃ rU : supportComplex X K ⟶ supportComplex X (K ∩ U),
            (actualSingularPair X Kᶜ).chainComplexπ coefficient ≫ rU =
              (actualSingularPair X (K ∩ U)ᶜ).chainComplexπ coefficient ∧
            (HomologicalComplex.homologyMap rU 3).hom z = 0 := by
  classical
  let PK := actualSingularPair X Kᶜ
  let Px := actualSingularPair X (Set.ofPred (fun p : X => p ≠ x))
  let QK := PK.chainComplex (C := ModuleCat.{u} ℚ) coefficient
  let Qx := Px.chainComplex (C := ModuleCat.{u} ℚ) coefficient
  let πK : actualChains X ⟶ QK := PK.chainComplexπ (C := ModuleCat.{u} ℚ) coefficient
  let πx : actualChains X ⟶ Qx := Px.chainComplexπ (C := ModuleCat.{u} ℚ) coefficient
  obtain ⟨rPoint, hrPoint⟩ := actual_relative_restriction X Kᶜ
    (Set.ofPred (fun p : X => p ≠ x)) (by
      intro p hp hpx
      exact hp (hpx ▸ hx))
  refine ⟨rPoint, hrPoint, ?_⟩
  intro z hz
  obtain ⟨ζ, hζ⟩ :=
    (ModuleCat.epi_iff_surjective (QK.homologyπ 3)).mp inferInstance z
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective (πK.f 3)).mp inferInstance (QK.iCycles 3 ζ)
  let ζx : Qx.cycles 3 := HomologicalComplex.cyclesMap rPoint 3 ζ
  have hζx : Qx.homologyπ 3 ζx = 0 := by
    rw [← homology_map_cycle rPoint ζ, hζ]
    exact hz
  obtain ⟨β, hβ⟩ := (M669H3Internal.m669_homologyPi_eq_zero_iff_boundary3 Qx ζx).mp hζx
  obtain ⟨b, hb⟩ :=
    (ModuleCat.epi_iff_surjective (πx.f 4)).mp inferInstance β
  have hpc : (πx.f 3).hom c = Qx.iCycles 3 ζx := by
    calc
      _ = (rPoint.f 3).hom ((πK.f 3).hom c) :=
        (congrArg (fun f : actualChains X ⟶ Qx => (f.f 3).hom c) hrPoint).symm
      _ = (rPoint.f 3).hom (QK.iCycles 3 ζ) := by rw [hc]
      _ = Qx.iCycles 3 ζx := (cycle_map_underlying rPoint ζ).symm
  have hcommx : (πx.f 3).hom ((actualChains X).d 4 3 b) =
      Qx.d 4 3 ((πx.f 4).hom b) :=
    congrArg (fun f : (actualChains X).X 4 ⟶ Qx.X 3 => f.hom b) (πx.comm 4 3).symm
  let a := c - (actualChains X).d 4 3 b
  have hazero : (πx.f 3).hom a = 0 := by
    dsimp only [a]
    rw [map_sub, hpc, hcommx, hb, ← hβ, sub_self]
  let S : ShortComplex (ModuleCat.{u} ℚ) :=
    ShortComplex.mk ((SSet.chainComplexMap Px.hom coefficient).f 3) (πx.f 3)
      (Px.chainComplex_condition_f coefficient 3)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (Px.isColimitCokernelCoforkChainComplexX coefficient 3)
  obtain ⟨aPoint, haPoint⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS a hazero
  have haRange : a ∈ LinearMap.range
      ((M566SmallChainIntersection.actualChainInclusion X (Set.ofPred (fun p : X => p ≠ x))).f 3).hom := ⟨aPoint, haPoint⟩
  obtain ⟨U, hU, hxU, aU, haU⟩ :=
    punctured_chain_avoids_open_neighborhood X x a haRange
  obtain ⟨rU, hrU⟩ := actual_support_restriction X K (K ∩ U) Set.inter_subset_left
  let PU := actualSingularPair X (K ∩ U)ᶜ
  let QU := PU.chainComplex (C := ModuleCat.{u} ℚ) coefficient
  let πU : actualChains X ⟶ QU := PU.chainComplexπ (C := ModuleCat.{u} ℚ) coefficient
  have hkill : M566SmallChainIntersection.actualChainInclusion X Uᶜ ≫ πU = 0 :=
    inclusion_quotient_zero X Uᶜ (K ∩ U)ᶜ (by intro p hp h; exact hp h.2)
  have haUzero : (πU.f 3).hom a = 0 := by
    rw [← haU]
    exact congrArg
      (fun f : actualChains ↥Uᶜ ⟶ QU => (f.f 3).hom aU) hkill
  have hcommU : (πU.f 3).hom ((actualChains X).d 4 3 b) =
      QU.d 4 3 ((πU.f 4).hom b) :=
    congrArg (fun f : (actualChains X).X 4 ⟶ QU.X 3 => f.hom b) (πU.comm 4 3).symm
  have hcU : (πU.f 3).hom c = QU.d 4 3 ((πU.f 4).hom b) := by
    have hsub : (πU.f 3).hom c - (πU.f 3).hom ((actualChains X).d 4 3 b) = 0 := by
      simpa only [a, map_sub] using haUzero
    exact (sub_eq_zero.mp hsub).trans hcommU
  let ζU := HomologicalComplex.cyclesMap rU 3 ζ
  have hiU : QU.iCycles 3 ζU = (πU.f 3).hom c := by
    calc
      _ = (rU.f 3).hom (QK.iCycles 3 ζ) := cycle_map_underlying rU ζ
      _ = (rU.f 3).hom ((πK.f 3).hom c) := by rw [hc]
      _ = (πU.f 3).hom c :=
        congrArg (fun f : actualChains X ⟶ QU => (f.f 3).hom c) hrU
  have hzU : QU.homologyπ 3 ζU = 0 :=
    (M669H3Internal.m669_homologyPi_eq_zero_iff_boundary3 QU ζU).mpr
      ⟨(πU.f 4).hom b, hiU.trans hcU⟩
  refine ⟨U, hU, hxU, rU, hrU, ?_⟩
  rw [← hζ, homology_map_cycle rU ζ]
  exact hzU

end M697LocalSupportContinuity

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3
open M697LocalSupportContinuity

/-- The SAME point restriction and SAME class have both an open-support zero
neighborhood and a smaller closed physical-ball support zero neighborhood. -/
theorem actual_point_support_neighborhood_h3 :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
∀ (K : Set X) (x : X), x ∈ K →
  let PK :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X Kᶜ
  let Px :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X (Set.ofPred (fun p : X => p ≠ x))
  ∃ rPoint : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
      Px.chainComplex (C := ModuleCat.{u} ℚ) R,
    PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rPoint =
      Px.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    ∀ z : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3,
      (HomologicalComplex.homologyMap rPoint 3).hom z = 0 →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        let PU :=
          KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
            X (K ∩ U)ᶜ
        ∃ rU : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            PU.chainComplex (C := ModuleCat.{u} ℚ) R,
          PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rU =
            PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          (HomologicalComplex.homologyMap rU 3).hom z = 0 ∧
          ∃ ε : ℝ, 0 < ε ∧
            let B : Set X := (Set.ofPred (fun p : X => dist p.down x.down ≤ ε))
            IsClosed B ∧ B ⊆ U ∧
            let PB :=
              KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
                X (K ∩ B)ᶜ
            ∃ rB : PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
                PB.chainComplex (C := ModuleCat.{u} ℚ) R,
              PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rB =
                PB.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
              (HomologicalComplex.homologyMap rB 3).hom z = 0
 := by
  dsimp only
  intro K x hx
  obtain ⟨rPoint, hrPoint, hlocal⟩ :=
    point_zero_shrinks_generic (ULift.{u} (EuclideanSpace ℝ (Fin 3))) K x hx
  refine ⟨rPoint, hrPoint, ?_⟩
  intro z hz
  obtain ⟨U, hU, hxU, rU, hrU, hzU⟩ := hlocal z hz
  let Udown : Set (EuclideanSpace ℝ (Fin 3)) := ULift.up ⁻¹' U
  have hUdown : IsOpen Udown := hU.preimage continuous_uliftUp
  have hxdown : x.down ∈ Udown := hxU
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUdown x.down hxdown
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    exact half_pos hδ
  let B : Set (ULift.{u} (EuclideanSpace ℝ (Fin 3))) :=
    (Set.ofPred (fun p => dist p.down x.down ≤ ε))
  have hB : IsClosed B :=
    isClosed_le (continuous_uliftDown.dist continuous_const) continuous_const
  have hBU : B ⊆ U := by
    intro p hp
    apply hδU
    change dist p.down x.down < δ
    change dist p.down x.down ≤ ε at hp
    exact lt_of_le_of_lt hp (by dsimp only [ε]; exact half_lt_self hδ)
  obtain ⟨rUB, hrUB⟩ := actual_support_restriction
    (ULift.{u} (EuclideanSpace ℝ (Fin 3))) (K ∩ U) (K ∩ B)
      (by intro p hp; exact ⟨hp.1, hBU hp.2⟩)
  have hπB :
      (actualSingularPair (ULift.{u} (EuclideanSpace ℝ (Fin 3))) Kᶜ).chainComplexπ
          (C := ModuleCat.{u} ℚ) coefficient ≫ (rU ≫ rUB) =
        (actualSingularPair (ULift.{u} (EuclideanSpace ℝ (Fin 3))) (K ∩ B)ᶜ).chainComplexπ
          (C := ModuleCat.{u} ℚ) coefficient := by
    rw [← Category.assoc, hrU, hrUB]
  have hzB : (HomologicalComplex.homologyMap (rU ≫ rUB) 3).hom z = 0 := by
    rw [HomologicalComplex.homologyMap_comp]
    change (HomologicalComplex.homologyMap rUB 3).hom
      ((HomologicalComplex.homologyMap rU 3).hom z) = 0
    rw [hzU, map_zero]
  exact ⟨U, hU, hxU, rU, hrU, hzU, ε, hε, hB, hBU, rU ≫ rUB, hπB, hzB⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3
