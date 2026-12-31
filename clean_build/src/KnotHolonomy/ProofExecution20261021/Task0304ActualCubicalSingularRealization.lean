import KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBoxContraction
import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Batteries.Tactic.OpenPrivate

/-! M729 source-only actual cubical-to-singular realization.
Complete proof bodies are present but have not been elaborated. M727's
actual strict parent and Root registration are prerequisites for native execution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

open private M566SmallChainIntersection.actualSimplexSubsetMap
  M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness

namespace M729EdgeBoundary

private abbrev actualR : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

private noncomputable abbrev actualC :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj actualR

private abbrev ActualSimplex (n : ℕ) :=
  StdSimplex ℝ (Fin (n + 1))

private noncomputable def encode {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(ActualSimplex n, X)) :
    (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ

private noncomputable def unit {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(ActualSimplex n, X)) :
    (actualC.obj (TopCat.of X)).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (R := actualR) (encode σ)).hom (ULift.up (1 : ℚ))

private theorem actual_unit_one_boundary {X : Type u} [TopologicalSpace X]
    (σ : C(ActualSimplex 1, X)) :
    ((actualC.obj (TopCat.of X)).d 1 0).hom (unit σ) =
      unit (ContinuousMap.const (ActualSimplex 0)
        (σ (StdSimplex.single (1 : Fin 2)))) -
      unit (ContinuousMap.const (ActualSimplex 0)
        (σ (StdSimplex.single (0 : Fin 2)))) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have hface0 :
      S.δ (0 : Fin 2) (encode σ) =
        encode (ContinuousMap.const (ActualSimplex 0)
          (σ (StdSimplex.single (1 : Fin 2)))) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋0⦌)).injective
    dsimp only [encode]
    rw [Equiv.apply_symm_apply]
    ext x
    change σ (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) x) =
      σ (StdSimplex.single (1 : Fin 2))
    rw [SimplexCategory.δ_zero_eq_const]
    change σ (StdSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) x) =
      σ (StdSimplex.single (1 : Fin 2))
    rw [StdSimplex.map_const]
  have hface1 :
      S.δ (1 : Fin 2) (encode σ) =
        encode (ContinuousMap.const (ActualSimplex 0)
          (σ (StdSimplex.single (0 : Fin 2)))) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋0⦌)).injective
    dsimp only [encode]
    rw [Equiv.apply_symm_apply]
    ext x
    change σ (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) x) =
      σ (StdSimplex.single (0 : Fin 2))
    rw [SimplexCategory.δ_one_eq_const]
    change σ (StdSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) x) =
      σ (StdSimplex.single (0 : Fin 2))
    rw [StdSimplex.map_const]
  have hboundary :
      S.ιChainComplex (R := actualR) (encode σ) ≫
          (S.chainComplex actualR).d 1 0 =
        S.ιChainComplex (R := actualR)
          (encode (ContinuousMap.const (ActualSimplex 0)
            (σ (StdSimplex.single (1 : Fin 2))))) -
        S.ιChainComplex (R := actualR)
          (encode (ContinuousMap.const (ActualSimplex 0)
            (σ (StdSimplex.single (0 : Fin 2))))) := by
    simpa [Fin.sum_univ_two, hface0, hface1, sub_eq_add_neg] using
      (S.ιChainComplex_d (R := actualR) (encode σ))
  have heval := congrArg
    (fun f : actualR ⟶ (S.chainComplex actualR).X 0 =>
      f.hom (ULift.up (1 : ℚ))) hboundary
  change
    ((S.chainComplex actualR).d 1 0).hom
        ((S.ιChainComplex (R := actualR) (encode σ)).hom (ULift.up (1 : ℚ))) =
      (S.ιChainComplex (R := actualR)
        (encode (ContinuousMap.const (ActualSimplex 0)
          (σ (StdSimplex.single (1 : Fin 2)))))).hom (ULift.up (1 : ℚ)) -
      (S.ιChainComplex (R := actualR)
        (encode (ContinuousMap.const (ActualSimplex 0)
          (σ (StdSimplex.single (0 : Fin 2)))))).hom (ULift.up (1 : ℚ))
  exact heval


end M729EdgeBoundary

namespace M729SubtypeChainRangeFragment



private abbrev actualR : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev actualDelta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev actualSSet (Y : Type u) [TopologicalSpace Y] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of Y)
private abbrev actualC (Y : Type u) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  SSet.chainComplex (actualSSet Y) actualR.{u}

/-- The direct SSet presentation is exactly the actual TopCat singular model. -/
private theorem actualC_eq_topcat_model (Y : Type u) [TopologicalSpace Y] :
    actualC Y = (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj actualR.{u}).obj
      (TopCat.of Y)) := rfl

private def actualUnitS (A : SSet.{u}) (n : ℕ)
    (σ : A.obj (Opposite.op ⦋n⦌)) : (SSet.chainComplex A actualR.{u}).X n :=
  (A.ιChainComplex (R := actualR.{u}) σ).hom (ULift.up (1 : ℚ))

private def actualGen (Y : Type u) [TopologicalSpace Y] (n : ℕ)
    (σ : C(actualDelta n, Y)) : (actualC Y).X n :=
  actualUnitS (actualSSet Y) n
    ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ)

private abbrev actualSubsetInclusion (Y : Type u) [TopologicalSpace Y] (B : Set Y) :
    TopCat.of ↥B ⟶ TopCat.of Y :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion Y B

private abbrev actualSubsetChainMap (Y : Type u) [TopologicalSpace Y] (B : Set Y) :
    actualC ↥B ⟶ actualC Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (actualSubsetInclusion Y B)) actualR.{u}

private theorem actualUnitS_map {A D : SSet.{u}} (g : A ⟶ D) (n : ℕ)
    (σ : A.obj (Opposite.op ⦋n⦌)) :
    ((SSet.chainComplexMap g actualR.{u}).f n).hom (actualUnitS A n σ) =
      actualUnitS D n (g.app (Opposite.op ⦋n⦌) σ) := by
  exact congrArg
    (fun k : actualR.{u} ⟶ (SSet.chainComplex D actualR.{u}).X n =>
      k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f A D g actualR.{u} σ)

/-- Actual coefficient-coproduct generation; no freeness assumption is used. -/
private theorem actualUnitS_span_top (A : SSet.{u}) (n : ℕ) :
    Submodule.span ℚ (Set.range (actualUnitS A n)) = ⊤ := by
  let S : Submodule ℚ ((SSet.chainComplex A actualR.{u}).X n) :=
    Submodule.span ℚ (Set.range (actualUnitS A n))
  let Q : (SSet.chainComplex A actualR.{u}).X n ⟶
      ModuleCat.of ℚ (((SSet.chainComplex A actualR.{u}).X n) ⧸ S) :=
    ModuleCat.ofHom S.mkQ
  have hQ : Q = 0 := by
    apply Sigma.hom_ext (f := fun _ : A.obj (Opposite.op ⦋n⦌) => actualR.{u})
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change S.mkQ ((A.ιChainComplex (R := actualR.{u}) σ).hom r) = 0
    apply (Submodule.Quotient.mk_eq_zero (p := S)).mpr
    have hr : r = r.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ) := by
      apply ULift.ext
      simp
    rw [hr, map_smul]
    exact S.smul_mem r.down (Submodule.subset_span ⟨σ, rfl⟩)
  change S = ⊤
  apply top_unique
  intro z _
  have hz := congrArg
    (fun f : (SSet.chainComplex A actualR.{u}).X n ⟶
      ModuleCat.of ℚ (((SSet.chainComplex A actualR.{u}).X n) ⧸ S) => f.hom z) hQ
  change S.mkQ z = 0 at hz
  exact (Submodule.Quotient.mk_eq_zero (p := S)).mp hz

/-- The same generation theorem for the actual continuous-simplex generators. -/
private theorem actualGen_span_top (Y : Type u) [TopologicalSpace Y] (n : ℕ) :
    Submodule.span ℚ (Set.range (actualGen Y n)) = ⊤ := by
  have hgen : Set.range (actualGen Y n) =
      Set.range (actualUnitS (actualSSet Y) n) := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨(TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ, rfl⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨(TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)) σ, ?_⟩
      simp only [actualGen, Equiv.symm_apply_apply]
  rw [hgen]
  exact actualUnitS_span_top (actualSSet Y) n

/-- Verified M709 sigmaConst route, applied to any actual SSet monomorphism. -/
private theorem actualSSet_degree_mono {A D : SSet.{u}} (g : A ⟶ D) [Mono g]
    (n : ℕ) : Mono ((SSet.chainComplexMap g actualR.{u}).f n) := by
  exact inferInstanceAs
    (Mono ((sigmaConst.obj actualR.{u}).map (g.app (Opposite.op ⦋n⦌))))

private theorem actualSubtype_degree_mono (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) : Mono ((actualSubsetChainMap Y B).f n) := by
  haveI : Mono (actualSubsetInclusion Y B) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  haveI : Mono (TopCat.toSSet.map (actualSubsetInclusion Y B)) := inferInstance
  exact actualSSet_degree_mono (TopCat.toSSet.map (actualSubsetInclusion Y B)) n

private theorem actualSubtype_degree_injective (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) :
    Function.Injective (((actualSubsetChainMap Y B).f n).hom) := by
  exact (ModuleCat.mono_iff_injective _).mp (actualSubtype_degree_mono Y B n)

/-- The actual image of any simplicial-set chain map is generated by its image
simplex indices. This assertion needs no monomorphism hypothesis. -/
private theorem actualUnitS_map_range {A D : SSet.{u}} (g : A ⟶ D) (n : ℕ) :
    LinearMap.range (((SSet.chainComplexMap g actualR.{u}).f n).hom) =
      Submodule.span ℚ (actualUnitS D n '' Set.range (g.app (Opposite.op ⦋n⦌))) := by
  apply le_antisymm
  · apply LinearMap.range_le_iff_comap.mpr
    apply top_unique
    rw [← actualUnitS_span_top A n]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change ((SSet.chainComplexMap g actualR.{u}).f n).hom (actualUnitS A n σ) ∈
      (Submodule.span ℚ
        (actualUnitS D n '' Set.range (g.app (Opposite.op ⦋n⦌))) :
          Submodule ℚ ((SSet.chainComplex D actualR.{u}).X n))
    rw [actualUnitS_map]
    exact Submodule.subset_span
      ⟨g.app (Opposite.op ⦋n⦌) σ, ⟨σ, rfl⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨τ, ⟨σ, rfl⟩, rfl⟩
    exact ⟨actualUnitS A n σ, actualUnitS_map g n σ⟩

/-- The index image condition is exactly containment of the actual continuous
simplex image in B. The reverse direction uses the existing actual subtype
factorization, not an abstract range or lifting provider. -/
private theorem actualSubtype_generator_image (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) :
    actualUnitS (actualSSet Y) n ''
        Set.range ((TopCat.toSSet.map (actualSubsetInclusion Y B)).app (Opposite.op ⦋n⦌)) =
      actualGen Y n '' (Set.ofPred (fun σ : C(actualDelta n, Y) => Set.range σ ⊆ B)) := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    change τ ∈ Set.range
      (M566SmallChainIntersection.actualSimplexSubsetMap Y B (Opposite.op ⦋n⦌)) at hτ
    have hB := (M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
      Y B (Opposite.op ⦋n⦌) τ).mp hτ
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)) τ, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hB t
    · simp only [actualGen, Equiv.symm_apply_apply]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ, ?_, rfl⟩
    change (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ ∈
      Set.range (M566SmallChainIntersection.actualSimplexSubsetMap Y B (Opposite.op ⦋n⦌))
    apply (M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
      Y B (Opposite.op ⦋n⦌) _).mpr
    intro t
    simpa only [Equiv.apply_symm_apply] using hσ (show σ t ∈ Set.range σ from ⟨t, rfl⟩)

/-- Both directions of the actual subtype-chain range equality. -/
private theorem actualSubtype_degree_range (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) :
    LinearMap.range (((actualSubsetChainMap Y B).f n).hom) =
      Submodule.span ℚ (actualGen Y n '' (Set.ofPred (fun σ : C(actualDelta n, Y) => Set.range σ ⊆ B))) := by
  exact (actualUnitS_map_range
    (TopCat.toSSet.map (actualSubsetInclusion Y B)) n).trans
      (congrArg (Submodule.span ℚ) (actualSubtype_generator_image Y B n))

/-- A controlled chain can actually be lifted to the box/subspace chain complex. -/
private theorem actualSubtype_lift_iff (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) (z : (actualC Y).X n) :
    (∃ zB : (actualC ↥B).X n, ((actualSubsetChainMap Y B).f n).hom zB = z) ↔
      z ∈ Submodule.span ℚ
        (actualGen Y n '' (Set.ofPred (fun σ : C(actualDelta n, Y) => Set.range σ ⊆ B))) := by
  change z ∈ LinearMap.range (((actualSubsetChainMap Y B).f n).hom) ↔ _
  rw [actualSubtype_degree_range Y B n]

/-- Every chosen subtype filler pushes into the very same box span. -/
private theorem actualSubtype_push_mem_boxSpan (Y : Type u) [TopologicalSpace Y]
    (B : Set Y) (n : ℕ) (cB : (actualC ↥B).X n) :
    ((actualSubsetChainMap Y B).f n).hom cB ∈ Submodule.span ℚ
      (actualGen Y n '' (Set.ofPred (fun σ : C(actualDelta n, Y) => Set.range σ ⊆ B))) := by
  exact (actualSubtype_lift_iff Y B n _).mp ⟨cB, rfl⟩


end M729SubtypeChainRangeFragment

namespace M729CubicalRealizationInternal

private abbrev L := Fin 3 → ℤ
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev X : Type u := ULift.{u} E
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
private abbrev chains (Y : Type u) [TopologicalSpace Y] :=
  chainFunctor.obj (TopCat.of Y)
private abbrev delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))
private def unit (Y : Type u) [TopologicalSpace Y] (n : ℕ) (σ : C(delta n, Y)) :
    (chains Y).X n :=
  ((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := RQ)
    ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ)).hom
      (ULift.up (1 : ℚ) : ULift.{u} ℚ)

private def physicalPoint (δ : ℝ) (k : L) : E :=
  WithLp.toLp 2 (fun j : Fin 3 => δ * (k j : ℝ))
private def physicalStep (δ : ℝ) (i : Fin 3) : E :=
  WithLp.toLp 2 (fun j : Fin 3 => if j = i then δ else 0)
private def cellBox (δ : ℝ) (k ext : L) : Set X :=
  Set.ofPred (fun x : X => ∀ j : Fin 3,
    δ * (k j : ℝ) ≤ x.down j ∧ x.down j ≤ δ * ((k j + ext j : ℤ) : ℝ))
private def supported (n : ℕ) (K : Set X.{u}) : Submodule ℚ ((chains X.{u}).X n) :=
  Submodule.span ℚ ((unit X n) ''
    Set.ofPred (fun σ : C(delta n, X) => Set.range σ ⊆ K))

private def straightEdge (δ : ℝ) (i : Fin 3) (k : L) : C(delta 1, X.{u}) where
  toFun w := ULift.up (physicalPoint δ k + w.weights (1 : Fin 2) • physicalStep δ i)
  continuous_toFun := continuous_uliftUp.comp
    (continuous_const.add ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).smul continuous_const))

private theorem straightEdge_coordinate (δ : ℝ) (i : Fin 3) (k : L)
    (w : delta 1) (j : Fin 3) :
    (straightEdge.{u} δ i k w).down j = δ * (k j : ℝ) +
      w.weights (1 : Fin 2) * (if j = i then δ else 0) := rfl

private theorem physicalPoint_add_step (δ : ℝ) (i : Fin 3) (k : L) :
    physicalPoint δ (k + Pi.single i 1) = physicalPoint δ k + physicalStep δ i := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [physicalPoint, physicalStep, Int.cast_add, mul_add]
  · simp [physicalPoint, physicalStep, hji, Ne.symm hji]

private theorem point_in_vertex_box (δ : ℝ) (k : L) :
    (ULift.up (physicalPoint δ k) : X.{u}) ∈ cellBox δ k (fun _ => 0) := by
  intro j
  simp [physicalPoint]

private theorem straightEdge_in_box (δ : ℝ) (hδ : 0 < δ) (i : Fin 3) (k : L)
    (w : delta 1) :
    straightEdge.{u} δ i k w ∈ cellBox δ k (fun j => if j = i then 1 else 0) := by
  intro j
  have hw0 : 0 ≤ w.weights (1 : Fin 2) := StdSimplex.weights_nonneg _
  have hw1 : w.weights (1 : Fin 2) ≤ 1 := StdSimplex.weights_apply_le_one w _
  by_cases hji : j = i
  · subst j
    simp only [straightEdge_coordinate, if_pos rfl]
    change δ * (k i : ℝ) ≤ δ * (k i : ℝ) + w.weights (1 : Fin 2) * δ ∧
      δ * (k i : ℝ) + w.weights (1 : Fin 2) * δ ≤ δ * ((k i + 1 : ℤ) : ℝ)
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hw0 hδ.le)
    · calc
        δ * (k i : ℝ) + w.weights (1 : Fin 2) * δ ≤ δ * (k i : ℝ) + 1 * δ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hw1 hδ.le)
        _ = δ * ((k i + 1 : ℤ) : ℝ) := by simp [Int.cast_add, mul_add]
  · simpa [cellBox, straightEdge_coordinate, hji] using
      (show δ * (k j : ℝ) ≤ δ * (k j : ℝ) ∧ δ * (k j : ℝ) ≤ δ * (k j : ℝ) from
        ⟨le_rfl, le_rfl⟩)

private def realization0 (δ : ℝ) : (L →₀ ℚ) →ₗ[ℚ] (chains X.{u}).X 0 :=
  Finsupp.linearCombination ℚ (fun k : L =>
    unit X 0 (ContinuousMap.const (delta 0) (ULift.up (physicalPoint δ k))))
private def realization1 (δ : ℝ) : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (chains X.{u}).X 1 :=
  Finsupp.linearCombination ℚ (fun e : Fin 3 × L => unit X 1 (straightEdge δ e.1 e.2))

private theorem realization0_single (δ : ℝ) (k : L) :
    realization0.{u} δ (Finsupp.single k (1 : ℚ)) =
      unit X 0 (ContinuousMap.const (delta 0) (ULift.up (physicalPoint δ k))) := by
  simp only [realization0, Finsupp.linearCombination_single, one_smul]
private theorem realization1_single (δ : ℝ) (i : Fin 3) (k : L) :
    realization1.{u} δ (Finsupp.single (i, k) (1 : ℚ)) = unit X 1 (straightEdge δ i k) := by
  simp only [realization1, Finsupp.linearCombination_single, one_smul]

private theorem realization0_supported (δ : ℝ) (k : L) :
    realization0.{u} δ (Finsupp.single k (1 : ℚ)) ∈ supported 0 (cellBox δ k (fun _ => 0)) := by
  rw [realization0_single]
  apply Submodule.subset_span
  refine ⟨ContinuousMap.const (delta 0) (ULift.up (physicalPoint δ k)), ?_, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact point_in_vertex_box δ k
private theorem realization1_supported (δ : ℝ) (hδ : 0 < δ) (i : Fin 3) (k : L) :
    realization1.{u} δ (Finsupp.single (i, k) (1 : ℚ)) ∈
      supported 1 (cellBox δ k (fun j => if j = i then 1 else 0)) := by
  rw [realization1_single]
  apply Submodule.subset_span
  refine ⟨straightEdge δ i k, ?_, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact straightEdge_in_box δ hδ i k w

end M729CubicalRealizationInternal

namespace M729CubicalRealizationInternal

private def step (i : Fin 3) : L := Pi.single i 1
private def edgeExtent (i : Fin 3) : L := fun j => if j = i then 1 else 0
private def faceExtent (i : Fin 3) : L := fun j => if j ≠ i then 1 else 0

private theorem supported_mono (n : ℕ) {K T : Set X.{u}} (hKT : K ⊆ T) :
    supported n K ≤ supported n T := by
  apply Submodule.span_mono
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ, fun x hx => hKT (hσ hx), rfl⟩

private theorem cellBox_subset (δ : ℝ) (hδ : 0 < δ) (k ext l eta : L)
    (hlo : ∀ j : Fin 3, l j ≤ k j)
    (hhi : ∀ j : Fin 3, k j + ext j ≤ l j + eta j) :
    cellBox.{u} δ k ext ⊆ cellBox δ l eta := by
  intro x hx j
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hlo j)) hδ.le).trans (hx j).1
  · exact (hx j).2.trans
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hhi j)) hδ.le)

private theorem lower_edge_in_face (δ : ℝ) (hδ : 0 < δ)
    (normal tangent : Fin 3) (hnt : normal ≠ tangent) (k : L) :
    cellBox.{u} δ k (edgeExtent tangent) ⊆ cellBox δ k (faceExtent normal) := by
  apply cellBox_subset δ hδ k (edgeExtent tangent) k (faceExtent normal)
  · intro j
    exact le_rfl
  · intro j
    apply add_le_add le_rfl
    by_cases hjt : j = tangent
    · subst j
      simp [edgeExtent, faceExtent, hnt, Ne.symm hnt]
    · by_cases hjn : j = normal <;> simp [edgeExtent, faceExtent, hjt, hjn, hnt]

private theorem upper_edge_in_face (δ : ℝ) (hδ : 0 < δ)
    (normal tangent other : Fin 3) (hnt : normal ≠ tangent)
    (hno : normal ≠ other) (hto : tangent ≠ other) (k : L) :
    cellBox.{u} δ (k + step other) (edgeExtent tangent) ⊆
      cellBox δ k (faceExtent normal) := by
  apply cellBox_subset δ hδ (k + step other) (edgeExtent tangent) k (faceExtent normal)
  · intro j
    change k j ≤ k j + step other j
    exact le_add_of_nonneg_right (by
      by_cases hjo : j = other <;> simp [step, Pi.single_apply, hjo])
  · intro j
    change (k j + step other j) + edgeExtent tangent j ≤ k j + faceExtent normal j
    rw [add_assoc]
    apply add_le_add le_rfl
    by_cases hjo : j = other
    · subst j
      simp [step, edgeExtent, faceExtent, hno, Ne.symm hno, hto, Ne.symm hto]
    · by_cases hjt : j = tangent
      · subst j
        simp [step, edgeExtent, faceExtent, hnt, Ne.symm hnt, hto, Ne.symm hto]
      · by_cases hjn : j = normal <;>
          simp [step, Pi.single_apply, edgeExtent, faceExtent, hjo, hjt, hjn, hno, hnt]

private theorem lower_face_in_cube (δ : ℝ) (hδ : 0 < δ) (i : Fin 3) (k : L) :
    cellBox.{u} δ k (faceExtent i) ⊆ cellBox δ k (fun _ => 1) := by
  apply cellBox_subset δ hδ k (faceExtent i) k (fun _ => 1)
  · intro j
    exact le_rfl
  · intro j
    apply add_le_add le_rfl
    by_cases hji : j = i <;> simp [faceExtent, hji]

private theorem upper_face_in_cube (δ : ℝ) (hδ : 0 < δ) (i : Fin 3) (k : L) :
    cellBox.{u} δ (k + step i) (faceExtent i) ⊆ cellBox δ k (fun _ => 1) := by
  apply cellBox_subset δ hδ (k + step i) (faceExtent i) k (fun _ => 1)
  · intro j
    change k j ≤ k j + step i j
    exact le_add_of_nonneg_right (by
      by_cases hji : j = i <;> simp [step, Pi.single_apply, hji])
  · intro j
    change k j + step i j + faceExtent i j ≤ k j + 1
    rw [add_assoc]
    apply add_le_add le_rfl
    by_cases hji : j = i
    · subst j
      simp [step, faceExtent]
    · simp [step, Pi.single_apply, faceExtent, hji, Ne.symm hji]

private theorem linear_ext_unit {I M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : (I →₀ ℚ) →ₗ[ℚ] M}
    (h : ∀ i : I, f (Finsupp.single i (1 : ℚ)) = g (Finsupp.single i (1 : ℚ))) : f = g := by
  apply Finsupp.lhom_ext
  intro i q
  have he : Finsupp.single i q = q • Finsupp.single i (1 : ℚ) := by simp
  rw [he, map_smul, map_smul, h i]

end M729CubicalRealizationInternal

namespace M729CubicalRealizationInternal
-- M729 actual box filling: every premise below is actual cycle/support data.
-- The positive-degree filling theorem is obtained internally from M727.
private theorem actual_cell_cycle_filler
    (δ : ℝ) (hδ : 0 < δ) (k ext : L) (hext : ∀ j : Fin 3, 0 ≤ ext j)
    (n : ℕ) (hn : n ≠ 0) (z : (chains X.{u}).X n)
    (hz : ((chains X).d n (n - 1)).hom z = 0)
    (hspan : z ∈ supported n (cellBox δ k ext)) :
    ∃ w : (chains X).X (n + 1),
      ((chains X).d (n + 1) n).hom w = z ∧
      w ∈ supported (n + 1) (cellBox δ k ext) := by
  let a : E := physicalPoint δ k
  let b : E := physicalPoint δ (k + ext)
  have hab : ∀ j : Fin 3, a j ≤ b j := by
    intro j
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact Int.cast_le.mpr (le_add_of_nonneg_right (hext j))
  let B : Set X := cellBox δ k ext
  let jB := M729SubtypeChainRangeFragment.actualSubsetChainMap X B
  have hspan' : z ∈ Submodule.span ℚ
      (M729SubtypeChainRangeFragment.actualGen X n ''
        Set.ofPred (fun σ : C(delta n, X) => Set.range σ ⊆ B)) := hspan
  obtain ⟨zB, hzB⟩ :=
    (M729SubtypeChainRangeFragment.actualSubtype_lift_iff X B n z).mpr hspan'
  have hzBcycle : ((M729SubtypeChainRangeFragment.actualC ↥B).d n (n - 1)).hom zB = 0 := by
    apply M729SubtypeChainRangeFragment.actualSubtype_degree_injective X B (n - 1)
    rw [map_zero]
    have hc := congrArg
      (fun f : (M729SubtypeChainRangeFragment.actualC ↥B).X n ⟶
        (M729SubtypeChainRangeFragment.actualC X).X (n - 1) => f.hom zB)
      (jB.comm n (n - 1))
    change ((chains X).d n (n - 1)).hom ((jB.f n).hom zB) =
      (jB.f (n - 1)).hom
        (((M729SubtypeChainRangeFragment.actualC ↥B).d n (n - 1)).hom zB) at hc
    exact hc.symm.trans (by rw [hzB]; exact hz)
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBoxContraction.actual_singular_box_positive_cycle_filling.{u}
      a b hab
  dsimp only at hPackage
  obtain ⟨H, hH, P, hP⟩ := hPackage
  obtain ⟨hzero, hfill⟩ := hP n hn
  have hfill' : ∀ zB : (M729SubtypeChainRangeFragment.actualC ↥B).X n,
      ((M729SubtypeChainRangeFragment.actualC ↥B).d n (n - 1)).hom zB = 0 →
      ∃ wB : (M729SubtypeChainRangeFragment.actualC ↥B).X (n + 1),
        ((M729SubtypeChainRangeFragment.actualC ↥B).d (n + 1) n).hom wB = zB := hfill
  obtain ⟨wB, hwB⟩ := hfill' zB hzBcycle
  refine ⟨(jB.f (n + 1)).hom wB, ?_, ?_⟩
  · have hc := congrArg
      (fun f : (M729SubtypeChainRangeFragment.actualC ↥B).X (n + 1) ⟶
        (M729SubtypeChainRangeFragment.actualC X).X n => f.hom wB)
      (jB.comm (n + 1) n)
    change ((chains X).d (n + 1) n).hom ((jB.f (n + 1)).hom wB) =
      (jB.f n).hom
        (((M729SubtypeChainRangeFragment.actualC ↥B).d (n + 1) n).hom wB) at hc
    exact hc.trans (by rw [hwB, hzB])
  · exact M729SubtypeChainRangeFragment.actualSubtype_push_mem_boxSpan X B (n + 1) wB

end M729CubicalRealizationInternal

namespace Task0304CubicalCellBoundaryAPIDraft

private abbrev Lattice := Fin 3 → ℤ

private theorem unit_lattice_shift_coeff (k x a : Lattice) :
    (Finsupp.single k (1 : ℚ)) (x - a) =
      (Finsupp.single (k + a) (1 : ℚ)) x := by
  classical
  simp only [Finsupp.single_apply, eq_sub_iff_add_eq]

private theorem unit_pair_shift_coeff (i j : Fin 3) (k x a : Lattice) :
    (Finsupp.single (i, k) (1 : ℚ)) (j, x - a) =
      (Finsupp.single (i, k + a) (1 : ℚ)) (j, x) := by
  classical
  simp only [Finsupp.single_apply, Prod.mk.injEq, eq_sub_iff_add_eq]

private theorem d1_unit_edge_boundary
    (d1 : ((Fin 3 × Lattice) →₀ ℚ) →ₗ[ℚ] (Lattice →₀ ℚ))
    (h1 : ∀ (e : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d1 e x = ∑ i : Fin 3, (e (i, x - Pi.single i 1) - e (i, x)))
    (i : Fin 3) (k : Lattice) :
    d1 (Finsupp.single (i, k) (1 : ℚ)) =
      Finsupp.single (k + Pi.single i 1) (1 : ℚ) - Finsupp.single k (1 : ℚ) := by
  classical
  apply Finsupp.ext
  intro x
  rw [h1]
  fin_cases i <;>
    simp only [Fin.sum_univ_three, unit_pair_shift_coeff] <;>
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
    abel

private theorem d2_unit_face0_boundary
    (d2 : ((Fin 3 × Lattice) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × Lattice) →₀ ℚ))
    (h0 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (0, x) = -(f (1, x - Pi.single (2 : Fin 3) 1) - f (1, x))
        - (f (2, x - Pi.single (1 : Fin 3) 1) - f (2, x)))
    (h1 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (1, x) = -(f (0, x - Pi.single (2 : Fin 3) 1) - f (0, x))
        + (f (2, x - Pi.single (0 : Fin 3) 1) - f (2, x)))
    (h2 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (2, x) = (f (0, x - Pi.single (1 : Fin 3) 1) - f (0, x))
        + (f (1, x - Pi.single (0 : Fin 3) 1) - f (1, x)))
    (k : Lattice) :
    d2 (Finsupp.single (0, k) (1 : ℚ)) =
      Finsupp.single (2, k + Pi.single (1 : Fin 3) 1) (1 : ℚ) -
      Finsupp.single (2, k) (1 : ℚ) -
      Finsupp.single (1, k + Pi.single (2 : Fin 3) 1) (1 : ℚ) +
      Finsupp.single (1, k) (1 : ℚ) := by
  classical
  apply Finsupp.ext
  rintro ⟨j, x⟩
  fin_cases j
  · change d2 (Finsupp.single (0, k) (1 : ℚ)) (0, x) = _
    rw [h0]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (0, k) (1 : ℚ)) (1, x) = _
    rw [h1]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (0, k) (1 : ℚ)) (2, x) = _
    rw [h2]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel

private theorem d2_unit_face1_boundary
    (d2 : ((Fin 3 × Lattice) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × Lattice) →₀ ℚ))
    (h0 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (0, x) = -(f (1, x - Pi.single (2 : Fin 3) 1) - f (1, x))
        - (f (2, x - Pi.single (1 : Fin 3) 1) - f (2, x)))
    (h1 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (1, x) = -(f (0, x - Pi.single (2 : Fin 3) 1) - f (0, x))
        + (f (2, x - Pi.single (0 : Fin 3) 1) - f (2, x)))
    (h2 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (2, x) = (f (0, x - Pi.single (1 : Fin 3) 1) - f (0, x))
        + (f (1, x - Pi.single (0 : Fin 3) 1) - f (1, x)))
    (k : Lattice) :
    d2 (Finsupp.single (1, k) (1 : ℚ)) =
      (Finsupp.single (2, k + Pi.single (0 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (2, k) (1 : ℚ)) -
      (Finsupp.single (0, k + Pi.single (2 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (0, k) (1 : ℚ)) := by
  classical
  apply Finsupp.ext
  rintro ⟨j, x⟩
  fin_cases j
  · change d2 (Finsupp.single (1, k) (1 : ℚ)) (0, x) = _
    rw [h0]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (1, k) (1 : ℚ)) (1, x) = _
    rw [h1]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (1, k) (1 : ℚ)) (2, x) = _
    rw [h2]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel

private theorem d2_unit_face2_boundary
    (d2 : ((Fin 3 × Lattice) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × Lattice) →₀ ℚ))
    (h0 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (0, x) = -(f (1, x - Pi.single (2 : Fin 3) 1) - f (1, x))
        - (f (2, x - Pi.single (1 : Fin 3) 1) - f (2, x)))
    (h1 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (1, x) = -(f (0, x - Pi.single (2 : Fin 3) 1) - f (0, x))
        + (f (2, x - Pi.single (0 : Fin 3) 1) - f (2, x)))
    (h2 : ∀ (f : (Fin 3 × Lattice) →₀ ℚ) (x : Lattice),
      d2 f (2, x) = (f (0, x - Pi.single (1 : Fin 3) 1) - f (0, x))
        + (f (1, x - Pi.single (0 : Fin 3) 1) - f (1, x)))
    (k : Lattice) :
    d2 (Finsupp.single (2, k) (1 : ℚ)) =
      (Finsupp.single (1, k + Pi.single (0 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (1, k) (1 : ℚ)) -
      (Finsupp.single (0, k + Pi.single (1 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (0, k) (1 : ℚ)) := by
  classical
  apply Finsupp.ext
  rintro ⟨j, x⟩
  fin_cases j
  · change d2 (Finsupp.single (2, k) (1 : ℚ)) (0, x) = _
    rw [h0]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (2, k) (1 : ℚ)) (1, x) = _
    rw [h1]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel
  · change d2 (Finsupp.single (2, k) (1 : ℚ)) (2, x) = _
    rw [h2]
    simp only [unit_pair_shift_coeff]
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
      abel

private theorem d3_unit_cube_boundary
    (d3 : (Lattice →₀ ℚ) →ₗ[ℚ] ((Fin 3 × Lattice) →₀ ℚ))
    (h3 : ∀ (c : Lattice →₀ ℚ) (i : Fin 3) (x : Lattice),
      d3 c (i, x) = (-1 : ℚ) ^ i.val * (c (x - Pi.single i 1) - c x))
    (k : Lattice) :
    d3 (Finsupp.single k (1 : ℚ)) =
      (Finsupp.single (0, k + Pi.single (0 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (0, k) (1 : ℚ)) -
      (Finsupp.single (1, k + Pi.single (1 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (1, k) (1 : ℚ)) +
      (Finsupp.single (2, k + Pi.single (2 : Fin 3) 1) (1 : ℚ) -
       Finsupp.single (2, k) (1 : ℚ)) := by
  classical
  apply Finsupp.ext
  rintro ⟨i, x⟩
  rw [h3]
  fin_cases i <;>
    simp only [unit_lattice_shift_coeff] <;>
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Prod.mk.injEq] <;>
    abel


end Task0304CubicalCellBoundaryAPIDraft

namespace M729CubicalRealizationInternal
private abbrev V0 := L →₀ ℚ
private abbrev F1 := (Fin 3 × L) →₀ ℚ

/-- A literal record of the ONE given M720 maps and their actual output laws.
The public caller constructs this record from its one retained packet. -/
private structure CubicalData where
  d3 : V0 →ₗ[ℚ] F1
  d2 : F1 →ₗ[ℚ] F1
  d1 : F1 →ₗ[ℚ] V0
  h3 : ∀ (c : V0) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k)
  h20 : ∀ (f : F1) (k : L), d2 f (0, k) =
    -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k)) -
      (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))
  h21 : ∀ (f : F1) (k : L), d2 f (1, k) =
    -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k)) +
      (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))
  h22 : ∀ (f : F1) (k : L), d2 f (2, k) =
    (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k)) +
      (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))
  h1 : ∀ (e : F1) (k : L), d1 e k = ∑ i : Fin 3,
    (e (i, k - Pi.single i 1) - e (i, k))
  boundary23 : d2.comp d3 = 0
  boundary12 : d1.comp d2 = 0

/-- Literal coefficients identify independently selected M720 differential
families. Calling the same existential producer alone is not an equality. -/
private theorem cubical_boundary_unique (D E : CubicalData) :
    D.d3 = E.d3 ∧ D.d2 = E.d2 ∧ D.d1 = E.d1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro c
    ext ik
    rcases ik with ⟨i, k⟩
    rw [D.h3, E.h3]
  · apply LinearMap.ext
    intro f
    ext ik
    rcases ik with ⟨i, k⟩
    fin_cases i
    · change D.d2 f (0, k) = E.d2 f (0, k)
      rw [D.h20, E.h20]
    · change D.d2 f (1, k) = E.d2 f (1, k)
      rw [D.h21, E.h21]
    · change D.d2 f (2, k) = E.d2 f (2, k)
      rw [D.h22, E.h22]
  · apply LinearMap.ext
    intro e
    ext k
    rw [D.h1, E.h1]

private theorem straightEdge_zero (δ : ℝ) (i : Fin 3) (k : L) :
    straightEdge.{u} δ i k (StdSimplex.single (0 : Fin 2)) =
      ULift.up (physicalPoint δ k) := by
  apply ULift.ext
  change physicalPoint δ k +
    (StdSimplex.single (0 : Fin 2)).weights (1 : Fin 2) • physicalStep δ i = _
  simp [StdSimplex.weights_single, Finsupp.single_apply]

private theorem straightEdge_one (δ : ℝ) (i : Fin 3) (k : L) :
    straightEdge.{u} δ i k (StdSimplex.single (1 : Fin 2)) =
      ULift.up (physicalPoint δ (k + step i)) := by
  apply ULift.ext
  simpa [straightEdge, StdSimplex.weights_single, Finsupp.single_apply, step] using
    (physicalPoint_add_step δ i k).symm

private theorem straightEdge_unit_boundary (δ : ℝ) (i : Fin 3) (k : L) :
    ((chains X.{u}).d 1 0).hom (unit X 1 (straightEdge δ i k)) =
      unit X 0 (ContinuousMap.const (delta 0) (ULift.up (physicalPoint δ (k + step i)))) -
      unit X 0 (ContinuousMap.const (delta 0) (ULift.up (physicalPoint δ k))) := by
  have h := M729EdgeBoundary.actual_unit_one_boundary (straightEdge.{u} δ i k)
  rw [straightEdge_one, straightEdge_zero] at h
  exact h

private theorem realization1_chain (D : CubicalData) (δ : ℝ) :
    (((chains X.{u}).d 1 0).hom).comp (realization1 δ) =
      (realization0 δ).comp D.d1 := by
  apply linear_ext_unit
  rintro ⟨i, k⟩
  simp only [LinearMap.comp_apply, realization1_single]
  rw [Task0304CubicalCellBoundaryAPIDraft.d1_unit_edge_boundary D.d1 D.h1 i k,
    map_sub, realization0_single, realization0_single]
  exact straightEdge_unit_boundary δ i k

private theorem face_boundary_supported (D : CubicalData) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin 3) (k : L) :
    realization1.{u} δ (D.d2 (Finsupp.single (i, k) (1 : ℚ))) ∈
      supported 1 (cellBox δ k (faceExtent i)) := by
  have hl (j : Fin 3) (hij : i ≠ j) :
      realization1 δ (Finsupp.single (j, k) (1 : ℚ)) ∈
        supported 1 (cellBox δ k (faceExtent i)) :=
    supported_mono 1 (lower_edge_in_face δ hδ i j hij k)
      (realization1_supported δ hδ j k)
  have hu (j other : Fin 3) (hij : i ≠ j) (hio : i ≠ other) (hjo : j ≠ other) :
      realization1 δ (Finsupp.single (j, k + step other) (1 : ℚ)) ∈
        supported 1 (cellBox δ k (faceExtent i)) :=
    supported_mono 1 (upper_edge_in_face δ hδ i j other hij hio hjo k)
      (realization1_supported δ hδ j (k + step other))
  fin_cases i
  · change realization1 δ (D.d2 (Finsupp.single (0, k) (1 : ℚ))) ∈
      supported 1 (cellBox δ k (faceExtent 0))
    rw [Task0304CubicalCellBoundaryAPIDraft.d2_unit_face0_boundary D.d2 D.h20 D.h21 D.h22 k]
    simp only [map_add, map_sub]
    exact (supported 1 (cellBox δ k (faceExtent 0))).add_mem
      ((supported 1 (cellBox δ k (faceExtent 0))).sub_mem
        ((supported 1 (cellBox δ k (faceExtent 0))).sub_mem
          (hu 2 1 (by decide) (by decide) (by decide)) (hl 2 (by decide)))
        (hu 1 2 (by decide) (by decide) (by decide))) (hl 1 (by decide))
  · change realization1 δ (D.d2 (Finsupp.single (1, k) (1 : ℚ))) ∈
      supported 1 (cellBox δ k (faceExtent 1))
    rw [Task0304CubicalCellBoundaryAPIDraft.d2_unit_face1_boundary D.d2 D.h20 D.h21 D.h22 k]
    simp only [map_sub]
    exact (supported 1 (cellBox δ k (faceExtent 1))).sub_mem
      ((supported 1 (cellBox δ k (faceExtent 1))).sub_mem
        (hu 2 0 (by decide) (by decide) (by decide)) (hl 2 (by decide)))
      ((supported 1 (cellBox δ k (faceExtent 1))).sub_mem
        (hu 0 2 (by decide) (by decide) (by decide)) (hl 0 (by decide)))
  · change realization1 δ (D.d2 (Finsupp.single (2, k) (1 : ℚ))) ∈
      supported 1 (cellBox δ k (faceExtent 2))
    rw [Task0304CubicalCellBoundaryAPIDraft.d2_unit_face2_boundary D.d2 D.h20 D.h21 D.h22 k]
    simp only [map_sub]
    exact (supported 1 (cellBox δ k (faceExtent 2))).sub_mem
      ((supported 1 (cellBox δ k (faceExtent 2))).sub_mem
        (hu 1 0 (by decide) (by decide) (by decide)) (hl 1 (by decide)))
      ((supported 1 (cellBox δ k (faceExtent 2))).sub_mem
        (hu 0 1 (by decide) (by decide) (by decide)) (hl 0 (by decide)))

private theorem cube_boundary_supported (D : CubicalData) (δ : ℝ) (hδ : 0 < δ)
    (r2 : F1 →ₗ[ℚ] (chains X.{u}).X 2)
    (hr2 : ∀ (i : Fin 3) (k : L), r2 (Finsupp.single (i, k) (1 : ℚ)) ∈
      supported 2 (cellBox δ k (faceExtent i))) (k : L) :
    r2 (D.d3 (Finsupp.single k (1 : ℚ))) ∈ supported 2 (cellBox δ k (fun _ => 1)) := by
  have hl (i : Fin 3) : r2 (Finsupp.single (i, k) (1 : ℚ)) ∈
      supported 2 (cellBox δ k (fun _ => 1)) :=
    supported_mono 2 (lower_face_in_cube δ hδ i k) (hr2 i k)
  have hu (i : Fin 3) : r2 (Finsupp.single (i, k + step i) (1 : ℚ)) ∈
      supported 2 (cellBox δ k (fun _ => 1)) :=
    supported_mono 2 (upper_face_in_cube δ hδ i k) (hr2 i (k + step i))
  rw [Task0304CubicalCellBoundaryAPIDraft.d3_unit_cube_boundary D.d3 D.h3 k]
  simp only [map_add, map_sub]
  exact (supported 2 (cellBox δ k (fun _ => 1))).add_mem
    ((supported 2 (cellBox δ k (fun _ => 1))).sub_mem
      ((supported 2 (cellBox δ k (fun _ => 1))).sub_mem (hu 0) (hl 0))
      ((supported 2 (cellBox δ k (fun _ => 1))).sub_mem (hu 1) (hl 1)))
    ((supported 2 (cellBox δ k (fun _ => 1))).sub_mem (hu 2) (hl 2))

private theorem construct_realization23 (D : CubicalData) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r2 : F1 →ₗ[ℚ] (chains X.{u}).X 2) (r3 : V0 →ₗ[ℚ] (chains X).X 3),
      (((chains X).d 2 1).hom).comp r2 = (realization1 δ).comp D.d2 ∧
      (((chains X).d 3 2).hom).comp r3 = r2.comp D.d3 ∧
      (∀ (i : Fin 3) (k : L), r2 (Finsupp.single (i, k) (1 : ℚ)) ∈
        supported 2 (cellBox δ k (faceExtent i))) ∧
      (∀ k : L, r3 (Finsupp.single k (1 : ℚ)) ∈
        supported 3 (cellBox δ k (fun _ => 1))) := by
  classical
  have hFace : ∀ e : Fin 3 × L, ∃ w : (chains X).X 2,
      ((chains X).d 2 1).hom w = realization1 δ (D.d2 (Finsupp.single e (1 : ℚ))) ∧
      w ∈ supported 2 (cellBox δ e.2 (faceExtent e.1)) := by
    rintro ⟨i, k⟩
    have hcycle : ((chains X).d 1 0).hom
        (realization1 δ (D.d2 (Finsupp.single (i, k) (1 : ℚ)))) = 0 := by
      have hd := LinearMap.congr_fun D.boundary12 (Finsupp.single (i, k) (1 : ℚ))
      have hc := LinearMap.congr_fun (realization1_chain D δ)
        (D.d2 (Finsupp.single (i, k) (1 : ℚ)))
      have hz : D.d1 (D.d2 (Finsupp.single (i, k) (1 : ℚ))) = 0 := hd
      simpa only [LinearMap.comp_apply, hz, map_zero] using hc
    exact actual_cell_cycle_filler δ hδ k (faceExtent i)
      (by intro j; by_cases hji : j = i <;> simp [faceExtent, hji]) 1 (by decide) _ hcycle
      (face_boundary_supported D δ hδ i k)
  let faceImage : Fin 3 × L → (chains X).X 2 := fun e => Classical.choose (hFace e)
  have hFaceBoundary (e : Fin 3 × L) :
      ((chains X).d 2 1).hom (faceImage e) = realization1 δ (D.d2 (Finsupp.single e (1 : ℚ))) :=
    (Classical.choose_spec (hFace e)).1
  have hFaceSupport (e : Fin 3 × L) :
      faceImage e ∈ supported 2 (cellBox δ e.2 (faceExtent e.1)) :=
    (Classical.choose_spec (hFace e)).2
  let r2 : F1 →ₗ[ℚ] (chains X).X 2 := Finsupp.linearCombination ℚ faceImage
  have hr2single (e : Fin 3 × L) : r2 (Finsupp.single e (1 : ℚ)) = faceImage e := by
    simp only [r2, Finsupp.linearCombination_single, one_smul]
  have hr2chain : (((chains X).d 2 1).hom).comp r2 = (realization1 δ).comp D.d2 := by
    apply linear_ext_unit
    intro e
    simpa only [LinearMap.comp_apply, hr2single] using hFaceBoundary e
  have hr2support (i : Fin 3) (k : L) : r2 (Finsupp.single (i, k) (1 : ℚ)) ∈
      supported 2 (cellBox δ k (faceExtent i)) := by
    rw [hr2single]
    exact hFaceSupport (i, k)
  have hCube : ∀ k : L, ∃ w : (chains X).X 3,
      ((chains X).d 3 2).hom w = r2 (D.d3 (Finsupp.single k (1 : ℚ))) ∧
      w ∈ supported 3 (cellBox δ k (fun _ => 1)) := by
    intro k
    have hcycle : ((chains X).d 2 1).hom (r2 (D.d3 (Finsupp.single k (1 : ℚ)))) = 0 := by
      have hd := LinearMap.congr_fun D.boundary23 (Finsupp.single k (1 : ℚ))
      have hc := LinearMap.congr_fun hr2chain (D.d3 (Finsupp.single k (1 : ℚ)))
      have hz : D.d2 (D.d3 (Finsupp.single k (1 : ℚ))) = 0 := hd
      simpa only [LinearMap.comp_apply, hz, map_zero] using hc
    exact actual_cell_cycle_filler δ hδ k (fun _ => 1)
      (by intro j; decide) 2 (by decide) _ hcycle
      (cube_boundary_supported D δ hδ r2 hr2support k)
  let cubeImage : L → (chains X).X 3 := fun k => Classical.choose (hCube k)
  have hCubeBoundary (k : L) : ((chains X).d 3 2).hom (cubeImage k) =
      r2 (D.d3 (Finsupp.single k (1 : ℚ))) := (Classical.choose_spec (hCube k)).1
  have hCubeSupport (k : L) : cubeImage k ∈ supported 3 (cellBox δ k (fun _ => 1)) :=
    (Classical.choose_spec (hCube k)).2
  let r3 : V0 →ₗ[ℚ] (chains X).X 3 := Finsupp.linearCombination ℚ cubeImage
  have hr3single (k : L) : r3 (Finsupp.single k (1 : ℚ)) = cubeImage k := by
    simp only [r3, Finsupp.linearCombination_single, one_smul]
  have hr3chain : (((chains X).d 3 2).hom).comp r3 = r2.comp D.d3 := by
    apply linear_ext_unit
    intro k
    simpa only [LinearMap.comp_apply, hr3single] using hCubeBoundary k
  refine ⟨r2, r3, hr2chain, hr3chain, hr2support, ?_⟩
  intro k
  rw [hr3single]
  exact hCubeSupport k

end M729CubicalRealizationInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization
open M729CubicalRealizationInternal

/-- SAME actual cubical boundaries realized in the literal arbitrary-u
rational singular chain complex, with every unitcell carried in its own
closed physical coordinate box. -/
theorem actual_cubical_singular_realization :
let L := Fin 3 → ℤ
∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
  (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val *
      (c (k - Pi.single i 1) - c k)) ∧
  Function.Injective d3 ∧
  ∃ d2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))) ∧
    ∃ d1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ),
      (∀ (e : (Fin 3 × L) →₀ ℚ) (k : L),
        d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))) ∧
      d2.comp d3 = 0 ∧ d1.comp d2 = 0 ∧
      ∀ (δ : ℝ), 0 < δ →
      let E := EuclideanSpace ℝ (Fin 3)
      let X : Type u := ULift.{u} E
      let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
      let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
        (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
      let Y : TopCat.{u} := TopCat.of X
      let Δ := fun n : ℕ => Convexity.StdSimplex ℝ (Fin (n + 1))
      let gen : (n : ℕ) → C(Δ n, X) → (C.obj Y).X n := fun n σ =>
        ((TopCat.toSSet.obj Y).ιChainComplex (R := R)
          ((TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌)).symm σ)).hom
            (ULift.up (1 : ℚ) : ULift.{u} ℚ)
      let cellBox : L → L → Set X := fun k ext =>
        Set.ofPred (fun x : X => ∀ j : Fin 3,
          δ * (k j : ℝ) ≤ x.down j ∧ x.down j ≤ δ * ((k j + ext j : ℤ) : ℝ))
      let supported : (n : ℕ) → Set X → Submodule ℚ ((C.obj Y).X n) := fun n K =>
        Submodule.span ℚ ((gen n) ''
          Set.ofPred (fun σ : C(Δ n, X) => Set.range σ ⊆ K))
      ∃ (r0 : (L →₀ ℚ) →ₗ[ℚ] (C.obj Y).X 0)
        (r1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (C.obj Y).X 1)
        (r2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (C.obj Y).X 2)
        (r3 : (L →₀ ℚ) →ₗ[ℚ] (C.obj Y).X 3),
        (∀ k : L, r0 (Finsupp.single k (1 : ℚ)) =
          gen 0 (ContinuousMap.const (Δ 0)
            (ULift.up (WithLp.toLp 2 (fun j : Fin 3 => δ * (k j : ℝ))) : X))) ∧
        (∀ (i : Fin 3) (k : L), ∃ σ : C(Δ 1, X),
          (∀ (w : Δ 1) (j : Fin 3),
            (σ w).down j = δ * (k j : ℝ) +
              w.weights (1 : Fin 2) * (if j = i then δ else 0)) ∧
          r1 (Finsupp.single (i, k) (1 : ℚ)) = gen 1 σ) ∧
        (((C.obj Y).d 1 0).hom).comp r1 = r0.comp d1 ∧
        (((C.obj Y).d 2 1).hom).comp r2 = r1.comp d2 ∧
        (((C.obj Y).d 3 2).hom).comp r3 = r2.comp d3 ∧
        (∀ k : L, r0 (Finsupp.single k (1 : ℚ)) ∈
          supported 0 (cellBox k (fun _ => 0))) ∧
        (∀ (i : Fin 3) (k : L), r1 (Finsupp.single (i, k) (1 : ℚ)) ∈
          supported 1 (cellBox k (fun j => if j = i then (1 : ℤ) else 0))) ∧
        (∀ (i : Fin 3) (k : L), r2 (Finsupp.single (i, k) (1 : ℚ)) ∈
          supported 2 (cellBox k (fun j => if j ≠ i then (1 : ℤ) else 0))) ∧
        (∀ k : L, r3 (Finsupp.single k (1 : ℚ)) ∈
          supported 3 (cellBox k (fun _ => 1)))
 := by
  dsimp only
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex.actual_cubical_boundary_complex
  dsimp only at hPackage
  obtain ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23, h12⟩ := hPackage
  refine ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23, h12, ?_⟩
  intro δ hδ
  let D : CubicalData := ⟨d3, d2, d1, h3, h20, h21, h22, h1, h23, h12⟩
  obtain ⟨r2, r3, hr2chain, hr3chain, hr2support, hr3support⟩ :=
    construct_realization23.{u} D δ hδ
  refine ⟨realization0 δ, realization1 δ, r2, r3, ?_, ?_,
    realization1_chain D δ, hr2chain, hr3chain, ?_, realization1_supported δ hδ,
    hr2support, hr3support⟩
  · intro k
    exact realization0_single δ k
  · intro i k
    refine ⟨straightEdge δ i k, ?_, realization1_single δ i k⟩
    intro w j
    exact straightEdge_coordinate.{u} δ i k w j
  · intro k
    exact realization0_supported δ k

end KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization
