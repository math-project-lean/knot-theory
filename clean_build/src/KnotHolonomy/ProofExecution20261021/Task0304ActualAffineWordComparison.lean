import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap
import KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization
import Batteries.Tactic.OpenPrivate

/-! Actual affine lattice-word comparison. Draft-only consumer: the chosen
cubical boundary maps are identified by their complete coefficient formulas.
No open-set restriction, final singular4-filler, or global H3zero is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

/- M742 narrow AUTHOR support.  Complete source candidates only: NOT elaborated.
   This fragment adds no imports.  It requires the actual M740 direct-parent module
   and the primary StdSimplex module-topology APIs listed in API.json.
   The aliases below are the literal actual E3/ULift/RQ/singular-complex models.
   A consumer may inline these helpers into its namespace with identical aliases. -/

noncomputable section

open CategoryTheory AlgebraicTopology Convexity
open scoped BigOperators Simplicial

namespace M742AffineFaces

universe u_m742_affine

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u_m742_affine := ULift.{u_m742_affine} E3
private abbrev L := Fin 3 → ℤ
private abbrev RQ : ModuleCat.{u_m742_affine} ℚ :=
  ModuleCat.of ℚ (ULift.{u_m742_affine} ℚ)
private abbrev Sing := TopCat.toSSet.obj (TopCat.of X3)
private abbrev Cglob : ChainComplex (ModuleCat.{u_m742_affine} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u_m742_affine} ℚ)).obj RQ).obj
    (TopCat.of X3)

-- Reuse the actual parent's theorem rather than copying its proof body.
open private boundary_iota from
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap

private def affineWordPoint (δ : ℝ) (a : L) : E3 :=
  WithLp.toLp 2 (fun j => δ * (a j : ℝ))

private def affineWordRealMap (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) :
    C(StdSimplex ℝ (Fin (n + 1)), E3) := by
  letI : ConvexSpace ℝ E3 := ConvexSpace.ofModule
  exact ⟨StdSimplex.affineMapMk (fun i => affineWordPoint δ (v i)),
    StdSimplex.continuous_of_affineMap _⟩

private def affineWordMap (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) :
    C(StdSimplex ℝ (Fin (n + 1)), X3) :=
  ⟨fun w => ULift.up (affineWordRealMap δ n v w),
    continuous_uliftUp.comp (affineWordRealMap δ n v).continuous⟩

private theorem affineWordMap_apply (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    affineWordMap δ n v w =
      ULift.up (∑ i : Fin (n + 1), w.weights i •
        WithLp.toLp 2 (fun j => δ * (v i j : ℝ))) := by
  apply ULift.ext
  letI : ConvexSpace ℝ E3 := ConvexSpace.ofModule
  change StdSimplex.affineMapMk (fun i => affineWordPoint δ (v i)) w =
    ∑ i : Fin (n + 1), w.weights i • affineWordPoint δ (v i)
  exact StdSimplex.affineMapMk_apply_eq_sum_of_fintype _ _

private theorem affineWordMap_single (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L)
    (i : Fin (n + 1)) :
    affineWordMap δ n v (StdSimplex.single i) = ULift.up (affineWordPoint δ (v i)) := by
  apply ULift.ext
  letI : ConvexSpace ℝ E3 := ConvexSpace.ofModule
  change StdSimplex.affineMapMk (R := ℝ) (fun j => affineWordPoint δ (v j))
    (StdSimplex.single (R := ℝ) i) = affineWordPoint δ (v i)
  exact StdSimplex.affineMapMk_single (R := ℝ) _ _

private theorem affineWordMap_zero (δ : ℝ) (v : Fin 1 → L) :
    affineWordMap δ 0 v =
      ContinuousMap.const (StdSimplex ℝ (Fin 1))
        (ULift.up (WithLp.toLp 2 (fun j => δ * (v 0 j : ℝ)))) := by
  apply ContinuousMap.ext
  intro w
  have hw : w.weights (0 : Fin 1) = (1 : ℝ) := by
    calc
      w.weights (0 : Fin 1) = ∑ i : Fin 1, w.weights i :=
        (Fin.sum_univ_one (fun i : Fin 1 => w.weights i)).symm
      _ = (1 : ℝ) := w.total_of_fintype
  change affineWordMap δ 0 v w =
    ULift.up (WithLp.toLp 2 (fun j => δ * (v 0 j : ℝ)))
  rw [affineWordMap_apply, Fin.sum_univ_one, hw, one_smul]

private def simplexFace (n : ℕ) (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, by fun_prop⟩

private theorem affineWordMap_face (δ : ℝ) (n : ℕ)
    (v : Fin (n + 2) → L) (i : Fin (n + 2)) :
    affineWordMap δ n (fun j => v (i.succAbove j)) =
      (affineWordMap δ (n + 1) v).comp (simplexFace n i) := by
  letI : ConvexSpace ℝ E3 := ConvexSpace.ofModule
  apply ContinuousMap.ext
  intro w
  apply ULift.ext
  change StdSimplex.affineMapMk (fun j => affineWordPoint δ (v (i.succAbove j))) w =
    StdSimplex.affineMapMk (fun j => affineWordPoint δ (v j))
      (StdSimplex.map i.succAbove w)
  simp only [StdSimplex.affineMapMk_apply, Convexity.iConvexComb_map]

private def affineWordSimplex (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) :
    Sing.obj (Opposite.op ⦋n⦌) :=
  (TopCat.toSSetObjEquiv (TopCat.of X3) (Opposite.op ⦋n⦌)).symm
    (affineWordMap δ n v)

private theorem affineWordSimplex_face (δ : ℝ) (n : ℕ)
    (v : Fin (n + 2) → L) (i : Fin (n + 2)) :
    Sing.δ i (affineWordSimplex δ (n + 1) v) =
      affineWordSimplex δ n (fun j => v (i.succAbove j)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X3) (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro w
  have hδ := TopCat.toSSetObjEquiv_δ_apply
    (X := TopCat.of X3) (affineWordSimplex δ (n + 1) v) i w
  simp only [affineWordSimplex, Equiv.apply_symm_apply] at hδ
  have hface := (congrArg
    (fun f : C(StdSimplex ℝ (Fin (n + 1)), X3) => f w)
    (affineWordMap_face δ n v i)).symm
  change affineWordMap δ (n + 1) v (StdSimplex.map i.succAbove w) =
    affineWordMap δ n (fun j => v (i.succAbove j)) w at hface
  simpa only [Sing, affineWordSimplex, Equiv.apply_symm_apply] using hδ.trans hface

private def affineWordChain (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) :
    (Cglob.{u_m742_affine}).X n :=
  ((Sing.{u_m742_affine}).ιChainComplex (R := RQ.{u_m742_affine})
    (affineWordSimplex.{u_m742_affine} δ n v)).hom
      (ULift.up (1 : ℚ) : ULift.{u_m742_affine} ℚ)

private theorem affineWordChain_boundary (δ : ℝ) (n : ℕ)
    (v : Fin (n + 2) → L) :
    ((Cglob.{u_m742_affine}).d (n + 1) n).hom
        (affineWordChain.{u_m742_affine} δ (n + 1) v) =
      ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val •
        affineWordChain.{u_m742_affine} δ n (fun j => v (i.succAbove j)) := by
  have h := boundary_iota (TopCat.of X3.{u_m742_affine}) n
    (affineWordSimplex.{u_m742_affine} δ (n + 1) v)
    (ULift.up (1 : ℚ) : ULift.{u_m742_affine} ℚ)
  simpa only [affineWordChain, affineWordSimplex_face] using h

end M742AffineFaces


open private M726WordBoxesSupport.latticeWordLower
  M726WordBoxesSupport.latticeWordUpper
  M726WordBoxesSupport.latticeWordDelete
  M726WordBoxesSupport.latticeWordLower_le_vertex
  M726WordBoxesSupport.latticeWordVertex_le_upper
  M726WordBoxesSupport.latticeWordLower_le_upper
  M726WordBoxesSupport.latticeWordLower_le_delete
  M726WordBoxesSupport.latticeWordDelete_upper_le
  M726SignedFacesSupport.m726_signed_double_faces_q1
  from KnotHolonomy.ProofExecution20261021.Task0304ActualLatticeWordCubicalMap

/-
M742 AUTHOR_UNELABORATED body fragment. No imports are executed here.
Requires the exact M729 parent import plus Batteries.Tactic.OpenPrivate.
Requires the unchanged M726WordBoxesSupport body fragment in the same
consumer file (or separately authorized access to those exact private helpers).
No filler, range, or q/r selector is added as a public provider premise.
-/
open private M729CubicalRealizationInternal.L
  M729CubicalRealizationInternal.X
  M729CubicalRealizationInternal.chains
  M729CubicalRealizationInternal.delta
  M729CubicalRealizationInternal.unit
  M729CubicalRealizationInternal.cellBox
  M729CubicalRealizationInternal.supported
  M729CubicalRealizationInternal.supported_mono
  M729CubicalRealizationInternal.actual_cell_cycle_filler
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization

namespace M742WordBoxFillerSupport

open scoped BigOperators

private abbrev m742Lower {m : ℕ} (v : Fin (m + 1) → M729CubicalRealizationInternal.L) : M729CubicalRealizationInternal.L :=
  M726WordBoxesSupport.latticeWordLower v

private abbrev m742Upper {m : ℕ} (v : Fin (m + 1) → M729CubicalRealizationInternal.L) : M729CubicalRealizationInternal.L :=
  M726WordBoxesSupport.latticeWordUpper v

private abbrev m742Delete {m : ℕ} (v : Fin (m + 2) → M729CubicalRealizationInternal.L)
    (i : Fin (m + 2)) : Fin (m + 1) → M729CubicalRealizationInternal.L :=
  M726WordBoxesSupport.latticeWordDelete v i

private def m742WordBox (δ : ℝ) (a b : M729CubicalRealizationInternal.L) : Set M729CubicalRealizationInternal.X.{u} :=
  Set.ofPred (fun x => ∀ j : Fin 3,
    δ * (a j : ℝ) ≤ x.down j ∧ x.down j ≤ δ * (b j : ℝ))

private def m742WordBoxOf {m : ℕ} (δ : ℝ) (v : Fin (m + 1) → M729CubicalRealizationInternal.L) : Set M729CubicalRealizationInternal.X.{u} :=
  m742WordBox δ (m742Lower v) (m742Upper v)

private theorem m742AddExtent (a b : M729CubicalRealizationInternal.L) (j : Fin 3) :
    a j + (b - a) j = b j := by
  change a j + (b j - a j) = b j
  calc
    a j + (b j - a j) = (b j - a j) + a j := add_comm _ _
    _ = b j := sub_add_cancel _ _

private theorem m742WordBox_eq_cellBox (δ : ℝ) (a b : M729CubicalRealizationInternal.L) :
    m742WordBox.{u} δ a b = M729CubicalRealizationInternal.cellBox δ a (b - a) := by
  apply Set.ext
  intro x
  change (∀ j : Fin 3, δ * (a j : ℝ) ≤ x.down j ∧
      x.down j ≤ δ * (b j : ℝ)) ↔
    (∀ j : Fin 3, δ * (a j : ℝ) ≤ x.down j ∧
      x.down j ≤ δ * ((a j + (b - a) j : ℤ) : ℝ))
  simp only [m742AddExtent]

private theorem m742Extent_nonneg {a b : M729CubicalRealizationInternal.L} (hab : a ≤ b) :
    ∀ j : Fin 3, 0 ≤ (b - a) j := by
  intro j
  change 0 ≤ b j - a j
  exact sub_nonneg.mpr (hab j)

private theorem m742WordExtent_nonneg {m : ℕ} (v : Fin (m + 1) → M729CubicalRealizationInternal.L) :
    ∀ j : Fin 3, 0 ≤ (m742Upper v - m742Lower v) j := by
  exact m742Extent_nonneg (M726WordBoxesSupport.latticeWordLower_le_upper v)

private theorem m742WordBoxOf_eq_cellBox {m : ℕ} (δ : ℝ)
    (v : Fin (m + 1) → M729CubicalRealizationInternal.L) :
    m742WordBoxOf.{u} δ v = M729CubicalRealizationInternal.cellBox δ (m742Lower v) (m742Upper v - m742Lower v) := by
  exact m742WordBox_eq_cellBox δ (m742Lower v) (m742Upper v)

private theorem m742WordBox_mono (δ : ℝ) (hδ : 0 < δ)
    {a b c d : M729CubicalRealizationInternal.L} (hlo : a ≤ c) (hhi : d ≤ b) :
    m742WordBox.{u} δ c d ⊆ m742WordBox δ a b := by
  intro x hx j
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hlo j)) hδ.le).trans (hx j).1
  · exact (hx j).2.trans
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hhi j)) hδ.le)

private theorem m742WordFaceBox_subset {m : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (v : Fin (m + 2) → M729CubicalRealizationInternal.L) (i : Fin (m + 2)) :
    m742WordBoxOf.{u} δ (m742Delete v i) ⊆ m742WordBoxOf δ v := by
  exact m742WordBox_mono δ hδ
    (M726WordBoxesSupport.latticeWordLower_le_delete v i)
    (M726WordBoxesSupport.latticeWordDelete_upper_le v i)

private theorem m742WordFace_span_le {m : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (v : Fin (m + 2) → M729CubicalRealizationInternal.L) (i : Fin (m + 2)) (n : ℕ) :
    M729CubicalRealizationInternal.supported n (m742WordBoxOf.{u} δ (m742Delete v i)) ≤
      M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v) := by
  exact M729CubicalRealizationInternal.supported_mono n (m742WordFaceBox_subset δ hδ v i)

private theorem m742Generator_mem_wordSpan {m : ℕ} (δ : ℝ)
    (v : Fin (m + 1) → M729CubicalRealizationInternal.L) (n : ℕ) (σ : C(M729CubicalRealizationInternal.delta n, M729CubicalRealizationInternal.X.{u}))
    (hσ : Set.range σ ⊆ m742WordBoxOf δ v) :
    M729CubicalRealizationInternal.unit M729CubicalRealizationInternal.X n σ ∈ M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v) := by
  exact Submodule.subset_span ⟨σ, hσ, rfl⟩

private theorem m742AffineWord_range_wordBox {m : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (v : Fin (m + 1) → M729CubicalRealizationInternal.L) (σ : C(M729CubicalRealizationInternal.delta m, M729CubicalRealizationInternal.X.{u}))
    (hcoord : ∀ (w : M729CubicalRealizationInternal.delta m) (j : Fin 3),
      (σ w).down j = ∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ))) :
    Set.range σ ⊆ m742WordBoxOf δ v := by
  classical
  rintro _ ⟨w, rfl⟩
  intro j
  rw [hcoord w j]
  have hlo : δ * (m742Lower v j : ℝ) ≤
      ∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ)) := by
    calc
      δ * (m742Lower v j : ℝ) =
          (∑ i : Fin (m + 1), w.weights i) * (δ * (m742Lower v j : ℝ)) := by
            rw [w.total_of_fintype, one_mul]
      _ = ∑ i : Fin (m + 1), w.weights i * (δ * (m742Lower v j : ℝ)) :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Int.cast_le.mpr (M726WordBoxesSupport.latticeWordLower_le_vertex v i j)) hδ.le)
          (w.weights_nonneg i)
  have hhi : (∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ))) ≤
      δ * (m742Upper v j : ℝ) := by
    calc
      (∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ))) ≤
          ∑ i : Fin (m + 1), w.weights i * (δ * (m742Upper v j : ℝ)) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Int.cast_le.mpr (M726WordBoxesSupport.latticeWordVertex_le_upper v i j)) hδ.le)
              (w.weights_nonneg i)
      _ = δ * (m742Upper v j : ℝ) := by
        rw [← Finset.sum_mul, w.total_of_fintype, one_mul]
  exact ⟨hlo, hhi⟩

private theorem m742AffineWord_generator_supported {m : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (v : Fin (m + 1) → M729CubicalRealizationInternal.L) (σ : C(M729CubicalRealizationInternal.delta m, M729CubicalRealizationInternal.X.{u}))
    (hcoord : ∀ (w : M729CubicalRealizationInternal.delta m) (j : Fin 3),
      (σ w).down j = ∑ i : Fin (m + 1), w.weights i * (δ * (v i j : ℝ))) :
    M729CubicalRealizationInternal.unit M729CubicalRealizationInternal.X m σ ∈ M729CubicalRealizationInternal.supported m (m742WordBoxOf δ v) := by
  exact m742Generator_mem_wordSpan δ v m σ
    (m742AffineWord_range_wordBox δ hδ v σ hcoord)

private theorem m742AffineFace_generator_supported_in_parent {m : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (v : Fin (m + 2) → M729CubicalRealizationInternal.L) (i : Fin (m + 2))
    (σ : C(M729CubicalRealizationInternal.delta m, M729CubicalRealizationInternal.X.{u}))
    (hcoord : ∀ (w : M729CubicalRealizationInternal.delta m) (j : Fin 3),
      (σ w).down j = ∑ k : Fin (m + 1),
        w.weights k * (δ * (m742Delete v i k j : ℝ))) :
    M729CubicalRealizationInternal.unit M729CubicalRealizationInternal.X m σ ∈ M729CubicalRealizationInternal.supported m (m742WordBoxOf δ v) := by
  exact m742WordFace_span_le δ hδ v i m
    (m742AffineWord_generator_supported δ hδ (m742Delete v i) σ hcoord)

private theorem m742WordBox_positive_cycle_filler {m : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (v : Fin (m + 1) → M729CubicalRealizationInternal.L)
    (n : ℕ) (hn : n ≠ 0) (z : (M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X.{u}).X n)
    (hz : ((M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).d n (n - 1)).hom z = 0)
    (hspan : z ∈ M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v)) :
    ∃ w : (M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).X (n + 1),
      ((M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).d (n + 1) n).hom w = z ∧
      w ∈ M729CubicalRealizationInternal.supported (n + 1) (m742WordBoxOf δ v) := by
  have hbox : m742WordBoxOf.{u} δ v =
      M729CubicalRealizationInternal.cellBox δ (m742Lower v) (m742Upper v - m742Lower v) :=
    m742WordBoxOf_eq_cellBox δ v
  have hspan' : z ∈ M729CubicalRealizationInternal.supported n
      (M729CubicalRealizationInternal.cellBox δ (m742Lower v) (m742Upper v - m742Lower v)) := by
    simpa only [hbox] using hspan
  obtain ⟨w, hw, hs⟩ := M729CubicalRealizationInternal.actual_cell_cycle_filler δ hδ
    (m742Lower v) (m742Upper v - m742Lower v) (m742WordExtent_nonneg v)
    n hn z hz hspan'
  refine ⟨w, hw, ?_⟩
  simpa only [hbox] using hs

private theorem m742WordBox_difference_cycle_filler {m : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (v : Fin (m + 1) → M729CubicalRealizationInternal.L)
    (n : ℕ) (hn : n ≠ 0) (a b : (M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X.{u}).X n)
    (ha : a ∈ M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v))
    (hb : b ∈ M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v))
    (hz : ((M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).d n (n - 1)).hom (a - b) = 0) :
    ∃ w : (M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).X (n + 1),
      ((M729CubicalRealizationInternal.chains M729CubicalRealizationInternal.X).d (n + 1) n).hom w = a - b ∧
      w ∈ M729CubicalRealizationInternal.supported (n + 1) (m742WordBoxOf δ v) := by
  exact m742WordBox_positive_cycle_filler δ hδ v n hn (a - b) hz
    ((M729CubicalRealizationInternal.supported n (m742WordBoxOf δ v)).sub_mem ha hb)

end M742WordBoxFillerSupport

/-
M742 private generic support fragment. Source only: not elaborated or compiled.
The actual realization map, supported-span submodule, and unit-cell hypotheses
are supplied by the consumer. No imports or public provider are added here.
-/

open scoped BigOperators

namespace M742FiniteSupportSpan

private theorem finsupp_linearMap_mem_of_unit_support
    {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : (α →₀ ℚ) →ₗ[ℚ] M) (P : Submodule ℚ M) (c : α →₀ ℚ)
    (h : ∀ i ∈ c.support, T (Finsupp.single i (1 : ℚ)) ∈ P) :
    T c ∈ P := by
  classical
  have hsingle (i : α) :
      T (Finsupp.single i (c i)) =
        (c i) • T (Finsupp.single i (1 : ℚ)) := by
    change (T.comp (Finsupp.lsingle (R := ℚ) (M := ℚ) i)) (c i) =
      (c i) • (T.comp (Finsupp.lsingle (R := ℚ) (M := ℚ) i)) (1 : ℚ)
    simpa only [smul_eq_mul, mul_one] using
      (T.comp (Finsupp.lsingle (R := ℚ) (M := ℚ) i)).map_smul (c i) (1 : ℚ)
  have hc : T c = ∑ i ∈ c.support, T (Finsupp.single i (c i)) := by
    calc
      T c = T (c.sum Finsupp.single) :=
        congrArg T (Finsupp.sum_single c).symm
      _ = ∑ i ∈ c.support, T (Finsupp.single i (c i)) := by
        change T (∑ i ∈ c.support, Finsupp.single i (c i)) = _
        exact map_sum T (fun i => Finsupp.single i (c i)) c.support
  rw [hc]
  apply P.sum_mem
  intro i hi
  rw [hsingle i]
  exact P.smul_mem (c i) (h i hi)

end M742FiniteSupportSpan


namespace M742Internal
open M742AffineFaces M742WordBoxFillerSupport M742FiniteSupportSpan

private abbrev L := Fin 3 → ℤ
private abbrev C0 := L →₀ ℚ
private abbrev F12 := (Fin 3 × L) →₀ ℚ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev Cglob : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ).obj (TopCat.of X3.{u})
private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev lower {n : ℕ} (v : Fin (n + 1) → L) :=
  M726WordBoxesSupport.latticeWordLower v
private abbrev upper {n : ℕ} (v : Fin (n + 1) → L) :=
  M726WordBoxesSupport.latticeWordUpper v
private abbrev delete {n : ℕ} (v : Fin (n + 2) → L) (i : Fin (n + 2)) :=
  fun j : Fin (n + 1) => v (i.succAbove j)
private abbrev Box {n : ℕ} (δ : ℝ) (v : Fin (n + 1) → L) : Set X3.{u} :=
  m742WordBoxOf.{u} δ v

private abbrev supported (n : ℕ) (K : Set X3.{u}) :
    Submodule ℚ ((Cglob.{u}).X n) :=
  M729CubicalRealizationInternal.supported.{u} n K

private abbrev gen (n : ℕ) (σ : C(Δ n, X3.{u})) : (Cglob.{u}).X n :=
  M729CubicalRealizationInternal.unit.{u} X3.{u} n σ

private abbrev A (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) : (Cglob.{u}).X n :=
  affineWordChain.{u} δ n v

private structure BoundaryData where
  d3 : C0 →ₗ[ℚ] F12
  d2 : F12 →ₗ[ℚ] F12
  d1 : F12 →ₗ[ℚ] C0
  c3 : ∀ c i k, d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - Pi.single i 1) - c k)
  c20 : ∀ f k, d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
    - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))
  c21 : ∀ f k, d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
    + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))
  c22 : ∀ f k, d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
    + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))
  c1 : ∀ e k, d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))

/-- Every coefficient, including all three d2 components, identifies the maps. -/
private theorem boundary_unique (D E : BoundaryData) :
    D.d3 = E.d3 ∧ D.d2 = E.d2 ∧ D.d1 = E.d1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro c
    apply Finsupp.ext
    rintro ⟨i, k⟩
    rw [D.c3, E.c3]
  · apply LinearMap.ext
    intro f
    apply Finsupp.ext
    rintro ⟨i, k⟩
    fin_cases i
    · change D.d2 f ((0 : Fin 3), k) = E.d2 f ((0 : Fin 3), k)
      rw [D.c20, E.c20]
    · change D.d2 f ((1 : Fin 3), k) = E.d2 f ((1 : Fin 3), k)
      rw [D.c21, E.c21]
    · change D.d2 f ((2 : Fin 3), k) = E.d2 f ((2 : Fin 3), k)
      rw [D.c22, E.c22]
  · apply LinearMap.ext
    intro e
    apply Finsupp.ext
    intro k
    rw [D.c1, E.c1]

private structure WordData (D : BoundaryData) where
  q1 : (Fin 2 → L) → F12
  q2 : (Fin 3 → L) → F12
  q3 : (Fin 4 → L) → C0
  b1 : ∀ v, D.d1 (q1 v) = Finsupp.single (v 1) (1 : ℚ) - Finsupp.single (v 0) 1
  b2 : ∀ v, D.d2 (q2 v) = ∑ i : Fin 3, (-1 : ℚ) ^ i.val • q1 (delete v i)
  b3 : ∀ v, D.d3 (q3 v) = ∑ i : Fin 4, (-1 : ℚ) ^ i.val • q2 (delete v i)
  s1 : ∀ v e, e ∈ (q1 v).support → ∀ j : Fin 3,
    lower v j ≤ e.2 j ∧ e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ upper v j
  s2 : ∀ v f, f ∈ (q2 v).support → ∀ j : Fin 3,
    lower v j ≤ f.2 j ∧ f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ upper v j
  s3 : ∀ v k, k ∈ (q3 v).support → ∀ j : Fin 3,
    lower v j ≤ k j ∧ k j + 1 ≤ upper v j

private structure RealizationData (D : BoundaryData) (δ : ℝ) where
  r0 : C0 →ₗ[ℚ] (Cglob.{u}).X 0
  r1 : F12 →ₗ[ℚ] (Cglob.{u}).X 1
  r2 : F12 →ₗ[ℚ] (Cglob.{u}).X 2
  r3 : C0 →ₗ[ℚ] (Cglob.{u}).X 3
  vertex : ∀ k, r0 (Finsupp.single k (1 : ℚ)) = gen.{u} 0
    (ContinuousMap.const (Δ 0)
      (ULift.up (WithLp.toLp 2 (fun j : Fin 3 => δ * (k j : ℝ))) : X3.{u}))
  chain1 : (((Cglob.{u}).d 1 0).hom).comp r1 = r0.comp D.d1
  chain2 : (((Cglob.{u}).d 2 1).hom).comp r2 = r1.comp D.d2
  chain3 : (((Cglob.{u}).d 3 2).hom).comp r3 = r2.comp D.d3
  span0 : ∀ k, r0 (Finsupp.single k (1 : ℚ)) ∈ supported.{u} 0
    (M729CubicalRealizationInternal.cellBox.{u} δ k (fun _ => 0))
  span1 : ∀ i k, r1 (Finsupp.single (i, k) (1 : ℚ)) ∈ supported.{u} 1
    (M729CubicalRealizationInternal.cellBox.{u} δ k
      (fun j => if j = i then (1 : ℤ) else 0))
  span2 : ∀ i k, r2 (Finsupp.single (i, k) (1 : ℚ)) ∈ supported.{u} 2
    (M729CubicalRealizationInternal.cellBox.{u} δ k
      (fun j => if j ≠ i then (1 : ℤ) else 0))
  span3 : ∀ k, r3 (Finsupp.single k (1 : ℚ)) ∈ supported.{u} 3
    (M729CubicalRealizationInternal.cellBox.{u} δ k (fun _ => 1))

private theorem affine_coordinate (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L)
    (w : Δ n) (j : Fin 3) :
    (affineWordMap.{u} δ n v w).down j =
      ∑ i : Fin (n + 1), w.weights i * (δ * (v i j : ℝ)) := by
  have hv := congrArg (fun x : X3.{u} => x.down) (affineWordMap_apply.{u} δ n v w)
  rw [hv]
  let ev : E3 →ₗ[ℝ] ℝ := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j
  change ev (∑ i : Fin (n + 1), w.weights i •
    WithLp.toLp 2 (fun k => δ * (v i k : ℝ))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

private theorem affine_supported (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (v : Fin (n + 1) → L) : A.{u} δ n v ∈ supported.{u} n (Box.{u} δ v) := by
  exact m742AffineWord_generator_supported.{u} δ hδ v (affineWordMap.{u} δ n v)
    (affine_coordinate.{u} δ n v)

private theorem affine_zero_eq (D : BoundaryData) (δ : ℝ) (R : RealizationData.{u} D δ)
    (v : Fin 1 → L) : A.{u} δ 0 v = R.r0 (Finsupp.single (v 0) (1 : ℚ)) := by
  rw [R.vertex]
  change gen.{u} 0 (affineWordMap.{u} δ 0 v) = _
  rw [affineWordMap_zero]

private theorem cell_subset_word {m : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (v : Fin (m + 1) → L) (k ext : L)
    (h : ∀ j : Fin 3, lower v j ≤ k j ∧ k j + ext j ≤ upper v j) :
    M729CubicalRealizationInternal.cellBox δ k ext ⊆ Box.{u} δ v := by
  intro x hx j
  exact ⟨(mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h j).1) hδ.le).trans (hx j).1,
    (hx j).2.trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h j).2) hδ.le)⟩

private theorem realized_q1_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ) (v : Fin 2 → L) :
    R.r1 (Q.q1 v) ∈ supported.{u} 1 (Box.{u} δ v) := by
  apply finsupp_linearMap_mem_of_unit_support R.r1 (supported.{u} 1 (Box.{u} δ v)) (Q.q1 v)
  intro e he
  exact M729CubicalRealizationInternal.supported_mono 1
    (cell_subset_word δ hδ v e.2 (fun j => if j = e.1 then (1 : ℤ) else 0) (Q.s1 v e he))
    (R.span1 e.1 e.2)

private theorem realized_q2_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ) (v : Fin 3 → L) :
    R.r2 (Q.q2 v) ∈ supported.{u} 2 (Box.{u} δ v) := by
  apply finsupp_linearMap_mem_of_unit_support R.r2 (supported.{u} 2 (Box.{u} δ v)) (Q.q2 v)
  intro f hf
  exact M729CubicalRealizationInternal.supported_mono 2
    (cell_subset_word δ hδ v f.2 (fun j => if j ≠ f.1 then (1 : ℤ) else 0) (Q.s2 v f hf))
    (R.span2 f.1 f.2)

private theorem realized_q3_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ) (v : Fin 4 → L) :
    R.r3 (Q.q3 v) ∈ supported.{u} 3 (Box.{u} δ v) := by
  apply finsupp_linearMap_mem_of_unit_support R.r3 (supported.{u} 3 (Box.{u} δ v)) (Q.q3 v)
  intro k hk
  exact M729CubicalRealizationInternal.supported_mono 3
    (cell_subset_word δ hδ v k (fun _ => 1) (Q.s3 v k hk)) (R.span3 k)

private theorem realized_q1_boundary (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ) (v : Fin 2 → L) :
    ((Cglob.{u}).d 1 0).hom (R.r1 (Q.q1 v)) =
      R.r0 (Finsupp.single (v 1) (1 : ℚ)) - R.r0 (Finsupp.single (v 0) 1) := by
  have h := LinearMap.congr_fun R.chain1 (Q.q1 v)
  change ((Cglob.{u}).d 1 0).hom (R.r1 (Q.q1 v)) = R.r0 (D.d1 (Q.q1 v)) at h
  simpa only [Q.b1, map_sub] using h

private theorem realized_q2_boundary (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ) (v : Fin 3 → L) :
    ((Cglob.{u}).d 2 1).hom (R.r2 (Q.q2 v)) =
      ∑ i : Fin 3, (-1 : ℚ) ^ i.val • R.r1 (Q.q1 (delete v i)) := by
  have h := LinearMap.congr_fun R.chain2 (Q.q2 v)
  change ((Cglob.{u}).d 2 1).hom (R.r2 (Q.q2 v)) = R.r1 (D.d2 (Q.q2 v)) at h
  simpa only [Q.b2, map_sum, map_smul] using h

private theorem realized_q3_boundary (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ) (v : Fin 4 → L) :
    ((Cglob.{u}).d 3 2).hom (R.r3 (Q.q3 v)) =
      ∑ i : Fin 4, (-1 : ℚ) ^ i.val • R.r2 (Q.q2 (delete v i)) := by
  have h := LinearMap.congr_fun R.chain3 (Q.q3 v)
  change ((Cglob.{u}).d 3 2).hom (R.r3 (Q.q3 v)) = R.r2 (D.d3 (Q.q3 v)) at h
  simpa only [Q.b3, map_sum, map_smul] using h


private def residual1 (D : BoundaryData) (Q : WordData D) (δ : ℝ)
    (R : RealizationData.{u} D δ) (v : Fin 2 → L) : (Cglob.{u}).X 1 :=
  A.{u} δ 1 v - R.r1 (Q.q1 v)

private def residual2 (D : BoundaryData) (Q : WordData D) (δ : ℝ)
    (R : RealizationData.{u} D δ) (H1 : (Fin 2 → L) → (Cglob.{u}).X 2)
    (v : Fin 3 → L) : (Cglob.{u}).X 2 :=
  A.{u} δ 2 v - R.r2 (Q.q2 v) - ∑ i : Fin 3, (-1 : ℚ) ^ i.val • H1 (delete v i)

private def residual3 (D : BoundaryData) (Q : WordData D) (δ : ℝ)
    (R : RealizationData.{u} D δ) (H2 : (Fin 3 → L) → (Cglob.{u}).X 3)
    (v : Fin 4 → L) : (Cglob.{u}).X 3 :=
  A.{u} δ 3 v - R.r3 (Q.q3 v) - ∑ i : Fin 4, (-1 : ℚ) ^ i.val • H2 (delete v i)

private theorem residual1_cycle (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ) (v : Fin 2 → L) :
    ((Cglob.{u}).d 1 0).hom (residual1 D Q δ R v) = 0 := by
  have hA : ((Cglob.{u}).d 1 0).hom (A.{u} δ 1 v) =
      R.r0 (Finsupp.single (v 1) (1 : ℚ)) - R.r0 (Finsupp.single (v 0) 1) := by
    rw [affineWordChain_boundary.{u} δ 0 v]
    norm_num [affine_zero_eq D δ R, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel
  rw [residual1, map_sub, hA, realized_q1_boundary D Q δ R v, sub_self]

private theorem residual2_cycle (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ) (H1 : (Fin 2 → L) → (Cglob.{u}).X 2)
    (hH1 : ∀ v, ((Cglob.{u}).d 2 1).hom (H1 v) = residual1 D Q δ R v)
    (v : Fin 3 → L) :
    ((Cglob.{u}).d 2 1).hom (residual2 D Q δ R H1 v) = 0 := by
  calc
    ((Cglob.{u}).d 2 1).hom (residual2 D Q δ R H1 v) =
        (∑ i : Fin 3, (-1 : ℚ) ^ i.val • A.{u} δ 1 (delete v i)) -
        (∑ i : Fin 3, (-1 : ℚ) ^ i.val • R.r1 (Q.q1 (delete v i))) -
        ∑ i : Fin 3, (-1 : ℚ) ^ i.val •
          (A.{u} δ 1 (delete v i) - R.r1 (Q.q1 (delete v i))) := by
      simp only [residual2, map_sub, map_sum, map_smul, affineWordChain_boundary.{u},
        realized_q2_boundary, hH1, residual1, A, delete]
    _ = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel

private theorem residual3_cycle (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (R : RealizationData.{u} D δ)
    (H1 : (Fin 2 → L) → (Cglob.{u}).X 2) (H2 : (Fin 3 → L) → (Cglob.{u}).X 3)
    (hH2 : ∀ v, ((Cglob.{u}).d 3 2).hom (H2 v) = residual2 D Q δ R H1 v)
    (v : Fin 4 → L) :
    ((Cglob.{u}).d 3 2).hom (residual3 D Q δ R H2 v) = 0 := by
  calc
    ((Cglob.{u}).d 3 2).hom (residual3 D Q δ R H2 v) =
        (∑ i : Fin 4, (-1 : ℚ) ^ i.val • A.{u} δ 2 (delete v i)) -
        (∑ i : Fin 4, (-1 : ℚ) ^ i.val • R.r2 (Q.q2 (delete v i))) -
        ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
          (A.{u} δ 2 (delete v i) - R.r2 (Q.q2 (delete v i)) -
            ∑ j : Fin 3, (-1 : ℚ) ^ j.val • H1 (delete (delete v i) j)) := by
      simp only [residual3, map_sub, map_sum, map_smul, affineWordChain_boundary.{u},
        realized_q3_boundary, hH2, residual2, A, delete]
    _ = ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
        (∑ j : Fin 3, (-1 : ℚ) ^ j.val • H1 (delete (delete v i) j)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    _ = 0 := M726SignedFacesSupport.m726_signed_double_faces_q1 H1 v

private theorem residual1_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ) (v : Fin 2 → L) :
    residual1 D Q δ R v ∈ supported.{u} 1 (Box.{u} δ v) := by
  exact (supported.{u} 1 (Box.{u} δ v)).sub_mem
    (affine_supported δ hδ 1 v) (realized_q1_supported D Q δ hδ R v)

private theorem residual2_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ)
    (H1 : (Fin 2 → L) → (Cglob.{u}).X 2)
    (hH1 : ∀ v, H1 v ∈ supported.{u} 2 (Box.{u} δ v)) (v : Fin 3 → L) :
    residual2 D Q δ R H1 v ∈ supported.{u} 2 (Box.{u} δ v) := by
  apply (supported.{u} 2 (Box.{u} δ v)).sub_mem
  · exact (supported.{u} 2 (Box.{u} δ v)).sub_mem
      (affine_supported δ hδ 2 v) (realized_q2_supported D Q δ hδ R v)
  · apply (supported.{u} 2 (Box.{u} δ v)).sum_mem
    intro i _
    apply (supported.{u} 2 (Box.{u} δ v)).smul_mem
    exact m742WordFace_span_le δ hδ v i 2 (hH1 (delete v i))

private theorem residual3_supported (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ)
    (H2 : (Fin 3 → L) → (Cglob.{u}).X 3)
    (hH2 : ∀ v, H2 v ∈ supported.{u} 3 (Box.{u} δ v)) (v : Fin 4 → L) :
    residual3 D Q δ R H2 v ∈ supported.{u} 3 (Box.{u} δ v) := by
  apply (supported.{u} 3 (Box.{u} δ v)).sub_mem
  · exact (supported.{u} 3 (Box.{u} δ v)).sub_mem
      (affine_supported δ hδ 3 v) (realized_q3_supported D Q δ hδ R v)
  · apply (supported.{u} 3 (Box.{u} δ v)).sum_mem
    intro i _
    apply (supported.{u} 3 (Box.{u} δ v)).smul_mem
    exact m742WordFace_span_le δ hδ v i 3 (hH2 (delete v i))

/-- All lower-dimensional choices are made as complete word functions first. -/
private theorem construct_word_homotopy (D : BoundaryData) (Q : WordData D)
    (δ : ℝ) (hδ : 0 < δ) (R : RealizationData.{u} D δ) :
    ∃ (H0 : (Fin 1 → L) → (Cglob.{u}).X 1)
      (H1 : (Fin 2 → L) → (Cglob.{u}).X 2)
      (H2 : (Fin 3 → L) → (Cglob.{u}).X 3)
      (H3 : (Fin 4 → L) → (Cglob.{u}).X 4),
      H0 = 0 ∧
      (∀ v, ((Cglob.{u}).d 2 1).hom (H1 v) = residual1 D Q δ R v) ∧
      (∀ v, ((Cglob.{u}).d 3 2).hom (H2 v) = residual2 D Q δ R H1 v) ∧
      (∀ v, ((Cglob.{u}).d 4 3).hom (H3 v) = residual3 D Q δ R H2 v) ∧
      (∀ v, H0 v ∈ supported.{u} 1 (Box.{u} δ v)) ∧
      (∀ v, H1 v ∈ supported.{u} 2 (Box.{u} δ v)) ∧
      (∀ v, H2 v ∈ supported.{u} 3 (Box.{u} δ v)) ∧
      (∀ v, H3 v ∈ supported.{u} 4 (Box.{u} δ v)) := by
  classical
  have fill1 (v : Fin 2 → L) : ∃ w : (Cglob.{u}).X 2,
      ((Cglob.{u}).d 2 1).hom w = residual1 D Q δ R v ∧
      w ∈ supported.{u} 2 (Box.{u} δ v) :=
    m742WordBox_positive_cycle_filler δ hδ v 1 (by decide) (residual1 D Q δ R v)
      (residual1_cycle D Q δ R v) (residual1_supported D Q δ hδ R v)
  let H1 : (Fin 2 → L) → (Cglob.{u}).X 2 := fun v => Classical.choose (fill1 v)
  have b1 (v) : ((Cglob.{u}).d 2 1).hom (H1 v) = residual1 D Q δ R v :=
    (Classical.choose_spec (fill1 v)).1
  have s1 (v) : H1 v ∈ supported.{u} 2 (Box.{u} δ v) :=
    (Classical.choose_spec (fill1 v)).2
  have fill2 (v : Fin 3 → L) : ∃ w : (Cglob.{u}).X 3,
      ((Cglob.{u}).d 3 2).hom w = residual2 D Q δ R H1 v ∧
      w ∈ supported.{u} 3 (Box.{u} δ v) :=
    m742WordBox_positive_cycle_filler δ hδ v 2 (by decide) (residual2 D Q δ R H1 v)
      (residual2_cycle D Q δ R H1 b1 v) (residual2_supported D Q δ hδ R H1 s1 v)
  let H2 : (Fin 3 → L) → (Cglob.{u}).X 3 := fun v => Classical.choose (fill2 v)
  have b2 (v) : ((Cglob.{u}).d 3 2).hom (H2 v) = residual2 D Q δ R H1 v :=
    (Classical.choose_spec (fill2 v)).1
  have s2 (v) : H2 v ∈ supported.{u} 3 (Box.{u} δ v) :=
    (Classical.choose_spec (fill2 v)).2
  have fill3 (v : Fin 4 → L) : ∃ w : (Cglob.{u}).X 4,
      ((Cglob.{u}).d 4 3).hom w = residual3 D Q δ R H2 v ∧
      w ∈ supported.{u} 4 (Box.{u} δ v) :=
    m742WordBox_positive_cycle_filler δ hδ v 3 (by decide) (residual3 D Q δ R H2 v)
      (residual3_cycle D Q δ R H1 H2 b2 v) (residual3_supported D Q δ hδ R H2 s2 v)
  let H3 : (Fin 4 → L) → (Cglob.{u}).X 4 := fun v => Classical.choose (fill3 v)
  refine ⟨0, H1, H2, H3, rfl, b1, b2, ?_, ?_, s1, s2, ?_⟩
  · intro v
    exact (Classical.choose_spec (fill3 v)).1
  · intro v
    exact (supported.{u} 1 (Box.{u} δ v)).zero_mem
  · intro v
    exact (Classical.choose_spec (fill3 v)).2

end M742Internal


namespace KnotHolonomy.ProofExecution20261021.Task0304ActualAffineWordComparison
open M742Internal

/-- SAME chosen word cubical maps and actual cubical realization, compared with
literal affine singular simplices by globally chosen, coordinate-hull-supported
positive-degree fillers. This is not an open-complement filling theorem. -/
theorem actual_affine_word_comparison :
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
      (∀ a : L,
      ∃ (H0 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ)),
        (∀ c : L →₀ ℚ,
          d1 (H0 c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)) ∧
        d2.comp H1 + H0.comp d1 = LinearMap.id ∧
        d3.comp H2 + H1.comp d2 = LinearMap.id ∧
        H2.comp d3 = LinearMap.id ∧
        ∀ b : L, (∀ j : Fin 3, a j ≤ b j) →
          (∀ c : L →₀ ℚ,
            (∀ k ∈ c.support, ∀ j : Fin 3, a j ≤ k j ∧ k j ≤ b j) →
            ∀ e ∈ (H0 c).support, ∀ j : Fin 3,
              a j ≤ e.2 j ∧ e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ e : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ e.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j = k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ f ∈ (H1 e).support, ∀ j : Fin 3,
              a j ≤ f.2 j ∧ f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ f : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ f.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j ≠ k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ k ∈ (H2 f).support, ∀ j : Fin 3,
              a j ≤ k j ∧ k j + 1 ≤ b j)) ∧
      let lower : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
        (Finset.univ : Finset (Fin (n + 1))).inf'
          ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
      let upper : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
        (Finset.univ : Finset (Fin (n + 1))).sup'
          ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
      ∃ (q1 : (Fin 2 → L) → ((Fin 3 × L) →₀ ℚ))
        (q2 : (Fin 3 → L) → ((Fin 3 × L) →₀ ℚ))
        (q3 : (Fin 4 → L) → (L →₀ ℚ)),
        (∀ v : Fin 2 → L,
          d1 (q1 v) = Finsupp.single (v 1) (1 : ℚ) -
            Finsupp.single (v 0) (1 : ℚ)) ∧
        (∀ v : Fin 3 → L,
          d2 (q2 v) = ∑ i : Fin 3, (-1 : ℚ) ^ i.val •
            q1 (fun j : Fin 2 => v (i.succAbove j))) ∧
        (∀ v : Fin 4 → L,
          d3 (q3 v) = ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
            q2 (fun j : Fin 3 => v (i.succAbove j))) ∧
        (∀ v : Fin 5 → L,
          ∑ i : Fin 5, (-1 : ℚ) ^ i.val •
            q3 (fun j : Fin 4 => v (i.succAbove j)) = 0) ∧
        (∀ (v : Fin 2 → L) (e : Fin 3 × L), e ∈ (q1 v).support →
          ∀ j : Fin 3, lower 1 v j ≤ e.2 j ∧
            e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ upper 1 v j) ∧
        (∀ (v : Fin 3 → L) (f : Fin 3 × L), f ∈ (q2 v).support →
          ∀ j : Fin 3, lower 2 v j ≤ f.2 j ∧
            f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ upper 2 v j) ∧
        (∀ (v : Fin 4 → L) (k : L), k ∈ (q3 v).support →
          ∀ j : Fin 3, lower 3 v j ≤ k j ∧ k j + 1 ≤ upper 3 v j) ∧
        (let E := EuclideanSpace ℝ (Fin 3)
        let X : Type u := ULift.{u} E
        let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
        let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
          (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
        ∀ (O : Set X),
        let Y : TopCat.{u} := TopCat.of ↥O
        let Sing := TopCat.toSSet.obj Y
        ∀ (δ : ℝ), 0 < δ →
        let word : (n : ℕ) → Sing.obj (Opposite.op ⦋n⦌) → (Fin (n + 1) → L) :=
          fun n σ i j => Int.floor
            ((((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ)
              (Convexity.StdSimplex.single i)).val.down j) / δ)
        ∃ (Q0 : (C.obj Y).X 0 →ₗ[ℚ] (L →₀ ℚ))
          (Q1 : (C.obj Y).X 1 →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
          (Q2 : (C.obj Y).X 2 →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
          (Q3 : (C.obj Y).X 3 →ₗ[ℚ] (L →₀ ℚ)),
          (∀ (σ : Sing.obj (Opposite.op ⦋0⦌)) (a : ULift.{u} ℚ),
            Q0 ((Sing.ιChainComplex (R := R) σ).hom a) =
              a.down • Finsupp.single (word 0 σ 0) (1 : ℚ)) ∧
          (∀ (σ : Sing.obj (Opposite.op ⦋1⦌)) (a : ULift.{u} ℚ),
            Q1 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q1 (word 1 σ)) ∧
          (∀ (σ : Sing.obj (Opposite.op ⦋2⦌)) (a : ULift.{u} ℚ),
            Q2 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q2 (word 2 σ)) ∧
          (∀ (σ : Sing.obj (Opposite.op ⦋3⦌)) (a : ULift.{u} ℚ),
            Q3 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q3 (word 3 σ)) ∧
          d1.comp Q1 = Q0.comp (((C.obj Y).d 1 0).hom) ∧
          d2.comp Q2 = Q1.comp (((C.obj Y).d 2 1).hom) ∧
          d3.comp Q3 = Q2.comp (((C.obj Y).d 3 2).hom) ∧
          ∀ (z : (C.obj Y).X 3), ((C.obj Y).d 3 2).hom z = 0 → Q3 z = 0) ∧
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
          supported 3 (cellBox k (fun _ => 1))) ∧
      let wordBox : (n : ℕ) → (Fin (n + 1) → L) → Set X := fun n v =>
        Set.ofPred (fun x : X => ∀ j : Fin 3,
          δ * (lower n v j : ℝ) ≤ x.down j ∧
            x.down j ≤ δ * (upper n v j : ℝ))
      ∃ affine : (n : ℕ) → (Fin (n + 1) → L) → C(Δ n, X),
        (∀ (n : ℕ) (v : Fin (n + 1) → L) (w : Δ n),
          (affine n v w).down = ∑ i : Fin (n + 1), w.weights i •
            WithLp.toLp 2 (fun j : Fin 3 => δ * (v i j : ℝ))) ∧
        let A : (n : ℕ) → (Fin (n + 1) → L) → (C.obj Y).X n :=
          fun n v => gen n (affine n v)
        (∀ v : Fin 1 → L, A 0 v = r0 (Finsupp.single (v 0) (1 : ℚ))) ∧
        (∀ (n : ℕ) (v : Fin (n + 2) → L),
          ((C.obj Y).d (n + 1) n).hom (A (n + 1) v) =
            ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val •
              A n (fun j : Fin (n + 1) => v (i.succAbove j))) ∧
        (∀ (n : ℕ) (v : Fin (n + 1) → L), A n v ∈ supported n (wordBox n v)) ∧
        ∃ (H0 : (Fin 1 → L) → (C.obj Y).X 1)
          (H1 : (Fin 2 → L) → (C.obj Y).X 2)
          (H2 : (Fin 3 → L) → (C.obj Y).X 3)
          (H3 : (Fin 4 → L) → (C.obj Y).X 4),
          H0 = 0 ∧
          (∀ v : Fin 2 → L,
            ((C.obj Y).d 2 1).hom (H1 v) = A 1 v - r1 (q1 v)) ∧
          (∀ v : Fin 3 → L,
            ((C.obj Y).d 3 2).hom (H2 v) = A 2 v - r2 (q2 v) -
              ∑ i : Fin 3, (-1 : ℚ) ^ i.val •
                H1 (fun j : Fin 2 => v (i.succAbove j))) ∧
          (∀ v : Fin 4 → L,
            ((C.obj Y).d 4 3).hom (H3 v) = A 3 v - r3 (q3 v) -
              ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
                H2 (fun j : Fin 3 => v (i.succAbove j))) ∧
          (∀ v : Fin 1 → L, H0 v ∈ supported 1 (wordBox 0 v)) ∧
          (∀ v : Fin 2 → L, H1 v ∈ supported 2 (wordBox 1 v)) ∧
          (∀ v : Fin 3 → L, H2 v ∈ supported 3 (wordBox 2 v)) ∧
          (∀ v : Fin 4 → L, H3 v ∈ supported 4 (wordBox 3 v)) := by
  classical
  dsimp only
  have hQ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap.actual_singular_vertex_cubical_map.{u}
  dsimp only at hQ
  obtain ⟨d3, hc3, hinj, d2, hc20, hc21, hc22, d1, hc1, h23, h12, hFill,
    q1, q2, q3, hq1, hq2, hq3, hq4, hs1, hs2, hs3, hVertexMaps⟩ := hQ
  let D : BoundaryData := BoundaryData.mk d3 d2 d1 hc3 hc20 hc21 hc22 hc1
  let Q : WordData D := WordData.mk q1 q2 q3 hq1 hq2 hq3 hs1 hs2 hs3
  have hR :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization.actual_cubical_singular_realization.{u}
  dsimp only at hR
  obtain ⟨e3, he3, heinj, e2, he20, he21, he22, e1, he1, he23, he12, hReal⟩ := hR
  let E : BoundaryData := BoundaryData.mk e3 e2 e1 he3 he20 he21 he22 he1
  have hDE : d3 = e3 ∧ d2 = e2 ∧ d1 = e1 := boundary_unique D E
  rcases hDE with ⟨hde3, hde2, hde1⟩
  subst e3
  subst e2
  subst e1
  refine ⟨d3, hc3, hinj, d2, hc20, hc21, hc22, d1, hc1, h23, h12, hFill,
    q1, q2, q3, hq1, hq2, hq3, hq4, hs1, hs2, hs3, hVertexMaps, ?_⟩
  intro δ hδ
  have hr := hReal δ hδ
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hrchain1, hrchain2, hrchain3,
    hrspan0, hrspan1, hrspan2, hrspan3⟩ := hr
  let R : RealizationData.{u} D δ := RealizationData.mk r0 r1 r2 r3 hr0
    hrchain1 hrchain2 hrchain3 hrspan0 hrspan1 hrspan2 hrspan3
  refine ⟨r0, r1, r2, r3, hr0, hr1, hrchain1, hrchain2, hrchain3,
    hrspan0, hrspan1, hrspan2, hrspan3, ?_⟩
  refine ⟨(fun n v => M742AffineFaces.affineWordMap δ n v), ?_, ?_⟩
  · intro n v w
    exact congrArg (fun x : X3 => x.down) (M742AffineFaces.affineWordMap_apply δ n v w)
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v
      exact affine_zero_eq D δ R v
    · intro n v
      exact M742AffineFaces.affineWordChain_boundary δ n v
    · intro n v
      exact affine_supported δ hδ n v
    · obtain ⟨H0, H1, H2, H3, h0, hb1, hb2, hb3, hsup0, hsup1, hsup2, hsup3⟩ :=
        construct_word_homotopy.{u} D Q δ hδ R
      exact ⟨H0, H1, H2, H3, h0, hb1, hb2, hb3, hsup0, hsup1, hsup2, hsup3⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualAffineWordComparison
