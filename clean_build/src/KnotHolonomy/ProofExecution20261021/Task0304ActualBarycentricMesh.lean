import KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Actual finite-word barycentric mesh on the same capital StdSimplex and SAME beta.
The measured set lies in the finite Pi space of weights, with its standard sup norm.
No MetricSpace instance is assumed on StdSimplex and no chain operation is constructed.
Source-only candidate: no native/import/printer/probe execution. -/
noncomputable section
set_option autoImplicit false
open Convexity Function
open scoped BigOperators Topology

namespace M614ActualBarycentricMesh
open Convexity Function
open scoped BigOperators Topology
attribute [local instance] ConvexSpace.ofModule

section NestedMeanAlgebra

open scoped BigOperators

variable {ι E : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

private lemma mean_card_smul (v : ι → E) (S : Finset ι) (hS : S.Nonempty) :
    (S.card : ℝ) • mean v S = ∑ i ∈ S, v i := by
  have hS0 : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast hS.card_ne_zero
  unfold mean
  rw [smul_smul, mul_inv_cancel₀ hS0, one_smul]

private lemma nested_mean_sub (v : ι → E) (A B : Finset ι)
    (hAB : A ⊆ B) (hA : A.Nonempty) :
    mean v A - mean v B =
      (B.card : ℝ)⁻¹ • ∑ i ∈ B \ A, (mean v A - v i) := by
  have hB : B.Nonempty := by
    rcases hA with ⟨i, hi⟩
    exact ⟨i, hAB hi⟩
  have hB0 : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast hB.card_ne_zero
  have hAmean := mean_card_smul v A hA
  have hBmean := mean_card_smul v B hB
  have hcard : (B.card : ℝ) = ((B \ A).card : ℝ) + (A.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hAB).symm
  have hsum : (∑ i ∈ B, v i) = (∑ i ∈ B \ A, v i) + ∑ i ∈ A, v i :=
    (Finset.sum_sdiff hAB).symm
  have hscaled : (B.card : ℝ) • (mean v A - mean v B) =
      ∑ i ∈ B \ A, (mean v A - v i) := by
    calc
      (B.card : ℝ) • (mean v A - mean v B) =
          (((B \ A).card : ℝ) + (A.card : ℝ)) • mean v A -
            ((∑ i ∈ B \ A, v i) + ∑ i ∈ A, v i) := by
        rw [smul_sub, hBmean, hcard, hsum]
      _ = ((B \ A).card : ℝ) • mean v A - ∑ i ∈ B \ A, v i := by
        rw [add_smul, hAmean]
        abel
      _ = ∑ i ∈ B \ A, (mean v A - v i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  calc
    mean v A - mean v B =
        ((B.card : ℝ)⁻¹ * (B.card : ℝ)) • (mean v A - mean v B) := by
      rw [inv_mul_cancel₀ hB0, one_smul]
    _ = (B.card : ℝ)⁻¹ • ((B.card : ℝ) • (mean v A - mean v B)) := by
      rw [smul_smul]
    _ = (B.card : ℝ)⁻¹ • ∑ i ∈ B \ A, (mean v A - v i) := by
      rw [hscaled]

private lemma norm_nested_mean_sub_le (v : ι → E) (A B : Finset ι)
    (hAB : A ⊆ B) (hA : A.Nonempty) (D : ℝ) (_hD0 : 0 ≤ D)
    (hpoint : ∀ i ∈ B \ A, ‖mean v A - v i‖ ≤ D) :
    ‖mean v A - mean v B‖ ≤
      (((B \ A).card : ℝ) / (B.card : ℝ)) * D := by
  have hinv : 0 ≤ (B.card : ℝ)⁻¹ := by positivity
  calc
    ‖mean v A - mean v B‖ =
        ‖∑ i ∈ B \ A, (B.card : ℝ)⁻¹ • (mean v A - v i)‖ := by
      rw [nested_mean_sub v A B hAB hA, Finset.smul_sum]
    _ ≤ ∑ i ∈ B \ A, ‖(B.card : ℝ)⁻¹ • (mean v A - v i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ B \ A, (B.card : ℝ)⁻¹ * D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
      exact mul_le_mul_of_nonneg_left (hpoint i hi) hinv
    _ = (((B \ A).card : ℝ) / (B.card : ℝ)) * D := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ring

end NestedMeanAlgebra


private abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℝ

private def prefixSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : Finset (Fin (n + 1)) := (Finset.Iic k).image σ

private lemma prefixSet_nonempty {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (prefixSet σ k).Nonempty := by
  change ((Finset.Iic k).image σ).Nonempty
  exact ⟨σ k, Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr le_rfl)⟩

private lemma prefixSet_mono {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) {j k : Fin (n + 1)} (hjk : j ≤ k) :
    prefixSet σ j ⊆ prefixSet σ k := by
  intro i hi
  change i ∈ (Finset.Iic k).image σ
  change i ∈ (Finset.Iic j).image σ at hi
  rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
  exact Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr
    ((Finset.mem_Iic.mp ha).trans hjk))

private lemma ratio_nonneg (n : ℕ) : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
  positivity

private lemma nested_card_ratio_le {n : ℕ}
    (A B : Finset (Fin (n + 1))) (hAB : A ⊆ B) (hA : A.Nonempty) :
    ((B \ A).card : ℝ) / (B.card : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
  have hB : B.Nonempty := hA.mono hAB
  have hBpos : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hAone : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hBmax : (B.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show B.card ≤ n + 1 by simpa using Finset.card_le_univ B)
  have hsplit : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
  have hprod : (n : ℝ) + 1 ≤ (A.card : ℝ) * ((n : ℝ) + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAone)
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply (div_le_div_iff₀ hBpos (show 0 < (n : ℝ) + 1 by positivity)).2
  nlinarith

private lemma affine_evaluation {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (StdSimplex ℝ I) E) (x : StdSimplex ℝ I) :
    F x = ∑ i : I, x.weights i • F (StdSimplex.single (R := ℝ) i) := by
  have hF : F = StdSimplex.affineMapMk (R := ℝ)
      (fun i => F (StdSimplex.single (R := ℝ) i)) := by
    apply StdSimplex.affineMap_ext (R := ℝ)
    intro i
    simp only [StdSimplex.affineMapMk_single]
  calc
    F x = StdSimplex.affineMapMk (R := ℝ)
        (fun i => F (StdSimplex.single (R := ℝ) i)) x := DFunLike.congr_fun hF x
    _ = _ := StdSimplex.affineMapMk_apply_eq_sum_of_fintype _ x

private lemma affine_subBarycenter {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (StdSimplex ℝ I) E)
    (S : Finset I) (hS : S.Nonempty) :
    F (StdSimplex.subBarycenter (K := ℝ) S hS) =
      mean (fun i => F (StdSimplex.single (R := ℝ) i)) S := by
  have hF : F = StdSimplex.affineMapMk (R := ℝ)
      (fun i => F (StdSimplex.single (R := ℝ) i)) := by
    apply StdSimplex.affineMap_ext (R := ℝ)
    intro i
    simp only [StdSimplex.affineMapMk_single]
  calc
    F (StdSimplex.subBarycenter (K := ℝ) S hS) =
        StdSimplex.affineMapMk (R := ℝ)
          (fun i => F (StdSimplex.single (R := ℝ) i))
          (StdSimplex.subBarycenter (K := ℝ) S hS) := DFunLike.congr_fun hF _
    _ = _ := by
      rw [StdSimplex.affineMapMk_apply, Convexity.iConvexComb_eq_sum,
        StdSimplex.weights_subBarycenter,
        ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]
      simp [Finsupp.sum_single_index, mean, Finset.smul_sum]

private lemma affine_range_subset_convexHull {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (StdSimplex ℝ I) E) :
    Set.range F ⊆ convexHull ℝ
      (Set.range (fun i => F (StdSimplex.single (R := ℝ) i))) := by
  rintro y ⟨x, rfl⟩
  rw [affine_evaluation F x]
  exact (convex_convexHull ℝ _).sum_mem
    (fun i _ => x.weights_nonneg i) x.total_of_fintype
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

private lemma affine_range_bounded {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (StdSimplex ℝ I) E) :
    Bornology.IsBounded (Set.range F) := by
  have hv : Bornology.IsBounded
      (Set.range (fun i => F (StdSimplex.single (R := ℝ) i))) :=
    (Set.finite_range _).isBounded
  exact (isBounded_convexHull.mpr hv).subset (affine_range_subset_convexHull F)

private lemma mean_vertex_dist_le {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (StdSimplex ℝ I) E)
    (S : Finset I) (hS : S.Nonempty) (i : I) :
    ‖mean (fun j => F (StdSimplex.single (R := ℝ) j)) S -
      F (StdSimplex.single (R := ℝ) i)‖ ≤ Metric.diam (Set.range F) := by
  rw [← affine_subBarycenter F S hS, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (affine_range_bounded F)
    ⟨StdSimplex.subBarycenter (K := ℝ) S hS, rfl⟩
    ⟨StdSimplex.single (R := ℝ) i, rfl⟩

private lemma nested_affine_barycenters_dist {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (Delta n) E)
    (A B : Finset (Fin (n + 1))) (hAB : A ⊆ B) (hA : A.Nonempty) :
    dist (mean (fun i => F (StdSimplex.single (R := ℝ) i)) A)
      (mean (fun i => F (StdSimplex.single (R := ℝ) i)) B) ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam (Set.range F) := by
  rw [dist_eq_norm]
  exact (norm_nested_mean_sub_le _ A B hAB hA _ Metric.diam_nonneg
    (fun i _ => mean_vertex_dist_le F A hA i)).trans
      (mul_le_mul_of_nonneg_right (nested_card_ratio_le A B hAB hA) Metric.diam_nonneg)

private lemma prefix_affine_barycenters_dist {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ConvexSpace.AffineMap ℝ (Delta n) E)
    (σ : Equiv.Perm (Fin (n + 1))) (j k : Fin (n + 1)) :
    dist (mean (fun i => F (StdSimplex.single (R := ℝ) i)) (prefixSet σ j))
      (mean (fun i => F (StdSimplex.single (R := ℝ) i)) (prefixSet σ k)) ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam (Set.range F) := by
  rcases le_total j k with hjk | hkj
  · exact nested_affine_barycenters_dist F _ _
      (prefixSet_mono σ hjk) (prefixSet_nonempty σ j)
  · rw [dist_comm]
    exact nested_affine_barycenters_dist F _ _
      (prefixSet_mono σ hkj) (prefixSet_nonempty σ k)

private lemma barycentric_step_diam {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Delta n → Delta n) (hB : Convexity.IsAffineMap ℝ B)
    (σ : Equiv.Perm (Fin (n + 1)))
    (hVertex : ∀ k : Fin (n + 1), B (StdSimplex.single (R := ℝ) k) =
      StdSimplex.subBarycenter (K := ℝ) (prefixSet σ k) (prefixSet_nonempty σ k))
    (F : ConvexSpace.AffineMap ℝ (Delta n) E) :
    Metric.diam (Set.range (fun x : Delta n => F (B x))) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) * Metric.diam (Set.range F) := by
  let FB : ConvexSpace.AffineMap ℝ (Delta n) E := F.comp ⟨B, hB⟩
  have hRange := affine_range_subset_convexHull FB
  apply Metric.diam_le_of_forall_dist_le
    (mul_nonneg (ratio_nonneg n) Metric.diam_nonneg)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨u, ⟨j, rfl⟩, v, ⟨k, rfl⟩, hdist⟩ :=
    convexHull_exists_dist_ge2 (hRange ⟨x, rfl⟩) (hRange ⟨y, rfl⟩)
  apply hdist.trans
  change dist (F (B (StdSimplex.single (R := ℝ) j)))
    (F (B (StdSimplex.single (R := ℝ) k))) ≤ _
  rw [hVertex j, hVertex k, affine_subBarycenter, affine_subBarycenter]
  exact prefix_affine_barycenters_dist F σ j k

private def coordinateAffine (n : ℕ) :
    letI : ConvexSpace ℝ (Coordinates n) := ConvexSpace.ofModule
    ConvexSpace.AffineMap ℝ (Delta n) (Coordinates n) := by
  letI : ConvexSpace ℝ (Coordinates n) := ConvexSpace.ofModule
  exact StdSimplex.affineMapMk (R := ℝ) (fun i => Pi.single i (1 : ℝ))

private lemma coordinateAffine_apply (n : ℕ) (x : Delta n) :
    coordinateAffine n x = (x.weights : Coordinates n) := by
  classical
  letI : ConvexSpace ℝ (Coordinates n) := ConvexSpace.ofModule
  ext j
  simp only [coordinateAffine, StdSimplex.affineMapMk_apply_eq_sum_of_fintype,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
  · simp

private def simplexWord
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n)) (n : ℕ) :
    List (Equiv.Perm (Fin (n + 1))) → C(Delta n, Delta n)
  | [] => ContinuousMap.id (Delta n)
  | σ :: w => (simplexWord β n w).comp (β n σ)

private lemma simplexWord_affine
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n))
    (hβ : ∀ n σ, Convexity.IsAffineMap ℝ (β n σ))
    (n : ℕ) (w : List (Equiv.Perm (Fin (n + 1)))) :
    Convexity.IsAffineMap ℝ (simplexWord β n w) := by
  induction w with
  | nil => exact (ConvexSpace.AffineMap.id (R := ℝ) (Delta n)).isAffineMap
  | cons σ w ih =>
      change Convexity.IsAffineMap ℝ ((simplexWord β n w) ∘ (β n σ))
      exact ih.comp (hβ n σ)

private def wordAffine
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n))
    (hβ : ∀ n σ, Convexity.IsAffineMap ℝ (β n σ))
    (n : ℕ) (w : List (Equiv.Perm (Fin (n + 1)))) :
    ConvexSpace.AffineMap ℝ (Delta n) (Delta n) :=
  ⟨simplexWord β n w, simplexWord_affine β hβ n w⟩

private lemma simplexWord_diam
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n))
    (hβ : ∀ n σ, Convexity.IsAffineMap ℝ (β n σ))
    (hVertex : ∀ n σ k,
      β n σ (StdSimplex.single (R := ℝ) k) =
        StdSimplex.subBarycenter (K := ℝ) (prefixSet σ k) (prefixSet_nonempty σ k))
    (n : ℕ) (w : List (Equiv.Perm (Fin (n + 1)))) :
    Metric.diam (Set.range (fun x : Delta n =>
      ((simplexWord β n w x).weights : Coordinates n))) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) ^ w.length *
        Metric.diam (Set.range (fun x : Delta n => (x.weights : Coordinates n))) := by
  letI : ConvexSpace ℝ (Coordinates n) := ConvexSpace.ofModule
  induction w with
  | nil =>
      simp only [simplexWord, ContinuousMap.id_apply, List.length_nil, pow_zero, one_mul]
      exact le_rfl
  | cons σ w ih =>
      have hstep := barycentric_step_diam (β n σ) (hβ n σ) σ (hVertex n σ)
        ((coordinateAffine n).comp (wordAffine β hβ n w))
      have hstep' : Metric.diam (Set.range (fun x : Delta n =>
          ((simplexWord β n (σ :: w) x).weights : Coordinates n))) ≤
          ((n : ℝ) / ((n : ℝ) + 1)) *
            Metric.diam (Set.range (fun x : Delta n =>
              ((simplexWord β n w x).weights : Coordinates n))) := by
        simpa only [ConvexSpace.AffineMap.coe_comp, wordAffine,
          ConvexSpace.AffineMap.coe_mk, Function.comp_apply, Function.comp_def,
          coordinateAffine_apply, simplexWord, ContinuousMap.coe_comp] using hstep
      calc
        _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) *
            Metric.diam (Set.range (fun x : Delta n =>
              ((simplexWord β n w x).weights : Coordinates n))) := hstep'
        _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) *
            (((n : ℝ) / ((n : ℝ) + 1)) ^ w.length *
              Metric.diam (Set.range (fun x : Delta n => (x.weights : Coordinates n)))) :=
          mul_le_mul_of_nonneg_left ih (ratio_nonneg n)
        _ = _ := by rw [List.length_cons, pow_succ]; ring

private lemma simplexWord_zero
    (β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n))
    (hZero : ∀ (σ : Equiv.Perm (Fin 1)) (x : Delta 0), β 0 σ x = x)
    (w : List (Equiv.Perm (Fin 1))) (x : Delta 0) : simplexWord β 0 w x = x := by
  induction w with
  | nil => rfl
  | cons σ w ih =>
      change simplexWord β 0 w (β 0 σ x) = x
      rw [hZero σ x]
      exact ih

end M614ActualBarycentricMesh

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricMesh
open M614ActualBarycentricMesh

/-- The SAME M597 beta family has quantitative mesh decay for every finite word. -/
theorem actual_barycentric_mesh :
let Δ : ℕ → Type := fun n => Convexity.StdSimplex ℝ (Fin (n + 1))
  ∃ β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Δ n, Δ n),
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))),
      Convexity.IsAffineMap ℝ (β n σ)) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : Δ n),
      (β n σ x).weights =
        ∑ k : Fin (n + 1), x.weights k •
          (((Finset.Iic k).image σ).sum (fun v =>
            Finsupp.single v ((((Finset.Iic k).image σ).card : ℝ)⁻¹)))) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)),
      (β n σ (Convexity.StdSimplex.single k)).weights =
        ((Finset.Iic k).image σ).sum (fun v =>
          Finsupp.single v ((((Finset.Iic k).image σ).card : ℝ)⁻¹))) ∧
    (∀ (σ : Equiv.Perm (Fin 1)) (x : Δ 0), β 0 σ x = x) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
        (i : Fin (n + 2)) (x : Δ n),
      (β (n + 1) σ (Convexity.StdSimplex.map i.succAbove x)).weights =
        ∑ k : Fin (n + 1), x.weights k •
          (((Finset.Iic (i.succAbove k)).image σ).sum (fun v =>
            Finsupp.single v ((((Finset.Iic (i.succAbove k)).image σ).card : ℝ)⁻¹)))) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
        (a : Fin (n + 1)) (x : Δ n),
      β (n + 1) (σ * Equiv.swap a.castSucc a.succ)
          (Convexity.StdSimplex.map a.castSucc.succAbove x) =
        β (n + 1) σ (Convexity.StdSimplex.map a.castSucc.succAbove x)) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))),
      ∃ τ : Equiv.Perm (Fin (n + 1)),
        (∀ j : Fin (n + 1),
          (σ (Fin.last (n + 1))).succAbove (τ j) = σ j.castSucc) ∧
        (∀ x : Δ n,
          β (n + 1) σ (Convexity.StdSimplex.map Fin.castSucc x) =
            Convexity.StdSimplex.map (σ (Fin.last (n + 1))).succAbove (β n τ x))) ∧
    ∃ word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) → C(Δ n, Δ n),
      (∀ (n : ℕ) (x : Δ n), word n [] x = x) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
          (w : List (Equiv.Perm (Fin (n + 1)))) (x : Δ n),
        word n (σ :: w) x = word n w (β n σ x)) ∧
      (∀ (n : ℕ) (w : List (Equiv.Perm (Fin (n + 1)))),
        Convexity.IsAffineMap ℝ (word n w)) ∧
      (∀ n : ℕ,
        Topology.IsEmbedding (fun x : Δ n => (x.weights : Fin (n + 1) → ℝ))) ∧
      (∀ n : ℕ,
        Bornology.IsBounded (Set.range
          (fun x : Δ n => (x.weights : Fin (n + 1) → ℝ)))) ∧
      (∀ n : ℕ,
        Metric.diam (Set.range
          (fun x : Δ n => (x.weights : Fin (n + 1) → ℝ))) ≤ 1) ∧
      (∀ (n : ℕ) (w : List (Equiv.Perm (Fin (n + 1)))),
        Metric.diam (Set.range
          (fun x : Δ n => ((word n w x).weights : Fin (n + 1) → ℝ))) ≤
          ((n : ℝ) / ((n : ℝ) + 1)) ^ w.length *
            Metric.diam (Set.range
              (fun x : Δ n => (x.weights : Fin (n + 1) → ℝ)))) ∧
      (∀ (w : List (Equiv.Perm (Fin 1))) (x : Δ 0), word 0 w x = x) := by
  classical
  obtain ⟨β, hAffine, hWeights, hVertexWeights, hZero, hFace, hSwap, hLast⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps.actual_simplex_barycentric_maps
  have hVertex (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
      β n σ (StdSimplex.single (R := ℝ) k) =
        StdSimplex.subBarycenter (K := ℝ) (prefixSet σ k) (prefixSet_nonempty σ k) := by
    apply StdSimplex.ext
    simpa only [StdSimplex.weights_subBarycenter, prefixSet] using hVertexWeights n σ k
  refine ⟨β, hAffine, hWeights, hVertexWeights, hZero, hFace, hSwap, hLast,
    simplexWord β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    rfl
  · intro n σ w x
    rfl
  · exact simplexWord_affine β hAffine
  · intro n
    exact StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  · intro n
    exact StdSimplex.isBounded_range_toFun_comp_weights (Fin (n + 1))
  · intro n
    exact StdSimplex.diam_range_toFun_comp_weights_subset_closedBall (Fin (n + 1))
  · exact simplexWord_diam β hAffine hVertex
  · exact simplexWord_zero β hZero

end KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricMesh
