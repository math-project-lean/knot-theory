import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FunProp

/-! Literal finite-dimensional barycentric affine maps on actual StdSimplex.
This source supplies geometric maps and face identities only. It constructs no
singular chain endomorphism, chain homotopy, shrinking bound or H2 comparison.
Source-only draft; no Lean/import/printer/probe execution. -/
noncomputable section
set_option autoImplicit false
open Convexity Function
open scoped BigOperators Topology

namespace M597PrefixSets

private def vertexPrefix {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.Iic k).image σ

private theorem prefix_nonempty {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (vertexPrefix σ k).Nonempty := by
  change ((Finset.Iic k).image σ).Nonempty
  exact ⟨σ k, Finset.mem_image_of_mem σ (Finset.mem_Iic.mpr le_rfl)⟩

private theorem prefix_card {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (vertexPrefix σ k).card = k.val + 1 := by
  change ((Finset.Iic k).image σ).card = k.val + 1
  exact (Finset.card_image_of_injective (Finset.Iic k) σ.injective).trans
    (Fin.card_Iic k)

private theorem adjacent_swap_image_Iic
    {n : ℕ} (a : Fin n) (j : Fin (n + 1))
    (hj : j ≠ a.castSucc) :
    (Finset.Iic j).image (Equiv.swap a.castSucc a.succ) =
      Finset.Iic j := by
  classical
  have hcut : a.castSucc ≤ j ↔ a.succ ≤ j := by
    constructor
    · intro h
      have hlt : a.castSucc < j :=
        lt_of_le_of_ne h hj.symm
      change a.val + 1 ≤ j.val
      exact Nat.succ_le_iff.mpr
        (show a.val < j.val from hlt)
    · intro h
      exact (Fin.castSucc_le_succ a).trans h
  have hswap :
      ∀ i : Fin (n + 1),
        Equiv.swap a.castSucc a.succ i ≤ j ↔ i ≤ j := by
    intro i
    by_cases hi : i = a.castSucc
    · subst i
      simpa only [Equiv.swap_apply_left] using hcut.symm
    · by_cases hi' : i = a.succ
      · subst i
        simpa only [Equiv.swap_apply_right] using hcut
      · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  ext i
  simp only [Finset.mem_image, Finset.mem_Iic]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (hswap k).2 hk
  · intro hi
    refine ⟨Equiv.swap a.castSucc a.succ i,
      (hswap i).2 hi, ?_⟩
    exact Equiv.swap_apply_self _ _ _

private theorem prefix_domain_adjacent_swap
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (a : Fin n) (j : Fin (n + 1)) (hj : j ≠ a.castSucc) :
    vertexPrefix (σ * Equiv.swap a.castSucc a.succ) j = vertexPrefix σ j := by
  change (Finset.Iic j).image (σ * Equiv.swap a.castSucc a.succ) =
    (Finset.Iic j).image σ
  calc
    (Finset.Iic j).image (σ * Equiv.swap a.castSucc a.succ) =
        (Finset.Iic j).image (σ ∘ Equiv.swap a.castSucc a.succ) := by
          rw [Equiv.Perm.coe_mul]
    _ = ((Finset.Iic j).image (Equiv.swap a.castSucc a.succ)).image σ :=
      (Finset.image_image (s := Finset.Iic j)
        (f := Equiv.swap a.castSucc a.succ) (g := σ)).symm
    _ = (Finset.Iic j).image σ :=
      congrArg (fun s : Finset (Fin (n + 1)) => s.image σ)
        (adjacent_swap_image_Iic a j hj)

end M597PrefixSets
namespace M597StdSimplexAffineAPI

private theorem affineMapMk_weights_generic
    {I J : Type*} (v : I -> StdSimplex Real J) (w : StdSimplex Real I) :
    (StdSimplex.affineMapMk (R := Real) v w).weights =
      w.weights.sum (fun i r => r • (v i).weights) := by
  simp [StdSimplex.affineMapMk_apply, Convexity.iConvexComb,
    Finsupp.sum_mapDomain_index, add_smul]

/-- Any vertex family gives a continuous map between finite actual standard simplices. -/
private theorem affineMapMk_continuous_finite
    {I J : Type*} [Finite I] [Finite J]
    (v : I -> StdSimplex Real J) :
    Continuous (StdSimplex.affineMapMk (R := Real) v) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have hcoord (w : StdSimplex Real I) (j : J) :
      (StdSimplex.affineMapMk (R := Real) v w).weights j =
        ∑ i : I, w.weights i * (v i).weights j := by
    rw [affineMapMk_weights_generic v w,
      Finsupp.sum_fintype _ _ (by simp)]
    simp
  apply (StdSimplex.isEmbedding_toFun_comp_weights Real J).continuous_iff.2
  apply continuous_pi
  intro j
  change Continuous (fun w : StdSimplex Real I =>
    (StdSimplex.affineMapMk (R := Real) v w).weights j)
  simp_rw [hcoord]
  fun_prop

/-- Injective vertex relabeling commutes with the actual finite-set barycenter.
No finiteness of the whole index types is required. -/
private theorem map_subBarycenter_of_injective
    {I J : Type*} [DecidableEq J] (f : I -> J) (hf : Function.Injective f)
    (S : Finset I) (hS : S.Nonempty) :
    StdSimplex.map (R := ℝ) f (StdSimplex.subBarycenter (K := Real) S hS) =
      StdSimplex.subBarycenter (K := Real) (S.image f) (hS.image f) := by
  classical
  apply StdSimplex.ext
  simp only [StdSimplex.weights_map, StdSimplex.weights_subBarycenter,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Finset.card_image_of_injective S hf]
  symm
  exact Finset.sum_image (fun a _ b _ hab => hf hab)

end M597StdSimplexAffineAPI


namespace M597ActualSimplexBarycentric
open M597PrefixSets M597StdSimplexAffineAPI

private abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private def vertex {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : Delta n :=
  StdSimplex.subBarycenter (K := ℝ) (vertexPrefix σ k) (prefix_nonempty σ k)

private def betaAffine (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ConvexSpace.AffineMap ℝ (Delta n) (Delta n) :=
  StdSimplex.affineMapMk (R := ℝ) (vertex σ)

private def beta (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : C(Delta n, Delta n) :=
  ⟨betaAffine n σ, affineMapMk_continuous_finite (vertex σ)⟩

private theorem beta_weights (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    (beta n σ x).weights =
      ∑ k : Fin (n + 1), x.weights k •
        (vertexPrefix σ k).sum (fun v => Finsupp.single v (((vertexPrefix σ k).card : ℝ)⁻¹)) := by
  calc
    (beta n σ x).weights =
        x.weights.sum (fun k r => r • (vertex σ k).weights) :=
      affineMapMk_weights_generic (vertex σ) x
    _ = ∑ k : Fin (n + 1), x.weights k • (vertex σ k).weights :=
      Finsupp.sum_fintype _ _ (by simp)
    _ = _ := rfl

private theorem beta_vertex_weights (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (beta n σ (StdSimplex.single (R := ℝ) k)).weights =
      (vertexPrefix σ k).sum (fun v => Finsupp.single v (((vertexPrefix σ k).card : ℝ)⁻¹)) := by
  calc
    (beta n σ (StdSimplex.single (R := ℝ) k)).weights = (vertex σ k).weights := by
      simpa only [beta, betaAffine, ContinuousMap.coe_mk] using
        congrArg (fun z : Delta n => z.weights)
          (StdSimplex.affineMapMk_single (vertex σ) k)
    _ = _ := rfl

private theorem beta_face_affine {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (i : Fin (n + 2)) :
    (betaAffine (n + 1) σ).comp (StdSimplex.affineMap (R := ℝ) i.succAbove) =
      StdSimplex.affineMapMk (R := ℝ) (fun k => vertex σ (i.succAbove k)) := by
  apply StdSimplex.affineMap_ext (R := ℝ)
  intro k
  change StdSimplex.affineMapMk (R := ℝ) (vertex σ)
      (StdSimplex.map (R := ℝ) i.succAbove (StdSimplex.single (R := ℝ) k)) = _
  simp only [StdSimplex.map_single, StdSimplex.affineMapMk_single]

private theorem beta_face_weights {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (i : Fin (n + 2)) (x : Delta n) :
    (beta (n + 1) σ (StdSimplex.map (R := ℝ) i.succAbove x)).weights =
      ∑ k : Fin (n + 1), x.weights k •
        (vertexPrefix σ (i.succAbove k)).sum (fun v =>
          Finsupp.single v (((vertexPrefix σ (i.succAbove k)).card : ℝ)⁻¹)) := by
  have heq : beta (n + 1) σ (StdSimplex.map (R := ℝ) i.succAbove x) =
      StdSimplex.affineMapMk (R := ℝ) (fun k => vertex σ (i.succAbove k)) x :=
    DFunLike.congr_fun (beta_face_affine σ i) x
  calc
    (beta (n + 1) σ (StdSimplex.map (R := ℝ) i.succAbove x)).weights =
        (StdSimplex.affineMapMk (R := ℝ) (fun k => vertex σ (i.succAbove k)) x).weights :=
      congrArg (fun z : Delta (n + 1) => z.weights) heq
    _ = x.weights.sum (fun k r => r • (vertex σ (i.succAbove k)).weights) :=
      affineMapMk_weights_generic (fun k => vertex σ (i.succAbove k)) x
    _ = ∑ k : Fin (n + 1), x.weights k • (vertex σ (i.succAbove k)).weights :=
      Finsupp.sum_fintype _ _ (by simp)
    _ = _ := rfl

private theorem vertex_adjacent_swap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (a : Fin n) (j : Fin (n + 1)) (hj : j ≠ a.castSucc) :
    vertex (σ * Equiv.swap a.castSucc a.succ) j = vertex σ j := by
  apply StdSimplex.ext
  simp only [vertex, StdSimplex.weights_subBarycenter,
    prefix_domain_adjacent_swap σ a j hj]

private theorem beta_inner_face {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (a : Fin (n + 1)) (x : Delta n) :
    beta (n + 1) (σ * Equiv.swap a.castSucc a.succ)
        (StdSimplex.map (R := ℝ) a.castSucc.succAbove x) =
      beta (n + 1) σ (StdSimplex.map (R := ℝ) a.castSucc.succAbove x) := by
  have heq :
      (betaAffine (n + 1) (σ * Equiv.swap a.castSucc a.succ)).comp
          (StdSimplex.affineMap (R := ℝ) a.castSucc.succAbove) =
        (betaAffine (n + 1) σ).comp (StdSimplex.affineMap (R := ℝ) a.castSucc.succAbove) := by
    apply StdSimplex.affineMap_ext (R := ℝ)
    intro k
    change StdSimplex.affineMapMk (R := ℝ) (vertex (σ * Equiv.swap a.castSucc a.succ))
        (StdSimplex.map (R := ℝ) a.castSucc.succAbove (StdSimplex.single (R := ℝ) k)) =
      StdSimplex.affineMapMk (R := ℝ) (vertex σ)
        (StdSimplex.map (R := ℝ) a.castSucc.succAbove (StdSimplex.single (R := ℝ) k))
    simpa only [StdSimplex.map_single, StdSimplex.affineMapMk_single] using
      vertex_adjacent_swap σ a (a.castSucc.succAbove k) (Fin.succAbove_ne _ _)
  exact DFunLike.congr_fun heq x

/-- The actual permutation restricts to the two actual complements. -/
private def complementPermutation {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) :
    {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} ≃
      {j : Fin (n + 2) // j ≠ σ (Fin.last (n + 1))} :=
  σ.subtypeEquiv (by
    intro j
    constructor
    · intro hj hσ
      exact hj (σ.injective hσ)
    · intro hj h
      exact hj (congrArg σ h))

/-- This internally supplies the lower-dimensional permutation, without a provider. -/
private def lowerPermutation {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm (Fin (n + 1)) :=
  ((finSuccAboveEquiv (Fin.last (n + 1))).trans (complementPermutation σ)).trans
    (finSuccAboveEquiv (σ (Fin.last (n + 1)))).symm

private theorem lowerPermutation_factor {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 1)) :
    (σ (Fin.last (n + 1))).succAbove (lowerPermutation σ j) = σ j.castSucc := by
  rw [← Fin.succAbove_last_apply j]
  change ((finSuccAboveEquiv (σ (Fin.last (n + 1))))
      ((finSuccAboveEquiv (σ (Fin.last (n + 1)))).symm
        (complementPermutation σ ((finSuccAboveEquiv (Fin.last (n + 1))) j)))).val =
    (complementPermutation σ ((finSuccAboveEquiv (Fin.last (n + 1))) j)).val
  exact congrArg Subtype.val
    ((finSuccAboveEquiv (σ (Fin.last (n + 1)))).apply_symm_apply _)

private theorem last_prefix_image {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (j : Fin (n + 1)) :
    (vertexPrefix (lowerPermutation σ) j).image (σ (Fin.last (n + 1))).succAbove =
      vertexPrefix σ j.castSucc := by
  classical
  calc
    (vertexPrefix (lowerPermutation σ) j).image (σ (Fin.last (n + 1))).succAbove =
        (Finset.Iic j).image
          ((σ (Fin.last (n + 1))).succAbove ∘ lowerPermutation σ) := by
      exact Finset.image_image
    _ = (Finset.Iic j).image (σ ∘ Fin.castSucc) := by
      congr 1
      funext k
      exact lowerPermutation_factor σ k
    _ = ((Finset.Iic j).image Fin.castSucc).image σ :=
      (Finset.image_image (s := Finset.Iic j) (f := Fin.castSucc) (g := σ)).symm
    _ = vertexPrefix σ j.castSucc := by
      change ((Finset.Iic j).image Fin.castSucc).image σ =
        (Finset.Iic j.castSucc).image σ
      exact congrArg (fun S : Finset (Fin (n + 2)) => S.image σ)
        (Fin.finsetImage_castSucc_Iic j)

private theorem last_vertex_map {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (j : Fin (n + 1)) :
    StdSimplex.map (R := ℝ) (σ (Fin.last (n + 1))).succAbove (vertex (lowerPermutation σ) j) =
      vertex σ j.castSucc := by
  calc
    StdSimplex.map (R := ℝ) (σ (Fin.last (n + 1))).succAbove (vertex (lowerPermutation σ) j) =
        StdSimplex.subBarycenter (K := ℝ)
          ((vertexPrefix (lowerPermutation σ) j).image (σ (Fin.last (n + 1))).succAbove)
          ((prefix_nonempty (lowerPermutation σ) j).image _) :=
      map_subBarycenter_of_injective _ Fin.succAbove_right_injective _ _
    _ = vertex σ j.castSucc := by
      apply StdSimplex.ext
      simp only [StdSimplex.weights_subBarycenter, last_prefix_image, vertex]

private theorem beta_last_face {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (x : Delta n) :
    beta (n + 1) σ (StdSimplex.map (R := ℝ) Fin.castSucc x) =
      StdSimplex.map (R := ℝ) (σ (Fin.last (n + 1))).succAbove
        (beta n (lowerPermutation σ) x) := by
  have heq : (betaAffine (n + 1) σ).comp (StdSimplex.affineMap (R := ℝ) Fin.castSucc) =
      (StdSimplex.affineMap (R := ℝ) (σ (Fin.last (n + 1))).succAbove).comp
        (betaAffine n (lowerPermutation σ)) := by
    apply StdSimplex.affineMap_ext (R := ℝ)
    intro j
    change StdSimplex.affineMapMk (R := ℝ) (vertex σ)
        (StdSimplex.map (R := ℝ) Fin.castSucc (StdSimplex.single (R := ℝ) j)) =
      StdSimplex.map (R := ℝ) (σ (Fin.last (n + 1))).succAbove
        (StdSimplex.affineMapMk (R := ℝ) (vertex (lowerPermutation σ)) (StdSimplex.single (R := ℝ) j))
    simpa only [StdSimplex.map_single, StdSimplex.affineMapMk_single] using
      (last_vertex_map σ j).symm
  exact DFunLike.congr_fun heq x

end M597ActualSimplexBarycentric

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps
open M597ActualSimplexBarycentric M597PrefixSets

/-- Actual barycentric selfmaps and their literal face identities, before chain construction. -/
theorem actual_simplex_barycentric_maps :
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
            Convexity.StdSimplex.map (σ (Fin.last (n + 1))).succAbove (β n τ x))) := by
  refine ⟨beta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n σ
    exact (betaAffine n σ).isAffineMap
  · intro n σ x
    simpa only [vertexPrefix] using beta_weights n σ x
  · intro n σ k
    simpa only [vertexPrefix] using beta_vertex_weights n σ k
  · intro σ x
    apply StdSimplex.ext
    ext k
    have hk : k = 0 := Fin.eq_zero k
    subst k
    have hleft : (beta 0 σ x).weights 0 = 1 := by
      simpa using (beta 0 σ x).total_of_fintype
    have hright : x.weights 0 = 1 := by
      simpa using x.total_of_fintype
    exact hleft.trans hright.symm
  · intro n σ i x
    simpa only [vertexPrefix] using beta_face_weights σ i x
  · intro n σ a x
    exact beta_inner_face σ a x
  · intro n σ
    exact ⟨lowerPermutation σ, lowerPermutation_factor σ, beta_last_face σ⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps
