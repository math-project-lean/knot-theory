import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
import KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation
universe u

open private cochain_ext fromWeights fromWeights_unit simplex_boundary_two triangle_cocycle
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCupCyclePairing

private theorem simplex_boundary_one (X : Type u) [TopologicalSpace X]
    (sigma : (actualSingularSet X) _⦋1⦌) :
    ((actualChains X).d 1 0).hom (simplexChain X sigma) =
      simplexChain X ((actualSingularSet X).δ (0 : Fin 2) sigma) -
        simplexChain X ((actualSingularSet X).δ (1 : Fin 2) sigma) := by
  let S := actualSingularSet X
  have hd :
      S.ιChainComplex (R := rationalCoefficient.{u}) sigma ≫
          (S.chainComplex rationalCoefficient.{u}).d 1 0 =
        ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
          S.ιChainComplex (R := rationalCoefficient.{u}) (S.δ i sigma) := by
    exact S.ιChainComplex_d (R := rationalCoefficient.{u}) (n := 0) sigma
  rw [Fin.sum_univ_two] at hd
  have hd' :
      S.ιChainComplex (R := rationalCoefficient.{u}) sigma ≫
          (S.chainComplex rationalCoefficient.{u}).d 1 0 =
        S.ιChainComplex (R := rationalCoefficient.{u}) (S.δ (0 : Fin 2) sigma) -
          S.ιChainComplex (R := rationalCoefficient.{u}) (S.δ (1 : Fin 2) sigma) := by
    simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,
      neg_smul,sub_eq_add_neg] using! hd
  have h := congrArg
    (fun f : rationalCoefficient.{u} ⟶ (S.chainComplex rationalCoefficient.{u}).X 0 =>
      f.hom (ULift.up (1 : ℚ))) hd'
  change ((actualChains X).d 1 0).hom (simplexChain X sigma) =
    simplexChain X ((actualSingularSet X).δ (0 : Fin 2) sigma) -
      simplexChain X ((actualSingularSet X).δ (1 : Fin 2) sigma) at h
  exact h

private theorem coboundary_simplex (X : Type u) [TopologicalSpace X]
    (gamma : Cochain X 0) (sigma : (actualSingularSet X) _⦋1⦌) :
    (gamma.comp ((actualChains X).d 1 0).hom) (simplexChain X sigma) =
      gamma (simplexChain X ((actualSingularSet X).δ (0 : Fin 2) sigma)) -
        gamma (simplexChain X ((actualSingularSet X).δ (1 : Fin 2) sigma)) := by
  simp only [LinearMap.comp_apply,simplex_boundary_one,map_sub]

private theorem triangle_vertices (X : Type u) [TopologicalSpace X]
    (sigma : (actualSingularSet X) _⦋2⦌) :
    ((actualSingularSet X).δ (0 : Fin 2) ((actualSingularSet X).δ (0 : Fin 3) sigma) =
      (actualSingularSet X).δ (0 : Fin 2) ((actualSingularSet X).δ (1 : Fin 3) sigma)) ∧
    ((actualSingularSet X).δ (1 : Fin 2) ((actualSingularSet X).δ (1 : Fin 3) sigma) =
      (actualSingularSet X).δ (1 : Fin 2) ((actualSingularSet X).δ (2 : Fin 3) sigma)) ∧
    ((actualSingularSet X).δ (1 : Fin 2) ((actualSingularSet X).δ (0 : Fin 3) sigma) =
      (actualSingularSet X).δ (0 : Fin 2) ((actualSingularSet X).δ (2 : Fin 3) sigma)) := by
  have h00 := congrArg
    (fun f : (actualSingularSet X) _⦋2⦌ ⟶ (actualSingularSet X) _⦋0⦌ => f sigma)
    ((actualSingularSet X).δ_comp_δ_self (i := (0 : Fin 2)))
  have h11 := congrArg
    (fun f : (actualSingularSet X) _⦋2⦌ ⟶ (actualSingularSet X) _⦋0⦌ => f sigma)
    ((actualSingularSet X).δ_comp_δ_self (i := (1 : Fin 2)))
  have hm := congrArg
    (fun f : (actualSingularSet X) _⦋2⦌ ⟶ (actualSingularSet X) _⦋0⦌ => f sigma)
    ((actualSingularSet X).δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
  exact ⟨h00,h11,hm.symm⟩

private noncomputable def leftPrimitive (X : Type u) [TopologicalSpace X]
    (gamma : Cochain X 0) (b : Cochain X 1) : Cochain X 1 :=
  fromWeights X 1 (fun edge =>
    gamma (simplexChain X ((actualSingularSet X).δ (1 : Fin 2) edge)) *
      b (simplexChain X edge))

private noncomputable def rightPrimitive (X : Type u) [TopologicalSpace X]
    (a : Cochain X 1) (gamma : Cochain X 0) : Cochain X 1 :=
  fromWeights X 1 (fun edge =>
    a (simplexChain X edge) *
      gamma (simplexChain X ((actualSingularSet X).δ (0 : Fin 2) edge)))

private noncomputable def squarePrimitive (X : Type u) [TopologicalSpace X]
    (a : Cochain X 1) : Cochain X 1 :=
  fromWeights X 1 (fun edge => (a (simplexChain X edge)) ^ 2)

private theorem leftPrimitive_boundary (X : Type u) [TopologicalSpace X]
    (gamma : Cochain X 0) (b : Cochain X 1)
    (hb : b.comp ((actualChains X).d 2 1).hom = 0) :
    (leftPrimitive X gamma b).comp ((actualChains X).d 2 1).hom =
      actualCup11 X (gamma.comp ((actualChains X).d 1 0).hom) b := by
  apply cochain_ext X 2
  intro sigma
  obtain ⟨h00,h11,hm⟩ := triangle_vertices X sigma
  have ht := triangle_cocycle X b hb sigma
  simp only [LinearMap.comp_apply,simplex_boundary_two,simplex_boundary_one,map_add,map_sub,
    leftPrimitive,fromWeights_unit,actualCup11_simplex,coboundary_simplex]
  simp only [h11,hm]
  linear_combination
    gamma (simplexChain X ((actualSingularSet X).δ (1 : Fin 2)
      ((actualSingularSet X).δ (2 : Fin 3) sigma))) * ht

private theorem rightPrimitive_boundary (X : Type u) [TopologicalSpace X]
    (a : Cochain X 1) (ha : a.comp ((actualChains X).d 2 1).hom = 0)
    (gamma : Cochain X 0) :
    (rightPrimitive X a gamma).comp ((actualChains X).d 2 1).hom =
      -(actualCup11 X a (gamma.comp ((actualChains X).d 1 0).hom)) := by
  apply cochain_ext X 2
  intro sigma
  obtain ⟨h00,h11,hm⟩ := triangle_vertices X sigma
  have ht := triangle_cocycle X a ha sigma
  simp only [LinearMap.comp_apply,simplex_boundary_two,simplex_boundary_one,map_add,map_sub,
    rightPrimitive,fromWeights_unit,LinearMap.neg_apply,actualCup11_simplex,coboundary_simplex]
  simp only [h00,hm]
  linear_combination
    gamma (simplexChain X ((actualSingularSet X).δ (0 : Fin 2)
      ((actualSingularSet X).δ (1 : Fin 3) sigma))) * ht

private theorem squarePrimitive_boundary (X : Type u) [TopologicalSpace X]
    (a : Cochain X 1) (ha : a.comp ((actualChains X).d 2 1).hom = 0) :
    (squarePrimitive X a).comp ((actualChains X).d 2 1).hom =
      (-2 : ℚ) • actualCup11 X a a := by
  apply cochain_ext X 2
  intro sigma
  have ht := triangle_cocycle X a ha sigma
  simp only [LinearMap.comp_apply,simplex_boundary_two,map_add,map_sub,
    squarePrimitive,fromWeights_unit,LinearMap.smul_apply,smul_eq_mul,actualCup11_simplex]
  linear_combination
    (a (simplexChain X ((actualSingularSet X).δ (0 : Fin 3) sigma)) +
      a (simplexChain X ((actualSingularSet X).δ (1 : Fin 3) sigma)) +
      a (simplexChain X ((actualSingularSet X).δ (2 : Fin 3) sigma))) * ht

/-- On the actual two-cycles, changing either actual cocycle by an actual C0
coboundary preserves the fixed front-2/back-0 cup value. -/
theorem actualCup11_cycle_coboundary_invariant
    (X : Type u) [TopologicalSpace X] (a b : Cochain X 1)
    (ha : a.comp ((actualChains X).d 2 1).hom = 0)
    (hb : b.comp ((actualChains X).d 2 1).hom = 0)
    (gamma delta : Cochain X 0) (c : (actualChains X).X 2)
    (hc : ((actualChains X).d 2 1).hom c = 0) :
    actualCup11 X (a + gamma.comp ((actualChains X).d 1 0).hom)
      (b + delta.comp ((actualChains X).d 1 0).hom) c = actualCup11 X a b c := by
  have hdd : ((actualChains X).d 1 0).hom.comp ((actualChains X).d 2 1).hom = 0 := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_zero] using
      congrArg (fun f : (actualChains X).X 2 ⟶ (actualChains X).X 0 => f.hom)
        ((actualChains X).d_comp_d 2 1 0)
  have hclosed : (b + delta.comp ((actualChains X).d 1 0).hom).comp
      ((actualChains X).d 2 1).hom = 0 := by
    rw [LinearMap.add_comp,LinearMap.comp_assoc,hdd,hb,LinearMap.comp_zero,add_zero]
  have hleft : actualCup11 X (gamma.comp ((actualChains X).d 1 0).hom)
      (b + delta.comp ((actualChains X).d 1 0).hom) c = 0 := by
    have h := LinearMap.congr_fun
      (leftPrimitive_boundary X gamma (b + delta.comp ((actualChains X).d 1 0).hom) hclosed) c
    change leftPrimitive X gamma (b + delta.comp ((actualChains X).d 1 0).hom)
      (((actualChains X).d 2 1).hom c) =
        actualCup11 X (gamma.comp ((actualChains X).d 1 0).hom)
          (b + delta.comp ((actualChains X).d 1 0).hom) c at h
    rw [hc,map_zero] at h
    exact h.symm
  have hright : actualCup11 X a (delta.comp ((actualChains X).d 1 0).hom) c = 0 := by
    have h := LinearMap.congr_fun (rightPrimitive_boundary X a ha delta) c
    change rightPrimitive X a delta (((actualChains X).d 2 1).hom c) =
      -(actualCup11 X a (delta.comp ((actualChains X).d 1 0).hom) c) at h
    rw [hc,map_zero] at h
    exact neg_eq_zero.mp h.symm
  calc
    actualCup11 X (a + gamma.comp ((actualChains X).d 1 0).hom)
        (b + delta.comp ((actualChains X).d 1 0).hom) c =
      actualCup11 X a (b + delta.comp ((actualChains X).d 1 0).hom) c +
        actualCup11 X (gamma.comp ((actualChains X).d 1 0).hom)
          (b + delta.comp ((actualChains X).d 1 0).hom) c := by
            simpa only [LinearMap.add_apply] using!
              congrArg (fun L : Cochain X 1 →ₗ[ℚ] Cochain X 2 =>
                L (b + delta.comp ((actualChains X).d 1 0).hom) c)
                ((actualCup11 X).map_add a (gamma.comp ((actualChains X).d 1 0).hom))
    _ = actualCup11 X a (b + delta.comp ((actualChains X).d 1 0).hom) c := by
      rw [hleft,add_zero]
    _ = actualCup11 X a b c + actualCup11 X a (delta.comp ((actualChains X).d 1 0).hom) c := by
      simpa only [LinearMap.add_apply] using!
        congrArg (fun L : Cochain X 2 => L c)
          ((actualCup11 X a).map_add b (delta.comp ((actualChains X).d 1 0).hom))
    _ = actualCup11 X a b c := by rw [hright,add_zero]

/-- The actual low-degree cup value on any actual two-cycle is alternating. -/
theorem actualCup11_cycle_diagonal_zero
    (X : Type u) [TopologicalSpace X] (a : Cochain X 1)
    (ha : a.comp ((actualChains X).d 2 1).hom = 0)
    (c : (actualChains X).X 2) (hc : ((actualChains X).d 2 1).hom c = 0) :
    actualCup11 X a a c = 0 := by
  have h := LinearMap.congr_fun (squarePrimitive_boundary X a ha) c
  change squarePrimitive X a (((actualChains X).d 2 1).hom c) =
    (-2 : ℚ) * actualCup11 X a a c at h
  rw [hc,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by decide)

/-- Actual H1-evaluation zero makes the first factor a genuine coboundary, so
its cup value against an actual cocycle vanishes on an actual two-cycle. -/
theorem actualCup11_cycle_zero_of_evaluation_zero
    (X : Type u) [TopologicalSpace X] (a b : Cochain X 1)
    (hb : b.comp ((actualChains X).d 2 1).hom = 0)
    (ell : H1Q X →ₗ[ℚ] ℚ)
    (hrep : a.comp ((actualChains X).iCycles 1).hom =
      ell.comp ((actualChains X).homologyπ 1).hom)
    (hell : ell = 0) (c : (actualChains X).X 2)
    (hc : ((actualChains X).d 2 1).hom c = 0) :
    actualCup11 X a b c = 0 := by
  obtain ⟨gamma,hgamma⟩ := (actual_h1_evaluation_zero_iff_coboundary X ell a hrep).1 hell
  have h := LinearMap.congr_fun (leftPrimitive_boundary X gamma b hb) c
  change leftPrimitive X gamma b (((actualChains X).d 2 1).hom c) =
    actualCup11 X (gamma.comp ((actualChains X).d 1 0).hom) b c at h
  rw [hc,map_zero,hgamma] at h
  exact h.symm

end KnotHolonomy.ProofExecution20261021.Task0304ActualCupCyclePairing
