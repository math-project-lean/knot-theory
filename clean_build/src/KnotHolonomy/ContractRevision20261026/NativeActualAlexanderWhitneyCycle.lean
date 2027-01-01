import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import Mathlib.Tactic.Abel

/-!
The original degree (2,4) Alexander--Whitney cap, with actual singular
faces and the original differential.  This module constructs the missing
cycle property, not Poincare duality, an intersection form, or an Euler
comparison.  The original capTwoFour is never replaced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial BigOperators Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

namespace KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Restrict an original singular simplex along its literal vertex map. -/
def originalVertexFace {n m : ℕ} (v : Fin (m + 1) → Fin (n + 1))
    (σ : integralSingularSimplex n X) : integralSingularSimplex m X :=
  (integralSingularSimplexEquiv m X).symm
    ((integralSingularSimplexEquiv n X σ).comp
      ⟨Convexity.StdSimplex.map v, Convexity.StdSimplex.continuous_map ℝ v⟩)

theorem originalVertexFace_apply {n m : ℕ} (v : Fin (m + 1) → Fin (n + 1))
    (σ : integralSingularSimplex n X) (t : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    integralSingularSimplexEquiv m X (originalVertexFace v σ) t =
      integralSingularSimplexEquiv n X σ (Convexity.StdSimplex.map v t) := by
  simp only [originalVertexFace, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rfl

theorem originalVertexFace_comp {n m k : ℕ}
    (v : Fin (m + 1) → Fin (n + 1)) (w : Fin (k + 1) → Fin (m + 1))
    (σ : integralSingularSimplex n X) :
    originalVertexFace w (originalVertexFace v σ) = originalVertexFace (v ∘ w) σ := by
  apply (integralSingularSimplexEquiv k X).injective
  apply ContinuousMap.ext
  intro t
  simp only [originalVertexFace_apply, Convexity.StdSimplex.map_comp]

theorem originalDelta_eq_vertexFace {n : ℕ} (i : Fin (n + 2))
    (σ : integralSingularSimplex (n + 1) X) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i σ = originalVertexFace i.succAbove σ := by
  apply (integralSingularSimplexEquiv n X).injective
  apply ContinuousMap.ext
  intro t
  rw [originalVertexFace_apply]
  exact TopCat.toSSetObjEquiv_δ_apply σ i t

theorem originalVertexFace_delta {n m : ℕ}
    (v : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 2))
    (σ : integralSingularSimplex (n + 1) X) :
    originalVertexFace v ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      originalVertexFace (i.succAbove ∘ v) σ := by
  rw [originalDelta_eq_vertexFace, originalVertexFace_comp]

theorem originalDelta_vertexFace {n m : ℕ}
    (v : Fin (m + 2) → Fin (n + 1)) (i : Fin (m + 2))
    (σ : integralSingularSimplex n X) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (originalVertexFace v σ) =
      originalVertexFace (v ∘ i.succAbove) σ := by
  rw [originalDelta_eq_vertexFace, originalVertexFace_comp]

theorem originalFaceTwoOfFour_front (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour false σ = originalVertexFace ![0, 1, 2] σ := by
  have hv : (fun i : Fin 3 =>
      if false then (⟨i.val + 2, by omega⟩ : Fin 5) else ⟨i.val, by omega⟩) =
        ![0, 1, 2] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ) hv

theorem originalFaceTwoOfFour_back (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour true σ = originalVertexFace ![2, 3, 4] σ := by
  have hv : (fun i : Fin 3 =>
      if true then (⟨i.val + 2, by omega⟩ : Fin 5) else ⟨i.val, by omega⟩) =
        ![2, 3, 4] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ) hv

/-- The accompanying actual degree (2,3) cap, needed only to express the
boundary of the pinned original degree (2,4) cap. -/
def originalCapTwoThree (φ : Cochain 2 X) : Chain 3 X →ₗ[ℤ] Chain 1 X :=
  (integralSingularChainBasis 3 X).constr ℕ (fun σ =>
    φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) •
      integralSimplexChain 1 (originalVertexFace ![2, 3] σ))

theorem originalCapTwoThree_simplex (φ : Cochain 2 X)
    (σ : integralSingularSimplex 3 X) :
    originalCapTwoThree φ (integralSimplexChain 3 σ) =
      φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) •
        integralSimplexChain 1 (originalVertexFace ![2, 3] σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 3 X).constr_basis ℕ _ σ

theorem originalCapTwoFour_simplex (φ : Cochain 2 X)
    (σ : integralSingularSimplex 4 X) :
    capTwoFour X φ (integralSimplexChain 4 σ) =
      φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) •
        integralSimplexChain 2 (originalVertexFace ![2, 3, 4] σ) := by
  rw [← integralSingularChainBasis_apply]
  change (integralSingularChainBasis 4 X).constr ℕ _
    (integralSingularChainBasis 4 X σ) = _
  rw [Basis.constr_basis, originalFaceTwoOfFour_front, originalFaceTwoOfFour_back]


/-- Exact original degree (2,4) cap boundary on each original four-simplex.
The cocycle equation on its literal front three-face gives the edge34
coefficient, with the original alternating-boundary signs. -/
theorem originalCapTwoFour_boundary_on_simplex (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0)
    (σ : integralSingularSimplex 4 X) :
    (integralSingularChains X).d 2 1 (capTwoFour X φ (integralSimplexChain 4 σ)) =
      originalCapTwoThree φ ((integralSingularChains X).d 4 3 (integralSimplexChain 4 σ)) := by
  have hf0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 1, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf3 : (TopCat.toSSet.obj (TopCat.of X)).δ 3
      (originalVertexFace ![0, 1, 2, 3] σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![2, 3, 4] σ) = originalVertexFace ![3, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![2, 3, 4] σ) = originalVertexFace ![2, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![2, 3, 4] σ) = originalVertexFace ![2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA0 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB0 : originalVertexFace ![2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA1 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![0, 2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB1 : originalVertexFace ![2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA2 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![0, 1, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB2 : originalVertexFace ![2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA3 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB3 : originalVertexFace ![2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![2, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA4 : originalVertexFace ![0, 1, 2]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![0, 1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB4 : originalVertexFace ![2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hcoeff :
      φ (integralSimplexChain 2 (originalVertexFace ![1, 2, 3] σ)) -
        φ (integralSimplexChain 2 (originalVertexFace ![0, 2, 3] σ)) +
        φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 3] σ)) =
      φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) := by
    have h3 := hφ (integralSimplexChain 3 (originalVertexFace ![0, 1, 2, 3] σ))
    simp [integralSimplexChain_boundary, Fin.sum_univ_succ, hf0, hf1, hf2, hf3] at h3
    linarith
  rw [originalCapTwoFour_simplex, map_zsmul, integralSimplexChain_boundary_two,
    hb0, hb1, hb2, integralSimplexChain_boundary]
  simp [Fin.sum_univ_succ, originalCapTwoThree_simplex,
    hA0, hA1, hA2, hA3, hA4, hB0, hB1, hB2, hB3, hB4, ← hcoeff,
    zsmul_add, zsmul_sub, add_zsmul, sub_zsmul]
  <;> abel

/-- The same boundary identity on EVERY actual original four-chain,
obtained by the original singular-simplex basis. -/
theorem originalCapTwoFour_boundary_of_cocycle (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0)
    (z : Chain 4 X) :
    (integralSingularChains X).d 2 1 (capTwoFour X φ z) =
      originalCapTwoThree φ ((integralSingularChains X).d 4 3 z) := by
  have hm : ((integralSingularChains X).d 2 1).hom.comp (capTwoFour X φ) =
      (originalCapTwoThree φ).comp ((integralSingularChains X).d 4 3).hom := by
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    exact originalCapTwoFour_boundary_on_simplex φ hφ σ
  exact congrArg (fun f : Chain 4 X →ₗ[ℤ] Chain 1 X => f z) hm

/-- Restricting an actual simplex preserves its actual carrier. -/
theorem originalVertexFace_supported (A : Set X) {n m : ℕ}
    (v : Fin (m + 1) → Fin (n + 1)) (σ : integralSingularSimplex n X)
    (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    SupportedIn m A (integralSimplexChain m (originalVertexFace v σ)) := by
  change integralSimplexChain m (originalVertexFace v σ) ∈
    LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f m).hom
  rw [← integralSingularChainsIn_eq_range]
  apply Submodule.subset_span
  refine ⟨originalVertexFace v σ, ?_, rfl⟩
  rintro p ⟨t, rfl⟩
  rw [originalVertexFace_apply]
  exact hσ ⟨_, rfl⟩

/-- A relative cochain kills the actual degree (2,3) cap of every chain
carried by the actual relative subspace. No support hypothesis is replaced. -/
theorem originalCapTwoThree_vanishes_on_subspace (A : Set X) (φ : Cochain 2 X)
    (hφ : RelativeCochain 2 A φ) (c : Chain 3 X) (hc : SupportedIn 3 A c) :
    originalCapTwoThree φ c = 0 := by
  have hle : integralSingularChainsIn 3 A ≤ LinearMap.ker (originalCapTwoThree φ) := by
    apply Submodule.span_le.mpr
    rintro q ⟨σ, hσ, rfl⟩
    change originalCapTwoThree φ (integralSimplexChain 3 σ) = 0
    rw [originalCapTwoThree_simplex,
      hφ _ (originalVertexFace_supported A ![0, 1, 2] σ hσ), zero_smul]
  apply hle
  rw [integralSingularChainsIn_eq_range]
  exact hc

/-- The literal original degree (2,4) cap of an actual relative four-cycle
by an actual relative two-cocycle is an actual absolute two-cycle. -/
theorem originalCapTwoFour_cycle_of_relative (A : Set X) (z : Chain 4 X)
    (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z))
    (φ : Cochain 2 X) (hφ : RelativeCocycleTwo A φ) :
    (integralSingularChains X).d 2 1 (capTwoFour X φ z) = 0 := by
  rw [originalCapTwoFour_boundary_of_cocycle φ hφ.2]
  exact originalCapTwoThree_vanishes_on_subspace A φ hφ.1 _ hz

open Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Supplies precisely the first original PoincareDualityCondition conjunct
from the original ambient fundamental-cycle data. Its surjectivity and
kernel/coboundary conjuncts are not asserted. -/
theorem originalAmbientFundamental_cap_cycle {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ) :
    (integralSingularChains (GlobalBlowup d)).d 2 1 (capTwoFour (GlobalBlowup d) φ z) = 0 :=
  originalCapTwoFour_cycle_of_relative _ z hz.1 φ hφ

/-- The original cap therefore represents an actual class in the original
integral H2, using the original cycles-mod-boundaries equivalence. -/
theorem originalAmbientFundamental_cap_class_exists {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ) :
    ∃ h : integralSingularHomology 2 (GlobalBlowup d),
      RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) h := by
  let c := capTwoFour (GlobalBlowup d) φ z
  have hc : (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 :=
    originalAmbientFundamental_cap_cycle d z hz φ hφ
  refine ⟨(integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).symm
    (Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles 1 (GlobalBlowup d))), hc, ?_⟩
  exact (integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).apply_symm_apply _


/-- The actual front-one/back-three cap produces the explicit bounding
three-chain for a relative coboundary under the original degree (2,4) cap. -/
def originalCapOneFour (ψ : Cochain 1 X) : Chain 4 X →ₗ[ℤ] Chain 3 X :=
  (integralSingularChainBasis 4 X).constr ℕ (fun σ =>
    ψ (integralSimplexChain 1 (originalVertexFace ![0, 1] σ)) •
      integralSimplexChain 3 (originalVertexFace ![1, 2, 3, 4] σ))

def originalCapOneThree (ψ : Cochain 1 X) : Chain 3 X →ₗ[ℤ] Chain 2 X :=
  (integralSingularChainBasis 3 X).constr ℕ (fun σ =>
    ψ (integralSimplexChain 1 (originalVertexFace ![0, 1] σ)) •
      integralSimplexChain 2 (originalVertexFace ![1, 2, 3] σ))

theorem originalCapOneFour_simplex (ψ : Cochain 1 X)
    (σ : integralSingularSimplex 4 X) :
    originalCapOneFour ψ (integralSimplexChain 4 σ) =
      ψ (integralSimplexChain 1 (originalVertexFace ![0, 1] σ)) •
        integralSimplexChain 3 (originalVertexFace ![1, 2, 3, 4] σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 4 X).constr_basis ℕ _ σ

theorem originalCapOneThree_simplex (ψ : Cochain 1 X)
    (σ : integralSingularSimplex 3 X) :
    originalCapOneThree ψ (integralSimplexChain 3 σ) =
      ψ (integralSimplexChain 1 (originalVertexFace ![0, 1] σ)) •
        integralSimplexChain 2 (originalVertexFace ![1, 2, 3] σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 3 X).constr_basis ℕ _ σ

/-- The exact coboundary-cap identity on the same original four-simplex,
with all boundary signs retained. -/
theorem originalCapTwoFour_coboundary_on_simplex (φ : Cochain 2 X) (ψ : Cochain 1 X)
    (hφ : ∀ c : Chain 2 X, φ c = ψ ((integralSingularChains X).d 2 1 c))
    (σ : integralSingularSimplex 4 X) :
    capTwoFour X φ (integralSimplexChain 4 σ) =
      (integralSingularChains X).d 3 2 (originalCapOneFour ψ (integralSimplexChain 4 σ)) +
        originalCapOneThree ψ ((integralSingularChains X).d 4 3 (integralSimplexChain 4 σ)) := by
  have hf0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![0, 1, 2] σ) = originalVertexFace ![1, 2] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![0, 1, 2] σ) = originalVertexFace ![0, 2] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hf2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![0, 1, 2] σ) = originalVertexFace ![0, 1] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      (originalVertexFace ![1, 2, 3, 4] σ) = originalVertexFace ![2, 3, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      (originalVertexFace ![1, 2, 3, 4] σ) = originalVertexFace ![1, 3, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb2 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      (originalVertexFace ![1, 2, 3, 4] σ) = originalVertexFace ![1, 2, 4] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hb3 : (TopCat.toSSet.obj (TopCat.of X)).δ 3
      (originalVertexFace ![1, 2, 3, 4] σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalDelta_vertexFace]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA0 : originalVertexFace ![0, 1]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![1, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB0 : originalVertexFace ![1, 2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) = originalVertexFace ![2, 3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA1 : originalVertexFace ![0, 1]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![0, 2] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB1 : originalVertexFace ![1, 2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) = originalVertexFace ![2, 3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA2 : originalVertexFace ![0, 1]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![0, 1] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB2 : originalVertexFace ![1, 2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) = originalVertexFace ![1, 3, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA3 : originalVertexFace ![0, 1]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![0, 1] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB3 : originalVertexFace ![1, 2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = originalVertexFace ![1, 2, 4] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hA4 : originalVertexFace ![0, 1]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![0, 1] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 2 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hB4 : originalVertexFace ![1, 2, 3]
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ) = originalVertexFace ![1, 2, 3] σ := by
    rw [originalVertexFace_delta]
    exact congrArg (fun v : Fin 3 → Fin 5 => originalVertexFace v σ)
      (by funext j; fin_cases j <;> rfl)
  have hcoeff : φ (integralSimplexChain 2 (originalVertexFace ![0, 1, 2] σ)) =
      ψ (integralSimplexChain 1 (originalVertexFace ![1, 2] σ)) -
        ψ (integralSimplexChain 1 (originalVertexFace ![0, 2] σ)) +
        ψ (integralSimplexChain 1 (originalVertexFace ![0, 1] σ)) := by
    rw [hφ, integralSimplexChain_boundary_two, hf0, hf1, hf2, map_add, map_sub]
  rw [originalCapTwoFour_simplex, originalCapOneFour_simplex, map_zsmul,
    integralSimplexChain_boundary 2 (originalVertexFace ![1, 2, 3, 4] σ),
    integralSimplexChain_boundary 3 σ]
  simp [Fin.sum_univ_succ, originalCapOneThree_simplex, hb0, hb1, hb2, hb3,
    hA0, hA1, hA2, hA3, hA4, hB0, hB1, hB2, hB3, hB4, hcoeff,
    zsmul_add, zsmul_sub, add_zsmul, sub_zsmul]
  <;> abel

/-- The actual original cap of a coboundary is an explicit original
boundary plus the explicit cap of the original chain boundary. -/
theorem originalCapTwoFour_coboundary (φ : Cochain 2 X) (ψ : Cochain 1 X)
    (hφ : ∀ c : Chain 2 X, φ c = ψ ((integralSingularChains X).d 2 1 c))
    (z : Chain 4 X) :
    capTwoFour X φ z = (integralSingularChains X).d 3 2 (originalCapOneFour ψ z) +
      originalCapOneThree ψ ((integralSingularChains X).d 4 3 z) := by
  have hm : capTwoFour X φ =
      ((integralSingularChains X).d 3 2).hom.comp (originalCapOneFour ψ) +
        (originalCapOneThree ψ).comp ((integralSingularChains X).d 4 3).hom := by
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    exact originalCapTwoFour_coboundary_on_simplex φ ψ hφ σ
  exact congrArg (fun f : Chain 4 X →ₗ[ℤ] Chain 2 X => f z) hm

theorem originalCapOneThree_vanishes_on_subspace (A : Set X) (ψ : Cochain 1 X)
    (hψ : RelativeCochain 1 A ψ) (c : Chain 3 X) (hc : SupportedIn 3 A c) :
    originalCapOneThree ψ c = 0 := by
  have hle : integralSingularChainsIn 3 A ≤ LinearMap.ker (originalCapOneThree ψ) := by
    apply Submodule.span_le.mpr
    rintro q ⟨σ, hσ, rfl⟩
    change originalCapOneThree ψ (integralSimplexChain 3 σ) = 0
    rw [originalCapOneThree_simplex,
      hψ _ (originalVertexFace_supported A ![0, 1] σ hσ), zero_smul]
  apply hle
  rw [integralSingularChainsIn_eq_range]
  exact hc

private theorem originalThreeChain_d_squared (b : Chain 3 X) :
    (integralSingularChains X).d 2 1 ((integralSingularChains X).d 3 2 b) = 0 := by
  exact congrArg
    (fun k : (integralSingularChains X).X 3 ⟶ (integralSingularChains X).X 1 => k b)
    ((integralSingularChains X).d_comp_d 3 2 1)

/-- A literal original boundary has zero class in the SAME original H2. -/
theorem originalRepresentsH2_of_actual_boundary (c : Chain 2 X) (b : Chain 3 X)
    (hb : (integralSingularChains X).d 3 2 b = c) : RepresentsH2 c 0 := by
  have hc : (integralSingularChains X).d 2 1 c = 0 := by
    rw [← hb]
    exact originalThreeChain_d_squared b
  refine ⟨hc, ?_⟩
  rw [map_zero]
  symm
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨b, ?_⟩
  apply Subtype.ext
  exact hb

/-- Relative coboundaries are original relative cocycles; the actual
boundary map preserves the original carrier and squares to zero. -/
theorem originalRelativeCocycleTwo_of_coboundary (A : Set X)
    (φ : Cochain 2 X) (ψ : Cochain 1 X) (hψ : RelativeCochain 1 A ψ)
    (hφ : ∀ c : Chain 2 X, φ c = ψ ((integralSingularChains X).d 2 1 c)) :
    RelativeCocycleTwo A φ := by
  constructor
  · intro c hc
    rw [hφ]
    apply hψ
    change (integralSingularChains X).d 2 1 c ∈
      LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f 1).hom
    rw [← integralSingularChainsIn_eq_range]
    apply integralSingularChainsIn_boundary 1 A
    rw [integralSingularChainsIn_eq_range]
    exact hc
  · intro b
    rw [hφ, originalThreeChain_d_squared, map_zero]

/-- An actual relative coboundary caps to an actual original boundary.
The witness is the literal front-one/back-three cap, not an assumed
Poincare-duality kernel theorem. -/
theorem originalCapTwoFour_represents_zero_of_coboundary (A : Set X)
    (z : Chain 4 X) (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z))
    (φ : Cochain 2 X) (ψ : Cochain 1 X) (hψ : RelativeCochain 1 A ψ)
    (hφ : ∀ c : Chain 2 X, φ c = ψ ((integralSingularChains X).d 2 1 c)) :
    RepresentsH2 (capTwoFour X φ z) 0 := by
  have hcap := originalCapTwoFour_coboundary φ ψ hφ z
  rw [originalCapOneThree_vanishes_on_subspace A ψ hψ _ hz, add_zero] at hcap
  exact originalRepresentsH2_of_actual_boundary _ (originalCapOneFour ψ z) hcap.symm

/-- Supplies the coboundary-to-zero direction of the original third
PoincareDualityCondition conjunct for the original ambient fundamental
chain. The reverse implication and surjectivity remain open. -/
theorem originalAmbientFundamental_coboundary_cap_zero {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : ∃ ψ : Cochain 1 (GlobalBlowup d),
      RelativeCochain 1 ((𝓡∂ 4).boundary (GlobalBlowup d)) ψ ∧
      ∀ c : Chain 2 (GlobalBlowup d),
        φ c = ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c)) :
    RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) 0 := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  exact originalCapTwoFour_represents_zero_of_coboundary _ z hz.1 φ ψ hψ hφ

end KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
