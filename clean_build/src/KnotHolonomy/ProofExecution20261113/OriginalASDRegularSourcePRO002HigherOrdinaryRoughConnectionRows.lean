import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
open Set Function
open scoped BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows

abbrev I := Fin 3 × Fin 4
abbrev C := EuclideanSpace ℝ I
abbrev End := C →L[ℝ] C

def connectionMatrix (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (j : Fin 4) (a : C) : Matrix I I ℝ := fun r s =>
  if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * a (c,j) else 0

/-- The literal original color structure constants give a fixed bilinear
continuous map on the same twelve source coordinates. -/
def connectionAction (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (j : Fin 4) : C →L[ℝ] End :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (connectionMatrix κ j a)
      map_add' := by
        intro a b
        rw [←map_add]
        congr 1
        ext r s
        by_cases h : r.2 = s.2 <;>
          simp [connectionMatrix,h,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro t a
        rw [←map_smul]
        congr 1
        ext r s
        by_cases h : r.2 = s.2
        · simp only [connectionMatrix,h,if_pos,PiLp.smul_apply,smul_eq_mul,
            Matrix.smul_apply,RingHom.id_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
        · simp [connectionMatrix,h] }

theorem connectionAction_value (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (j : Fin 4) (a : C) :
    connectionAction κ j a = Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (connectionMatrix κ j a) := rfl

def covariantMatrix (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (A : Fin 3 → Fin 4 → ℝ)
    (j : Fin 4) : Matrix I I ℝ := fun r s =>
  (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * A c j else 0) -
    (if r.1 = s.1 then Γ j r.2 s.2 else 0)

/-- The actual rough covariant coefficient is the same smooth-reference
coefficient plus the literal zero-order connection read; the Christoffel
coefficient and all twelve color/direction slots stay fixed. -/
theorem same_rough_covariant_rows_equal_the_same_reference_plus_literal_connection
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (A0 : Fin 3 → Fin 4 → ℝ)
    (t : ℝ) (a : C) (j : Fin 4) :
    Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ (fun c i => A0 c i + t * a (c,i)) j) =
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ A0 j) + t • connectionAction κ j a := by
  have hm : covariantMatrix κ Γ (fun c i => A0 c i + t * a (c,i)) j =
      covariantMatrix κ Γ A0 j + t • connectionMatrix κ j a := by
    ext r s
    have hScale : (∑ c : Fin 3, κ r.1 c s.1 * (t * a (c,j))) =
        t * ∑ c : Fin 3, κ r.1 c s.1 * a (c,j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    by_cases h : r.2 = s.2
    · simp only [covariantMatrix,connectionMatrix,h,if_pos,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,hScale]
      ring
    · simp [covariantMatrix,connectionMatrix,h]
  rw [hm,map_add,map_smul,connectionAction_value]

/-- The exact lower row difference is the finite sum of the same physical
principal matrices acting on that fixed bilinear connection product. This is
an algebraic identity and imposes no smoothness on the actual perturbation. -/
theorem same_rough_lower_rows_equal_the_same_reference_plus_literal_zero_order_product
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (A0 : Fin 3 → Fin 4 → ℝ)
    (Aprincipal : Fin 4 → End) (weightDerivative : Fin 4 → ℝ)
    (t : ℝ) (a : C) :
    (∑ j : Fin 4, (Aprincipal j).comp
      (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ (fun c i => A0 c i + t * a (c,i)) j) +
        weightDerivative j • ContinuousLinearMap.id ℝ C)) =
      (∑ j : Fin 4, (Aprincipal j).comp
        (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ A0 j) +
          weightDerivative j • ContinuousLinearMap.id ℝ C)) +
      t • (∑ j : Fin 4, (Aprincipal j).comp (connectionAction κ j a)) := by
  have hj (j : Fin 4) : (Aprincipal j).comp
      (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ (fun c i => A0 c i + t * a (c,i)) j) +
        weightDerivative j • ContinuousLinearMap.id ℝ C) =
      (Aprincipal j).comp
        (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ A0 j) +
          weightDerivative j • ContinuousLinearMap.id ℝ C) +
        t • (Aprincipal j).comp (connectionAction κ j a) := by
    rw [same_rough_covariant_rows_equal_the_same_reference_plus_literal_connection]
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,map_add,map_smul]
    abel
  calc
    _ = ∑ j : Fin 4, ((Aprincipal j).comp
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ Γ A0 j) +
            weightDerivative j • ContinuousLinearMap.id ℝ C) +
          t • (Aprincipal j).comp (connectionAction κ j a)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hj j
    _ = _ := by rw [Finset.sum_add_distrib,Finset.smul_sum]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
