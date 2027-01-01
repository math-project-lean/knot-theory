import P026TrivialityGramProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The intrinsic embedding determined by finitely many spanning vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

def innerFamilyEmbedding (S : Fin n → E) : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (S i))

@[simp] theorem innerFamilyEmbedding_apply (S : Fin n → E) (v : E) (i : Fin n) :
    innerFamilyEmbedding S v i = inner ℝ (S i) v := rfl

theorem innerFamilyEmbedding_eq_zero (S : Fin n → E)
    (hS : Submodule.span ℝ (range S) = ⊤) {v : E}
    (hv : innerFamilyEmbedding S v = 0) : v = 0 := by
  have hinner (i : Fin n) : inner ℝ (S i) v = 0 := congrArg (fun w => w i) hv
  have hle : Submodule.span ℝ (range S) ≤ (innerSL ℝ v).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    change inner ℝ v (S i) = 0
    rw [real_inner_comm, hinner]
  have hmem : v ∈ (innerSL ℝ v).ker := hle (by rw [hS]; trivial)
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hmem

theorem innerFamilyEmbedding_injective (S : Fin n → E)
    (hS : Submodule.span ℝ (range S) = ⊤) : Injective (innerFamilyEmbedding S) := by
  intro v w h
  apply sub_eq_zero.mp
  apply innerFamilyEmbedding_eq_zero S hS
  rw [map_sub, h, sub_self]

/-- The embedded fibre has its actual intrinsic orthogonal projection in the
one finite-dimensional ambient vector space. -/
def innerFamilyProjection (S : Fin n → E) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (innerFamilyEmbedding S).range.starProjection

theorem innerFamilyProjection_idempotent (S : Fin n → E)
    (w : EuclideanSpace ℝ (Fin n)) :
    innerFamilyProjection S (innerFamilyProjection S w) = innerFamilyProjection S w := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact Submodule.starProjection_apply_mem _ _

theorem innerFamilyProjection_embedding (S : Fin n → E) (v : E) :
    innerFamilyProjection S (innerFamilyEmbedding S v) = innerFamilyEmbedding S v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ⟨v, rfl⟩

theorem innerFamilyProjection_mem_range (S : Fin n → E)
    (w : EuclideanSpace ℝ (Fin n)) :
    innerFamilyProjection S w ∈ (innerFamilyEmbedding S).range :=
  Submodule.starProjection_apply_mem _ _

theorem innerFamilyProjection_fixed_iff (S : Fin n → E)
    (w : EuclideanSpace ℝ (Fin n)) :
    innerFamilyProjection S w = w ↔ ∃ v, innerFamilyEmbedding S v = w :=
  Submodule.starProjection_eq_self_iff

#print axioms innerFamilyEmbedding_injective
#print axioms innerFamilyProjection_idempotent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
