import P026TrivialityInnerEmbedding
import Mathlib.Data.Fin.Tuple.Basic

/-! One finite frame block makes the intrinsic projection literally constant
where the auxiliary generating sections have been cut off. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

def firstBlockEmbedding (r n : ℕ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + n)) :=
  ({ toFun := fun v => WithLp.toLp 2 (Fin.append (fun i => v i) (fun _ : Fin n => 0))
     map_add' := by
       intro v w
       ext i
       refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
     map_smul' := by
       intro a v
       ext i
       refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp } :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + n))).toContinuousLinearMap

@[simp] theorem firstBlockEmbedding_left (r n : ℕ)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    firstBlockEmbedding r n v (Fin.castAdd n i) = v i := by
  change Fin.append (fun j => v j) (fun _ : Fin n => (0 : ℝ)) (Fin.castAdd n i) = v i
  exact Fin.append_left _ _ _

@[simp] theorem firstBlockEmbedding_right (r n : ℕ)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    firstBlockEmbedding r n v (Fin.natAdd r i) = 0 := by
  change Fin.append (fun j => v j) (fun _ : Fin n => (0 : ℝ)) (Fin.natAdd r i) = 0
  exact Fin.append_right _ _ _

def fixedFirstBlockProjection (r n : ℕ) :
    EuclideanSpace ℝ (Fin (r + n)) →L[ℝ] EuclideanSpace ℝ (Fin (r + n)) :=
  (firstBlockEmbedding r n).range.starProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r n : ℕ}

def augmentFamily (φ : ℝ) (T : Fin r → E) (S : Fin n → E) : Fin (r + n) → E :=
  Fin.append T (fun i => (1 - φ) • S i)

@[simp] theorem augmentFamily_left (φ : ℝ) (T : Fin r → E) (S : Fin n → E) (i : Fin r) :
    augmentFamily φ T S (Fin.castAdd n i) = T i := Fin.append_left _ _ _

@[simp] theorem augmentFamily_right (φ : ℝ) (T : Fin r → E) (S : Fin n → E) (i : Fin n) :
    augmentFamily φ T S (Fin.natAdd r i) = (1 - φ) • S i := Fin.append_right _ _ _

theorem augmentFamily_spans (φ : ℝ) (T : Fin r → E) (S : Fin n → E)
    (hS : Submodule.span ℝ (range S) = ⊤)
    (hT : φ ≠ 0 → Submodule.span ℝ (range T) = ⊤) :
    Submodule.span ℝ (range (augmentFamily φ T S)) = ⊤ := by
  apply top_unique
  by_cases hφ : φ = 0
  · rw [← hS]
    apply Submodule.span_mono
    rintro v ⟨i, rfl⟩
    exact ⟨Fin.natAdd r i, by simp [hφ]⟩
  · rw [← hT hφ]
    apply Submodule.span_mono
    rintro v ⟨i, rfl⟩
    exact ⟨Fin.castAdd n i, by simp⟩

theorem augmentedEmbedding_at_one (T : Fin r → E) (S : Fin n → E) :
    innerFamilyEmbedding (augmentFamily 1 T S) =
      (firstBlockEmbedding r n).comp (innerFamilyEmbedding T) := by
  ext v i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [innerFamilyEmbedding_apply, augmentFamily_left,
      ContinuousLinearMap.comp_apply, firstBlockEmbedding_left]
  · simp only [innerFamilyEmbedding_apply, augmentFamily_right, sub_self,
      zero_smul, inner_zero_left, ContinuousLinearMap.comp_apply, firstBlockEmbedding_right]

theorem augmentedProjection_at_one (T : Fin r → E) (S : Fin n → E)
    (hT : Surjective (innerFamilyEmbedding T)) :
    innerFamilyProjection (augmentFamily 1 T S) = fixedFirstBlockProjection r n := by
  have hrange : (innerFamilyEmbedding (augmentFamily 1 T S)).range =
      (firstBlockEmbedding r n).range := by
    rw [augmentedEmbedding_at_one]
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨innerFamilyEmbedding T v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨a, ha⟩ := hT v
      refine ⟨a, ?_⟩
      change firstBlockEmbedding r n (innerFamilyEmbedding T a) = firstBlockEmbedding r n v
      rw [ha]
  exact congrArg (fun U : Submodule ℝ (EuclideanSpace ℝ (Fin (r + n))) => U.starProjection) hrange

theorem innerFamilyEmbedding_basis_surjective (b : OrthonormalBasis (Fin r) ℝ E) :
    Surjective (innerFamilyEmbedding b) := by
  letI : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have he : innerFamilyEmbedding b = b.repr.toContinuousLinearMap := by
    ext v i
    exact (b.repr_apply_apply v i).symm
  rw [he]
  exact b.repr.surjective

#print axioms augmentFamily_spans
#print axioms augmentedProjection_at_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
