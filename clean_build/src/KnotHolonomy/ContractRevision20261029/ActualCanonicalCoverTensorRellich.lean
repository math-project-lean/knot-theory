import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverRellich
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The actual scalar Rellich maps reconstruct the entire SAME canonical
cover tensor. Finite algebraic reconstruction preserves compactness and
its a.e. identity, so no tensor compactness premise is supplied. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverRellich

abbrev CoverTensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel
abbrev CoverTensorIndex (p : ℕ) := (Fin p → Fin 4) ×
  Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension

local instance coverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (CoverTensor p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (CoverTensor p) :=
  ContinuousMultilinearMap.normedSpace

def actualCoverTensorCoordinates (p : ℕ) : CoverTensor p →ₗ[ℝ] (CoverTensorIndex p → ℝ) :=
  LinearMap.pi (fun i => (nativeModelScalarTensorProjection
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis i.1 i.2).toLinearMap)

theorem actualCoverTensorCoordinates_injective (p : ℕ) :
    Function.Injective (actualCoverTensorCoordinates p) := by
  intro T U h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  intro index
  apply KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr.injective
  ext out
  exact congrFun h (index,out)

theorem actualCoverTensor_finite_reconstruction (p : ℕ) :
    ∃ A : (CoverTensorIndex p → ℝ) →ₗ[ℝ] CoverTensor p,
      ∀ T : CoverTensor p,
        (∑ i : CoverTensorIndex p, actualCoverTensorCoordinates p T i • A (Pi.single i 1)) = T := by
  classical
  obtain ⟨A,hA⟩ := (actualCoverTensorCoordinates p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (actualCoverTensorCoordinates_injective p))
  refine ⟨A,?_⟩
  intro T
  have hs : (∑ i : CoverTensorIndex p, actualCoverTensorCoordinates p T i • Pi.single i 1) =
      actualCoverTensorCoordinates p T := by
    ext i
    simp [Pi.smul_apply,Pi.single_apply]
  calc
    _ = A (∑ i : CoverTensorIndex p, actualCoverTensorCoordinates p T i • Pi.single i 1) := by
      simp only [map_sum,map_smul]
    _ = T := by
      rw [hs]
      exact DFunLike.congr_fun hA T

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Compact restriction of the whole original covariant jet, including
the axis in the full cover. Its value is the SAME canonical tensor. -/
theorem actualCanonicalCoverTensor_compact_map
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ L : ActualSobolev S degree k →L[ℝ]
        Lp (CoverTensor (tensorRank degree j.val)) 2 (nativeCompactSubsetVolume P),
      IsCompactOperator L ∧ ∀ v : ActualSobolev S degree k,
        (L v : P → CoverTensor (tensorRank degree j.val)) =ᵐ[nativeCompactSubsetVolume P]
          (fun z => canonicalCoverTensor S hS s degree k v j z.val) := by
  classical
  let p := tensorRank degree j.val
  obtain ⟨A,hA⟩ := actualCoverTensor_finite_reconstruction p
  choose L hLc hLa using (fun i : CoverTensorIndex p =>
    actualCanonicalCoverScalar_compact_map S hS q₀ s degree k j hj i.1 i.2 P hP hPU)
  let R (i : CoverTensorIndex p) : ℂ →L[ℝ] CoverTensor p :=
    Complex.reCLM.smulRight (A (Pi.single i 1))
  let M (i : CoverTensorIndex p) : ActualSobolev S degree k →L[ℝ]
      Lp (CoverTensor p) 2 (nativeCompactSubsetVolume P) :=
    (R i).compLpL 2 (nativeCompactSubsetVolume P) ∘L L i
  have hMc (i : CoverTensorIndex p) : IsCompactOperator (M i) :=
    (hLc i).clm_comp ((R i).compLpL 2 (nativeCompactSubsetVolume P))
  refine ⟨∑ i, M i,?_,?_⟩
  · exact (compactOperator (RingHom.id ℝ) (ActualSobolev S degree k)
      (Lp (CoverTensor p) 2 (nativeCompactSubsetVolume P))).sum_mem (fun i _ => hMc i)
  · intro v
    have hM (i : CoverTensorIndex p) :
        (M i v : P → CoverTensor p) =ᵐ[nativeCompactSubsetVolume P]
          (fun z => actualCoverTensorCoordinates p
            (canonicalCoverTensor S hS s degree k v j z.val) i • A (Pi.single i 1)) := by
      filter_upwards [(R i).coeFn_compLpL (L i v),hLa i v] with z hz hzi
      change ((R i).compLpL 2 (nativeCompactSubsetVolume P) (L i v) : P → CoverTensor p) z = _
      rw [hz,hzi]
      change Complex.re ((canonicalCoverScalarCoefficient S hS s degree k v j i.1 i.2 z.val : ℝ) : ℂ) • A (Pi.single i 1) = _
      rw [Complex.ofReal_re]
      rfl
    have hall := (ae_all_iff).mpr hM
    have hsum := Lp.coeFn_finsetSum Finset.univ (fun i : CoverTensorIndex p => M i v)
    filter_upwards [hall,hsum] with z hz hsumz
    change ((∑ i : CoverTensorIndex p, M i) v : P → CoverTensor p) z = _
    rw [sum_apply,hsumz]
    simp only [Finset.sum_apply]
    simp_rw [hz]
    exact hA (canonicalCoverTensor S hS s degree k v j z.val)

#print axioms actualCoverTensor_finite_reconstruction
#print axioms actualCanonicalCoverTensor_compact_map

end KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
end
