import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge
import KnotHolonomy.Analysis.SU2BoundaryAngular

/-!
# The actual diagonal parallel direction of the constructed reference

The global reference coefficients are genuinely real multiples of the frozen H.
Thus the unchanged diagonal section is parallel for the actual native reference
connection, and actual SU2 gauge transformations retain its nonzero conjugate.
These are smooth-section statements. No weighted L2 or Sobolev kernel membership,
based-gauge admissibility or irreducible reference claim is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryAngular
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Every actual global reference coefficient is in the real diagonal line,
including the genuine zero extension away from the tube. -/
theorem referenceConnection_real_multiple_H (K : Representative) (omega : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    ∃ c : ℝ, referenceConnection K omega p u = c • H := by
  by_cases hp : p ∈ puncturedTube K
  · rw [referenceConnection_eq_tube K omega hp]
    change ∃ c : ℝ, radialCutoff K (tubeInverse K p).2 •
      (sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u) •
        (-omega • H)) = c • H
    refine ⟨radialCutoff K (tubeInverse K p).2 *
      sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u) * (-omega), ?_⟩
    simp only [smul_smul, mul_assoc]
  · refine ⟨0, ?_⟩
    rw [referenceConnection_eq_zero_of_notMem_tube K omega hp, zero_apply, zero_smul]

/-- The unchanged diagonal generator commutes with the actual reference
form everywhere on the actual complement. -/
theorem referenceConnection_commutator_H_zero (K : Representative) (omega : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    referenceConnection K omega p u * H - H * referenceConnection K omega p u = 0 := by
  obtain ⟨c, hc⟩ := referenceConnection_real_multiple_H K omega p u
  rw [hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_self]

/-- The actual constant diagonal su2 section is globally native parallel.
No boundary-only or arbitrary pointwise-operator surrogate is used. -/
theorem knotReferenceNative_diagonal_parallel (K : Representative) (omega : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    knotReferenceNativeAdjointConnection K omega
      (fun _ => (⟨H, H_mem_su2⟩ : su2)) p u = 0 := by
  apply Subtype.ext
  rw [knotReferenceNativeAdjointConnection_matrix_apply K omega
    (fun _ : Complement K => (⟨H, H_mem_su2⟩ : su2)) p u mdifferentiableAt_const]
  simp only [mvfderiv_const, zero_apply, zero_add]
  exact referenceConnection_commutator_H_zero K omega p u

/-- Actual SU2 conjugation cannot annihilate the original nonzero diagonal
generator; this uses invertibility of the action, not faithfulness of Ad. -/
theorem adjointLinear_diagonal_ne_zero (U : SU2) :
    adjointLinear U (⟨H, H_mem_su2⟩ : su2) ≠ 0 := by
  intro hz
  have h := congrArg (adjointLinear U⁻¹) hz
  rw [map_zero] at h
  change (adjointLinear U⁻¹ * adjointLinear U) (⟨H, H_mem_su2⟩ : su2) = 0 at h
  rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one] at h
  have hh : (⟨H, H_mem_su2⟩ : su2) = 0 := h
  exact H_ne_zero (congrArg (fun a : su2 => (a : Matrix2)) hh)

/-- The actual gauge-conjugated diagonal section remains parallel for the
genuinely gauge-transformed reference native connection. -/
theorem gaugedKnotReferenceNative_diagonal_parallel (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    gaugedKnotReferenceNativeAdjointConnection K omega g hg
      (fun q => adjointLinear (g q) (⟨H, H_mem_su2⟩ : su2)) p u = 0 := by
  rw [gaugedKnotReferenceNativeAdjointConnection_covariance K omega g hg
    (fun _ => (⟨H, H_mem_su2⟩ : su2)) p u mdifferentiableAt_const,
    knotReferenceNative_diagonal_parallel, map_zero]

/-- An explicit actual smooth, nowhere-zero parallel section of every
smooth SU2 gauge of the constructed reference. This is not an L2-domain claim. -/
theorem gaugedKnotReferenceNative_has_diagonal_parallel (K : Representative) (omega : ℝ)
    (g : Complement K → SU2)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2))) :
    ∃ σ : Complement K → su2, ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ ∧
      (∀ p, σ p ≠ 0) ∧
      (∀ p u, gaugedKnotReferenceNativeAdjointConnection K omega g
        (hg.mdifferentiable (by simp)) σ p u = 0) := by
  refine ⟨(fun q => adjointLinear (g q) (⟨H, H_mem_su2⟩ : su2)), ?_, ?_, ?_⟩
  · exact adjointLinear_contMDiff (𝓡 3) g (fun _ => (⟨H, H_mem_su2⟩ : su2)) hg contMDiff_const
  · intro p
    exact adjointLinear_diagonal_ne_zero (g p)
  · intro p u
    exact gaugedKnotReferenceNative_diagonal_parallel K omega g (hg.mdifferentiable (by simp)) p u

end KnotHolonomy.Dots.Development.GaugeGeometry
