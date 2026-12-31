import KnotHolonomy.Handoff20261011.BirthPresentationCocycleRelation
import KnotHolonomy.Handoff20261011.BirthAdjointFixedSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The actual meridional H1 image at the physical birth point

The source is the existing meridional cocycle submodule and the target is
Mathlib's actual ordinary H1.  The real-linear coordinate is precisely the
root projection of tau(a)-tau(b).  The full su2 decomposition is used to
eliminate its diagonal component.  Its kernel is proved to equal the kernel
of the actual H1 projection, and the existing presented-relator construction
proves surjectivity onto one copy of Complex, considered over Real.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalCohomology

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthPresentationCocycleRelation BirthAdjointFixedSpace
attribute [local instance] LieRing.ofAssociativeRing
local instance birthMeridionalSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G : Type} [Group G]

/-- The restriction of the actual ordinary H1 quotient map to the existing
meridional cocycle submodule. -/
def meridionalProjection (ρ : G →* SU2) (μ : G) :
    meridionalCocycles ρ μ →ₗ[ℝ] groupCohomology.H1 (adjointRep ρ) :=
  (groupCohomology.H1π (adjointRep ρ)).hom.comp (meridionalCocycles ρ μ).subtype

/-- The actual meridional image inside actual ordinary H1. -/
def meridionalH1Image (ρ : G →* SU2) (μ : G) :
    Submodule ℝ (groupCohomology.H1 (adjointRep ρ)) :=
  LinearMap.range (meridionalProjection ρ μ)

/-- Literal difference of the two actual generator velocities. -/
def generatorDifference (m : ℕ) (ρ : CPresentation.Presented m →* SU2) :
    groupCohomology.cocycles₁ (adjointRep ρ) →ₗ[ℝ] su2 :=
  cocycleEvaluation ρ (CPresentation.meridian m) -
    cocycleEvaluation ρ (CPresentation.secondGenerator m)

/-- The established real-linear coordinate F=tau(a)-tau(b), followed by the
native root projection.  No additional adjoint multiplier is inserted. -/
def meridionalDifferenceRoot (m : ℕ) (ρ : CPresentation.Presented m →* SU2) :
    meridionalCocycles ρ (CPresentation.meridian m) →ₗ[ℝ] ℂ :=
  SU2Coordinates.rootProjection.toLinearMap.comp
    ((generatorDifference m ρ).comp (meridionalCocycles ρ (CPresentation.meridian m)).subtype)

@[simp] theorem diagonalProjection_diagonalLie :
    SU2Coordinates.diagonalProjection diagonalLie = 1 := rfl

@[simp] theorem diagonalProjection_offdiag (z : ℂ) :
    SU2Coordinates.diagonalProjection (⟨X z, X_mem_su2 z⟩ : su2) = 0 := rfl

@[simp] theorem rootProjection_offdiag (z : ℂ) :
    SU2Coordinates.rootProjection (⟨X z, X_mem_su2 z⟩ : su2) = z := rfl

/-- The noncentral adjoint range is the actual native root plane. -/
theorem mem_adjointDifference_meridian_iff_diagonal_zero (θ : ℝ)
    (hθ : Real.sin θ ≠ 0) (A : su2) :
    A ∈ LinearMap.range (adjointDifference (SU2Characters.meridian θ)) ↔
      SU2Coordinates.diagonalProjection A = 0 := by
  rw [mem_range_adjointDifference_meridian_iff θ hθ A]
  have htr : Matrix.trace ((A : Matrix2) * SU2Characters.meridianMatrix θ) =
      ((-2 * SU2Coordinates.diagonalProjection A * Real.sin θ : ℝ) : ℂ) := by
    rw [← coordinateMatrix_matrixCoordinates A, trace_coordinate_meridian]
    rfl
  rw [htr]
  constructor
  · intro h
    have hr : -2 * SU2Coordinates.diagonalProjection A * Real.sin θ = 0 := by
      simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h
    have hz := (mul_eq_zero.mp hr).resolve_right hθ
    linarith
  · intro h
    rw [h]
    simp

/-- Evaluate the birth relator on all of su2, retaining both the diagonal
real line and the offdiagonal real plane. -/
theorem birthRelationOperator_birth_apply (m : ℕ) (hm : 2 ≤ m) (A : su2) :
    birthRelationOperator m (SU2Characters.meridian (birthStarAngle m)) A =
      SU2Coordinates.diagonalProjection A • diagonalLie := by
  have hdec : A = SU2Coordinates.diagonalProjection A • diagonalLie +
      (⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ : su2) := by
    apply Subtype.ext
    change (A : Matrix2) = (matrixCoordinates A).1 • H + X (matrixCoordinates A).2
    exact (coordinateMatrix_matrixCoordinates A).symm.trans (coordinateMatrix_eq (matrixCoordinates A))
  calc
    birthRelationOperator m (SU2Characters.meridian (birthStarAngle m)) A =
        birthRelationOperator m (SU2Characters.meridian (birthStarAngle m))
          (SU2Coordinates.diagonalProjection A • diagonalLie +
            (⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ : su2)) :=
      congrArg (birthRelationOperator m (SU2Characters.meridian (birthStarAngle m))) hdec
    _ = SU2Coordinates.diagonalProjection A • diagonalLie := by
      rw [map_add, map_smul]
      change SU2Coordinates.diagonalProjection A •
          birthRelationOperator m (SU2Characters.meridian (birthStarAngle m)) ⟨H, H_mem_su2⟩ +
        birthRelationOperator m (SU2Characters.meridian (birthStarAngle m))
          ⟨X (SU2Coordinates.rootProjection A), X_mem_su2 _⟩ = _
      rw [birthRelationOperator_axis, birthStarAngle,
        birthRelationOperator_birth_offdiag_zero m hm, add_zero]
      rfl

/-- The actual cocycle relator forces the diagonal generator difference to zero. -/
theorem birth_generatorDifference_diagonal_zero (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep (birthAbelianRepresentation m (birthStarAngle m)))) :
    SU2Coordinates.diagonalProjection
      (generatorDifference m (birthAbelianRepresentation m (birthStarAngle m)) τ) = 0 := by
  have h := birthAbelian_cocycle_relation m (birthStarAngle m) τ
  change birthRelationOperator m (SU2Characters.meridian (birthStarAngle m))
    (generatorDifference m (birthAbelianRepresentation m (birthStarAngle m)) τ) = 0 at h
  rw [birthRelationOperator_birth_apply m hm] at h
  have hp := congrArg SU2Coordinates.diagonalProjection h
  simpa only [map_smul, map_zero, diagonalProjection_diagonalLie, smul_eq_mul, mul_one] using hp

/-- On genuine birth cocycles, vanishing of the root coordinate is vanishing
of the full su2 generator difference. -/
theorem birth_rootDifference_zero_iff (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁ (adjointRep (birthAbelianRepresentation m (birthStarAngle m)))) :
    SU2Coordinates.rootProjection
      (generatorDifference m (birthAbelianRepresentation m (birthStarAngle m)) τ) = 0 ↔
    generatorDifference m (birthAbelianRepresentation m (birthStarAngle m)) τ = 0 := by
  constructor
  · intro h
    have hr := SU2Coordinates.reconstruct
      (generatorDifference m (birthAbelianRepresentation m (birthStarAngle m)) τ)
    rw [birth_generatorDifference_diagonal_zero m hm τ, h, map_zero, map_zero, zero_add] at hr
    exact hr.symm
  · intro h
    rw [h, map_zero]

/-- Equality of the two kernels is proved in the actual meridional subtype.
The reverse direction uses genuine presented-cocycle extensionality. -/
theorem birth_meridional_kernel_eq (m : ℕ) (hm : 2 ≤ m) :
    LinearMap.ker (meridionalProjection (birthAbelianRepresentation m (birthStarAngle m))
      (CPresentation.meridian m)) =
    LinearMap.ker (meridionalDifferenceRoot m (birthAbelianRepresentation m (birthStarAngle m))) := by
  let ρ := birthAbelianRepresentation m (birthStarAngle m)
  have hab : ρ (CPresentation.meridian m) = ρ (CPresentation.secondGenerator m) :=
    (birthAbelianRepresentation_generator m _ .a).trans
      (birthAbelianRepresentation_generator m _ .b).symm
  ext τ
  change groupCohomology.H1π (adjointRep ρ) τ.val = 0 ↔
    SU2Coordinates.rootProjection (generatorDifference m ρ τ.val) = 0
  constructor
  · intro hτ
    obtain ⟨Y, hY⟩ := (groupCohomology.H1π_eq_zero_iff τ.val).mp hτ
    have ha := congrFun hY (CPresentation.meridian m)
    have hb := congrFun hY (CPresentation.secondGenerator m)
    change adjointDifference (ρ (CPresentation.meridian m)) Y = τ.val (CPresentation.meridian m) at ha
    change adjointDifference (ρ (CPresentation.secondGenerator m)) Y =
      τ.val (CPresentation.secondGenerator m) at hb
    have hd : generatorDifference m ρ τ.val = 0 := by
      change τ.val (CPresentation.meridian m) - τ.val (CPresentation.secondGenerator m) = 0
      rw [← ha, ← hb, hab, sub_self]
    rw [hd, map_zero]
  · intro hF
    have hd := (birth_rootDifference_zero_iff m hm τ.val).mp hF
    have he : τ.val (CPresentation.meridian m) = τ.val (CPresentation.secondGenerator m) :=
      sub_eq_zero.mp hd
    obtain ⟨Y, hY⟩ := τ.property
    change adjointDifference (ρ (CPresentation.meridian m)) Y = τ.val (CPresentation.meridian m) at hY
    have hc : τ.val = coboundaryCocycle ρ Y := by
      apply presented_cocycle_ext ρ
      intro gen
      cases gen with
      | a =>
          change τ.val (CPresentation.meridian m) = adjointDifference (ρ (CPresentation.meridian m)) Y
          exact hY.symm
      | b =>
          change τ.val (CPresentation.secondGenerator m) =
            adjointDifference (ρ (CPresentation.secondGenerator m)) Y
          rw [← he, ← hab]
          exact hY.symm
    rw [hc]
    exact coboundaryCocycle_H1_zero ρ Y

/-- Every complex root coordinate has a genuine meridional cocycle, obtained
from the actual presented-group relator at the physical birth angle. -/
theorem birth_meridionalDifferenceRoot_surjective (m : ℕ) (hm : 2 ≤ m) :
    Function.Surjective
      (meridionalDifferenceRoot m (birthAbelianRepresentation m (birthStarAngle m))) := by
  intro z
  obtain ⟨τ, ha, hb⟩ := birth_exists_offdiagonal_cocycle m hm z
  have hτ : τ ∈ meridionalCocycles (birthAbelianRepresentation m (birthStarAngle m))
      (CPresentation.meridian m) := by
    rw [mem_meridionalCocycles, ha, birthAbelian_meridian]
    exact (mem_adjointDifference_meridian_iff_diagonal_zero (birthStarAngle m)
      (sin_birthStarAngle_ne_zero m hm) _).mpr (diagonalProjection_offdiag z)
  refine ⟨⟨τ, hτ⟩, ?_⟩
  change SU2Coordinates.rootProjection
    (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) = z
  rw [ha, hb, sub_zero, rootProjection_offdiag]

private def rangeEquivComplexOfKernelEq {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (p : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] ℂ)
    (hker : LinearMap.ker p = LinearMap.ker F) (hF : Function.Surjective F) :
    LinearMap.range p ≃ₗ[ℝ] ℂ :=
  p.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker p) (LinearMap.ker F) hker).trans
      (F.quotKerEquivOfSurjective hF))

set_option maxHeartbeats 1200000 in
/-- The actual meridional image in ordinary H1 is one copy of Complex over Real. -/
def birthMeridionalH1EquivComplex (m : ℕ) (hm : 2 ≤ m) :
    meridionalH1Image (birthAbelianRepresentation m (birthStarAngle m))
      (CPresentation.meridian m) ≃ₗ[ℝ] ℂ := by
  let ρ := birthAbelianRepresentation m (birthStarAngle m)
  let p : meridionalCocycles ρ (CPresentation.meridian m) →ₗ[ℝ]
      groupCohomology.H1 (adjointRep ρ) := meridionalProjection ρ (CPresentation.meridian m)
  let F : meridionalCocycles ρ (CPresentation.meridian m) →ₗ[ℝ] ℂ :=
    meridionalDifferenceRoot m ρ
  have hker : LinearMap.ker p = LinearMap.ker F := birth_meridional_kernel_eq m hm
  have hF : Function.Surjective F := birth_meridionalDifferenceRoot_surjective m hm
  let e : LinearMap.range p ≃ₗ[ℝ] ℂ :=
    rangeEquivComplexOfKernelEq
      (V := meridionalCocycles ρ (CPresentation.meridian m))
      (W := groupCohomology.H1 (adjointRep ρ))
      (p := p) (F := F) (hker := hker) (hF := hF)
  exact e

theorem birth_meridionalH1Image_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (meridionalH1Image (birthAbelianRepresentation m (birthStarAngle m))
      (CPresentation.meridian m)) :=
  FiniteDimensional.of_injective (birthMeridionalH1EquivComplex m hm).toLinearMap
    (birthMeridionalH1EquivComplex m hm).injective

/-- The requested real dimension is two for the meridional image, not for all H1. -/
theorem birth_meridionalH1Image_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (meridionalH1Image (birthAbelianRepresentation m (birthStarAngle m))
      (CPresentation.meridian m)) = 2 :=
  (birthMeridionalH1EquivComplex m hm).finrank_eq.trans Complex.finrank_real_complex

/-- A coherent real-linear family of actual H1 classes, using the proved
quotient equivalence rather than assuming linearity of arbitrary choices. -/
def birthRootClasses (m : ℕ) (hm : 2 ≤ m) :
    ℂ →ₗ[ℝ] groupCohomology.H1 (adjointRep (birthAbelianRepresentation m (birthStarAngle m))) :=
  (meridionalH1Image (birthAbelianRepresentation m (birthStarAngle m))
    (CPresentation.meridian m)).subtype.comp (birthMeridionalH1EquivComplex m hm).symm.toLinearMap

theorem birthRootClasses_mem (m : ℕ) (hm : 2 ≤ m) (z : ℂ) :
    birthRootClasses m hm z ∈
      meridionalH1Image (birthAbelianRepresentation m (birthStarAngle m))
        (CPresentation.meridian m) :=
  ((birthMeridionalH1EquivComplex m hm).symm z).property

theorem birthRootClasses_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (birthRootClasses m hm) := by
  intro z w h
  apply (birthMeridionalH1EquivComplex m hm).symm.injective
  apply Subtype.ext
  exact h

/-- The classes with root coordinates one and I are genuinely real-linearly
independent inside actual ordinary H1. -/
theorem birthRootClasses_one_I_independent (m : ℕ) (hm : 2 ≤ m) (r s : ℝ)
    (h : r • birthRootClasses m hm 1 + s • birthRootClasses m hm Complex.I = 0) :
    r = 0 ∧ s = 0 := by
  have he : birthRootClasses m hm (r • (1 : ℂ) + s • Complex.I) = birthRootClasses m hm 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    exact h
  have hz := birthRootClasses_injective m hm he
  constructor
  · simpa [Complex.real_smul] using congrArg Complex.re hz
  · simpa [Complex.real_smul] using congrArg Complex.im hz

end KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
