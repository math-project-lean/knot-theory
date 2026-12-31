import KnotHolonomy.Dots.Development.GaugeGeometry.LieAlgebra
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The actual adjoint representation on the fixed su(2) carrier

The group and Lie algebra are the frozen matrix SU2 and su2 objects. Matrix
conjugation gives an actual real-linear group representation, packaged directly
as Mathlib `Rep ℝ G` for its existing low-degree group cohomology. No replacement
cocycle, coboundary, or cohomology certificate is introduced here.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.RepresentationDeformation

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type} [Group G]

/-- Literal SU2 conjugation, restricted to the existing real Lie algebra. -/
def adjointLinear (U : SU2) : su2 →ₗ[ℝ] su2 where
  toFun X := ⟨(U : Matrix2) * X * (U⁻¹ : SU2), su2_conjugation_mem U X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    change (U : Matrix2) * ((X : Matrix2) + Y) * (U⁻¹ : SU2) = _
    simp only [mul_add, add_mul]
    rfl
  map_smul' r X := by
    apply Subtype.ext
    change (U : Matrix2) * (r • (X : Matrix2)) * (U⁻¹ : SU2) =
      r • ((U : Matrix2) * X * (U⁻¹ : SU2))
    simp only [Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem adjointLinear_apply (U : SU2) (X : su2) :
    (adjointLinear U X : Matrix2) = (U : Matrix2) * X * (U⁻¹ : SU2) := rfl

@[simp] theorem adjointLinear_one : adjointLinear (1 : SU2) = 1 := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp [adjointLinear]

theorem adjointLinear_mul (U V : SU2) :
    adjointLinear (U * V) = adjointLinear U * adjointLinear V := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change ((U * V : SU2) : Matrix2) * X * ((U * V)⁻¹ : SU2) =
    (U : Matrix2) * ((V : Matrix2) * X * (V⁻¹ : SU2)) * (U⁻¹ : SU2)
  simp only [mul_inv_rev, Submonoid.coe_mul, mul_assoc]

/-- The actual group action g ↦ Ad(ρ(g)) as a real-linear representation. -/
def adjointRepresentation (ρ : G →* SU2) : Representation ℝ G su2 where
  toFun g := adjointLinear (ρ g)
  map_one' := by rw [ρ.map_one, adjointLinear_one]
  map_mul' g h := by rw [ρ.map_mul, adjointLinear_mul]

/-- Mathlib's actual representation object, with the original su2 carrier. -/
abbrev adjointRep (ρ : G →* SU2) : Rep ℝ G := Rep.of (adjointRepresentation ρ)

@[simp] theorem adjointRep_action (ρ : G →* SU2) (g : G) (X : su2) :
    (adjointRep ρ).ρ g X = adjointLinear (ρ g) X := rfl

/-- An exact carrier check; no isomorphic surrogate Lie algebra is used. -/
theorem adjointRep_carrier (ρ : G →* SU2) : (adjointRep ρ).V = su2 := rfl

end KnotHolonomy.Dots.Development.RepresentationDeformation
