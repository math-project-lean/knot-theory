import KnotHolonomy.Handoff20261011.BirthMeridionalTransport

/-!
# Native birth cohomology transported before geometric specialization

All cochain, H1 and root-plane constructions are performed with a variable
group and its actual presentation equivalence. The only identification inputs
are full representation equality and positive-meridian equality; the literal
target supplies both from its already proved geometry and holonomy. No
dimension, Hodge, kernel, or regularity conclusion is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalBirthTransport

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalTransport
attribute [local instance] LieRing.ofAssociativeRing
local instance birthTransportSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable (m : ℕ) (hm : 2 ≤ m) {G : Type} [Group G]

/-- The native group-H1 equivalence is composed while the presentation is a
variable, so no geometric equivalence implementation is unfolded. -/
def birthCompMeridionalEquivComplex (e : G ≃* CPresentation.Presented m) (mu : G)
    (hmu : e mu = CPresentation.meridian m) :
    meridionalH1Image ((birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
      mu ≃ₗ[ℝ] ℂ := by
  let rho := birthAbelianRepresentation m (birthStarAngle m)
  let E : meridionalH1Image rho (e mu) ≃ₗ[ℝ] ℂ := by
    rw [hmu]
    exact birthMeridionalH1EquivComplex m hm
  exact (adjointMeridionalH1CompEquiv rho e mu).trans E

/-- A proved equality of the entire group representation transports the
native quotient; it does not replace the local system by a dimension record. -/
def identifiedBirthMeridionalEquivComplex (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) :
    meridionalH1Image rho mu ≃ₗ[ℝ] ℂ := by
  subst rho
  exact birthCompMeridionalEquivComplex m hm e mu hmu

include hm

theorem identifiedBirthMeridional_finiteDimensional (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) :
    FiniteDimensional ℝ (meridionalH1Image rho mu) :=
  FiniteDimensional.of_injective
    (identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).toLinearMap
    (identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).injective

theorem identifiedBirthMeridional_finrank_two (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) :
    Module.finrank ℝ (meridionalH1Image rho mu) = 2 :=
  (identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).finrank_eq.trans
    Complex.finrank_real_complex

/-- The same root coordinate determines actual ordinary H1 classes. -/
def identifiedBirthRootClasses (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) :
    ℂ →ₗ[ℝ] groupCohomology.H1 (adjointRep rho) :=
  (meridionalH1Image rho mu).subtype.comp
    (identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).symm.toLinearMap

theorem identifiedBirthRootClasses_mem (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) (z : ℂ) :
    identifiedBirthRootClasses m hm rho e mu hrho hmu z ∈ meridionalH1Image rho mu :=
  ((identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).symm z).property

theorem identifiedBirthRootClasses_injective (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) :
    Function.Injective (identifiedBirthRootClasses m hm rho e mu hrho hmu) := by
  intro z w h
  apply (identifiedBirthMeridionalEquivComplex m hm rho e mu hrho hmu).symm.injective
  apply Subtype.ext
  exact h

theorem identifiedBirthRootClasses_one_I_independent (rho : G →* SU2)
    (e : G ≃* CPresentation.Presented m) (mu : G)
    (hrho : rho = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (hmu : e mu = CPresentation.meridian m) (r s : ℝ)
    (h : r • identifiedBirthRootClasses m hm rho e mu hrho hmu 1 +
      s • identifiedBirthRootClasses m hm rho e mu hrho hmu Complex.I = 0) : r = 0 ∧ s = 0 := by
  have he : identifiedBirthRootClasses m hm rho e mu hrho hmu (r • (1 : ℂ) + s • Complex.I) =
      identifiedBirthRootClasses m hm rho e mu hrho hmu 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    exact h
  have hz := identifiedBirthRootClasses_injective m hm rho e mu hrho hmu he
  constructor
  · simpa [Complex.real_smul] using congrArg Complex.re hz
  · simpa [Complex.real_smul] using congrArg Complex.im hz

end KnotHolonomy.Handoff20261011.BirthMeridionalBirthTransport
