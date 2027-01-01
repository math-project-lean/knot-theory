import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Readback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG16 Geometry.GG17 Geometry.GG21LocalRootMonodromy
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z=0)

/-- Defined from the ACTUAL computed physical positive return, not a guessed
spectrum. Forward lower character is the inverse of physical monodromy. -/
def actualFiniteForwardRootCoefficient : ℂ :=
  (actualLocalRootMonodromy S hS hAb p z hz haxis 1)⁻¹

theorem actualFiniteForwardRootCoefficient_eq :
    actualFiniteForwardRootCoefficient S hS hAb p z hz haxis = lowerGeneratorCharacter omega := by
  simp only [actualFiniteForwardRootCoefficient,actualLocalRootMonodromy_eq,mul_one,inv_inv]

theorem actualFiniteForwardRootCoefficient_order :
    (actualFiniteForwardRootCoefficient S hS hAb p z hz haxis)^nu=1 := by
  rw [actualFiniteForwardRootCoefficient,inv_pow,
    actualPositiveMeridianMonodromy_full_cover_order S hS hAb p z hz haxis,inv_one]

theorem actualFiniteGenerator_lower (c : ℂ) :
    originalFiniteIsometry S.bundle (S.atlas.charts p) 1 (originalNativeLowerRoot c) =
      originalNativeLowerRoot (actualFiniteForwardRootCoefficient S hS hAb p z hz haxis*c) := by
  rw [originalFiniteIsometry_generator,actualFiniteForwardRootCoefficient_eq]
  exact actual_generator_originalLowerRoot S.bundle (S.atlas.charts p) c

theorem actualFiniteGenerator_Cartan :
    originalFiniteIsometry S.bundle (S.atlas.charts p) 1 originalNativeH = originalNativeH := by
  rw [originalFiniteIsometry_generator]
  exact actual_generator_fixes_originalH S.bundle (S.atlas.charts p)

/-- Exact full original adjoint-fibre return, not only a scalar eigenvalue. -/
theorem actualPhysicalPositiveReturn_finite_inverse (a : AdjointModel) :
    (GG17Data.ofActual S hS hAb p z hz haxis).positiveReturn a =
      (originalFiniteIsometry S.bundle (S.atlas.charts p) 1).symm a := by
  rw [originalFiniteIsometry_generator]
  exact (GG17Data.ofActual S hS hAb p z hz haxis).positiveReturn_eq_inverse a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.actualFiniteForwardRootCoefficient_eq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.actualFiniteForwardRootCoefficient_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.actualFiniteGenerator_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.actualFiniteGenerator_Cartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.actualPhysicalPositiveReturn_finite_inverse
