import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG16 Geometry.GG17
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)

/-- The actual GG21 local root monodromy is read from the original physical
return of the actual positive meridian. It is NOT defined to be eta*c. -/
def actualLocalRootMonodromy (c : ℂ) : ℂ :=
  modelMatrix ((GG17Data.ofActual S hS hAb p z hz haxis).positiveReturn
    (originalNativeLowerRoot c)) 1 0

theorem actualLocalRootMonodromy_eq (c : ℂ) :
    actualLocalRootMonodromy S hS hAb p z hz haxis c=
      (lowerGeneratorCharacter omega)⁻¹*c := by
  unfold actualLocalRootMonodromy
  rw [GG17Data.positiveReturn_lower,originalNativeLowerRoot_lower_entry]

/-- Future global linking-factorization consumes this ACTUAL local operator;
complex linearity is proved only after the same physical return readback. -/
def actualLocalRootMonodromyLinear : ℂ→ₗ[ℂ]ℂ where
  toFun := actualLocalRootMonodromy S hS hAb p z hz haxis
  map_add' c e := by simp only [actualLocalRootMonodromy_eq,mul_add]
  map_smul' c e := by
    simp only [actualLocalRootMonodromy_eq,smul_eq_mul,RingHom.id_apply]
    ring

theorem lowerGeneratorCharacter_norm : ‖lowerGeneratorCharacter omega‖=1 := by
  simp [lowerGeneratorCharacter,scalarRotation,Complex.norm_exp]

theorem actualLocalRootMonodromy_norm (c : ℂ) :
    ‖actualLocalRootMonodromy S hS hAb p z hz haxis c‖=‖c‖ := by
  rw [actualLocalRootMonodromy_eq,norm_mul,norm_inv,lowerGeneratorCharacter_norm,inv_one,one_mul]

def actualLocalRootMonodromyIsometry : ℂ→ₗᵢ[ℂ]ℂ where
  toLinearMap := actualLocalRootMonodromyLinear S hS hAb p z hz haxis
  norm_map' := actualLocalRootMonodromy_norm S hS hAb p z hz haxis

/-- The positive ORIGINAL quotient loop has the inverse lower-root phase.
There is no real logarithm and no division by a primitive-character order. -/
theorem actualPositiveMeridianMonodromyValue :
    actualLocalRootMonodromy S hS hAb p z hz haxis 1=
      scalarRotation (-(4*Real.pi*omega)) := by
  rw [actualLocalRootMonodromy_eq,mul_one]
  exact scalarRotation_inv _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy.actualLocalRootMonodromy_eq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy.actualLocalRootMonodromyIsometry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy.actualPositiveMeridianMonodromyValue
