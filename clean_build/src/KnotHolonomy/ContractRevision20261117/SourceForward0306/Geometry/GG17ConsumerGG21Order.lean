import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConsumerGG21
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG16 Geometry.GG17
open KnotHolonomy.ContractRevision20261109
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)

/- This uses the ORIGINAL nu*omega=ell relation and actual positive deck
root. No coprime, noncentral, primitive-character, or order-two exclusion. -/
include S p in
theorem lowerGeneratorCharacter_full_cover_order :
    (lowerGeneratorCharacter omega)^nu=1 := by
  let C := S.atlas.charts p
  have hn : (nu:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt C.positive_order)
  have hω : omega=(C.ell:ℝ)/(nu:ℝ) := by
    apply (eq_div_iff hn).2
    nlinarith [C.original_cover_integrality]
  have hr : lowerGeneratorCharacter omega=(SourceFiniteFourier.deckRoot nu)^(2*C.ell) := by
    rw [SourceFiniteFourier.deckRoot_pow_eq_exp]
    unfold lowerGeneratorCharacter scalarRotation
    apply congrArg Complex.exp
    calc
      ((4*Real.pi*omega:ℝ):ℂ)*Complex.I =
          ((4*Real.pi*((C.ell:ℝ)/(nu:ℝ)):ℝ):ℂ)*Complex.I :=
        congrArg (fun r : ℝ => ((4*Real.pi*r:ℝ):ℂ)*Complex.I) hω
      _ = _ := by push_cast; ring
  rw [hr,←pow_mul,Nat.mul_comm (2*C.ell) nu,pow_mul,
    (SourceFiniteFourier.deckRoot_isPrimitiveRoot C.positive_order).pow_eq_one,one_pow]

/-- The ACTUAL positive-root return has n-th power one, not merely some
conjugate circle character guessed from its expected spectrum. -/
theorem actualPositiveMeridianMonodromy_full_cover_order :
    (actualLocalRootMonodromy S hS hAb p z hz haxis 1)^nu=1 := by
  rw [actualLocalRootMonodromy_eq,mul_one,inv_pow,
    lowerGeneratorCharacter_full_cover_order S p,inv_one]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy.lowerGeneratorCharacter_full_cover_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21LocalRootMonodromy.actualPositiveMeridianMonodromy_full_cover_order
