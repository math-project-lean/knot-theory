import KnotHolonomy.ContractRevision20261109.SourceCapPointMeridian
import KnotHolonomy.ContractRevision20261109.SourcePositiveMeridianCharacter

/-! The SAME integral linking character sends every actual positive normal
meridian, transported by ANY base path to the original basepoint, to +1.
No cap path, zero longitudinal winding, global root, or new input is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceCapPointMeridianCharacter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapNormalCharts
open SourceActualCapMeridianClock SourceCapHomologyRetraction SourceIntegralHurewicz
open SourceCapPointMeridian SourcePositiveMeridianCharacter
open TauCeti.HurewiczOne

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLinkingCharacterAt (b : SourceCapComplement x d) :
    FundamentalGroup (SourceCapComplement x d) b →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative (capLinkingHomologyValue x d)).comp
    (integralHurewicz (TopCat.of (SourceCapComplement x d)) b)

def capPointMeridianClass (p : CapSurface x) :
    FundamentalGroup (SourceCapComplement x d) (capPointMeridian x d p 1) :=
  FundamentalGroup.map (capPointMeridian x d p) 1 positiveClass

theorem capPointRetraction_hurewicz (p : CapSurface x)
    (g : FundamentalGroup Circle (1 : Circle)) :
    capMeridianHomologyRetraction x d integralCoefficient
      (integralHurewiczValue (TopCat.of (SourceCapComplement x d))
        (capPointMeridian x d p 1) (FundamentalGroup.map (capPointMeridian x d p) 1 g)) =
      integralHurewiczValue (TopCat.of Circle) 1 g := by
  have hn := integralHurewicz_naturality (TopCat.ofHom (capPointMeridian x d p)) 1 g
  have hi := ConcreteCategory.congr_hom
    (capPointMeridianHomology_left_inverse x d integralCoefficient p)
    (integralHurewiczValue (TopCat.of Circle) 1 g)
  exact (congrArg (fun v : integralH1 (TopCat.of (SourceCapComplement x d)) =>
    capMeridianHomologyRetraction x d integralCoefficient v) hn).symm.trans hi

theorem capLinkingCharacterAt_positive (p : CapSurface x) :
    capLinkingCharacterAt x d (capPointMeridian x d p 1) (capPointMeridianClass x d p) =
      Multiplicative.ofAdd (1 : ℤ) := by
  change Multiplicative.ofAdd (circleIntegralValue
    (capMeridianHomologyRetraction x d integralCoefficient
      (integralHurewiczValue (TopCat.of (SourceCapComplement x d)) (capPointMeridian x d p 1)
        (FundamentalGroup.map (capPointMeridian x d p) 1 positiveClass)))) = _
  rw [capPointRetraction_hurewicz, circleIntegralValue_positive]

theorem integralHurewiczValue_baseChange {X : TopCat.{0}} {b c : X}
    (γ : Path b c) (g : FundamentalGroup X b) :
    integralHurewiczValue X c (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      integralHurewiczValue X b g := by
  simp only [integralHurewiczValue, hurewiczAb_ofMul_of]
  exact congrArg (fun z => H₁AddEquivHomology X (Multiplicative.toAdd z))
    (hurewicz₁_fundamentalGroupMulEquivOfPath γ g)

theorem capLinkingCharacterAt_baseChange {b c : SourceCapComplement x d}
    (γ : Path b c) (g : FundamentalGroup (SourceCapComplement x d) b) :
    capLinkingCharacterAt x d c (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      capLinkingCharacterAt x d b g := by
  change Multiplicative.ofAdd (capLinkingHomologyValue x d
    (integralHurewiczValue (TopCat.of (SourceCapComplement x d)) c
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g))) = _
  rw [integralHurewiczValue_baseChange]
  rfl

theorem capLinkingCharacter_point_positive (p : CapSurface x)
    (γ : Path (capMeridianBasepoint x d) (capPointMeridian x d p 1)) :
    capLinkingCharacter x d
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm (capPointMeridianClass x d p)) =
      Multiplicative.ofAdd (1 : ℤ) := by
  change capLinkingCharacterAt x d (capMeridianBasepoint x d)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm (capPointMeridianClass x d p)) = _
  rw [capLinkingCharacterAt_baseChange, capLinkingCharacterAt_positive]

#print axioms capLinkingCharacterAt_baseChange
#print axioms capLinkingCharacter_point_positive
end KnotHolonomy.ContractRevision20261109.SourceCapPointMeridianCharacter
