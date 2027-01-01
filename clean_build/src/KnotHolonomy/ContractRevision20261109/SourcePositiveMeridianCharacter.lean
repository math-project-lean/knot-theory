import KnotHolonomy.ContractRevision20261109.SourceCapHomologyRetraction
import KnotHolonomy.ContractRevision20261109.SourceIntegralHurewicz
import KnotHolonomy.ContractRevision20261109.SourceActualCapMeridianClock

/-! An unconditional integral character of the SAME cap complement, with
the SAME actual positive meridian sent to the additive integer +1. The
construction uses the actual relative homology retraction and natural
integral Hurewicz map. No character, Thom generator, framing divisibility,
global normal root, or cap homology assumption is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourcePositiveMeridianCharacter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourceCapHomologyRetraction SourceIntegralHurewicz

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLinkingHomologyValue : integralH1 (TopCat.of (SourceCapComplement x d)) →+ ℤ :=
  circleIntegralValue.comp (capMeridianHomologyRetraction x d integralCoefficient).hom.toAddMonoidHom

def capLinkingCharacter :
    FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative (capLinkingHomologyValue x d)).comp
    (integralHurewicz (TopCat.of (SourceCapComplement x d)) (capMeridianBasepoint x d))

theorem capRetraction_hurewicz_meridian (g : FundamentalGroup Circle (1 : Circle)) :
    capMeridianHomologyRetraction x d integralCoefficient
      (integralHurewiczValue (TopCat.of (SourceCapComplement x d)) (capMeridianBasepoint x d)
        (FundamentalGroup.map (capPositiveMeridian x d 1) 1 g)) =
      integralHurewiczValue (TopCat.of Circle) 1 g := by
  have hn := integralHurewicz_naturality (TopCat.ofHom (capPositiveMeridian x d 1)) 1 g
  have hi := ConcreteCategory.congr_hom
    (capMeridianHomologyRetraction_left_inverse x d integralCoefficient 1)
    (integralHurewiczValue (TopCat.of Circle) 1 g)
  exact (congrArg (fun v : integralH1 (TopCat.of (SourceCapComplement x d)) =>
    capMeridianHomologyRetraction x d integralCoefficient v) hn).symm.trans hi

theorem capLinkingCharacter_positive :
    capLinkingCharacter x d (capPositiveMeridianClass x d) = Multiplicative.ofAdd (1 : ℤ) := by
  change Multiplicative.ofAdd (circleIntegralValue
    (capMeridianHomologyRetraction x d integralCoefficient
      (integralHurewiczValue (TopCat.of (SourceCapComplement x d)) (capMeridianBasepoint x d)
        (FundamentalGroup.map (capPositiveMeridian x d 1) 1 positiveClass)))) = _
  rw [capRetraction_hurewicz_meridian, circleIntegralValue_positive]

theorem capLinkingCharacter_surjective : Function.Surjective (capLinkingCharacter x d) := by
  intro z
  induction z using Multiplicative.rec with | ofAdd n =>
  refine ⟨capPositiveMeridianClass x d ^ n, ?_⟩
  rw [map_zpow, capLinkingCharacter_positive]
  change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
  simp

#print axioms capLinkingCharacter
#print axioms capLinkingCharacter_positive
#print axioms capLinkingCharacter_surjective
end KnotHolonomy.ContractRevision20261109.SourcePositiveMeridianCharacter
