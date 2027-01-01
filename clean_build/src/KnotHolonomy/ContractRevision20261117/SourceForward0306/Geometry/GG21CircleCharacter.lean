import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open GG21PhaseTransport GG21 GG18 GG19 GG20
universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

/-- Unit-circle character obtained by forward integration of the given
original boundary coefficient, not by prescribing a meridian value. -/
def originalCircleCharacter
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →* Circle where
  toFun g := Circle.exp (2 * Multiplicative.toAdd (actualSmoothScalarPeriodHom S hAb side x g))
  map_one' := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_one]
    simp
  map_mul' a b := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_mul]
    change Circle.exp (2 * (Multiplicative.toAdd ((actualSmoothScalarPeriodHom S hAb side x) a) +
      Multiplicative.toAdd ((actualSmoothScalarPeriodHom S hAb side x) b))) = _
    rw [mul_add, Circle.exp_add]

theorem originalCircleCharacter_coe
    (x : Complement (ASDGeometry.endKnot (K := K) side))
    (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x) :
    (originalCircleCharacter S hAb side x g : ℂ) = originalRootPeriodCharacter S hAb side x g := by
  change (Circle.exp _ : ℂ) = Complex.exp _
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Factorization is derived AFTER coefficient-built transport. The
positive value here is its own actual H1 value, not yet a prescribed eta. -/
theorem originalCircleCharacter_factor
    (anchor : Circle) (D : GG19Data (ASDGeometry.endKnot (K := K) side) anchor)
    (x : ExteriorOpen (ASDGeometry.endKnot (K := K) side)) (p : Path x x) :
    originalCircleCharacter S hAb side x (FundamentalGroup.fromPath ⟦p⟧) =
      Additive.toMul (exteriorCircleCharacterOnH1 _ x
        (originalCircleCharacter S hAb side x)
        (originalExteriorPositiveMeridianClass _ anchor)) ^ actualLoopLinking _ anchor D p :=
  exteriorCircleCharacter_factor _ anchor D x (originalCircleCharacter S hAb side x) p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter.originalCircleCharacter
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter.originalCircleCharacter_coe
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter.originalCircleCharacter_factor
