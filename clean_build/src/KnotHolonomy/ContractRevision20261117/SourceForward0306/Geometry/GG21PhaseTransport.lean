import KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21RootCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarODE
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

/-- Forward exponential of the ORIGINAL real scalar path value, constructed
from actual smooth phase patches and subdivisions. No desired monodromy or
logarithm is an input. Physical ODE comparison remains a separate theorem. -/
def originalRootPathMultiplier
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) : ℂ :=
  Complex.exp (2 * Complex.I * (actualSmoothScalarPathValue S hAb side p : ℂ))

theorem originalRootPathMultiplier_trans
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) (q : Path y z) :
    originalRootPathMultiplier S hAb side (p.trans q) =
      originalRootPathMultiplier S hAb side p * originalRootPathMultiplier S hAb side q := by
  unfold originalRootPathMultiplier
  rw [actualSmoothScalarPathValue_trans, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem originalRootPathMultiplier_homotopy
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    originalRootPathMultiplier S hAb side p = originalRootPathMultiplier S hAb side q := by
  unfold originalRootPathMultiplier
  rw [actualSmoothScalarPathValue_homotopy S hAb side p q H]

/-- Actual coefficient-built loop character, prior to its physical and
positive-meridian readbacks. It is NOT defined by eta raised to linking. -/
def originalRootPeriodCharacter
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →* ℂ where
  toFun g := Complex.exp (2 * Complex.I *
    ((Multiplicative.toAdd (actualSmoothScalarPeriodHom S hAb side x g) : ℝ) : ℂ))
  map_one' := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_one]
    simp
  map_mul' a b := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_mul]
    change Complex.exp (2 * Complex.I * (((Multiplicative.toAdd ((actualSmoothScalarPeriodHom S hAb side x) a) : ℝ) + Multiplicative.toAdd ((actualSmoothScalarPeriodHom S hAb side x) b) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem originalRootPeriodCharacter_path
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (p : Path x x) :
    originalRootPeriodCharacter S hAb side x (FundamentalGroup.fromPath ⟦p⟧) =
      originalRootPathMultiplier S hAb side p := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport.originalRootPathMultiplier_homotopy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport.originalRootPeriodCharacter
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport.originalRootPeriodCharacter_path
