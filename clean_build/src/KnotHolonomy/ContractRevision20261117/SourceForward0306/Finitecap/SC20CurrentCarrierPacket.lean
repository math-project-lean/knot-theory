import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralIntegerCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ActualCoefficientCarrier
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 650000
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.SingularLoopClass
open DG01.RationalCap CurrentCoefficients
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => Filled x d n
local notation "Qf" => filledQChains x d n
local notation "P" => (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn))
local notation "Ps" => filledSmoothBoundaryPair x d n hn

/-- Independent typed ingredients of the current source-level packet. The
actual constructor below fixes each type and every equality to the native data. -/
structure SC20CurrentCore (Q : Type*) (H : Type*) (Z : Type*) (IZ : Type*)
    (S : Type*) (PS : Type*) (J : Type*) (EC : Type*) (ER : Type*) (ESR : Type*)
    (EH : Type*) where
  rational : Q
  relativeCohomology : H
  integral : Z
  coefficientDegree : IZ
  smooth : S
  smoothRelative : PS
  relativeComparison : J
  ordinaryComplex : EC
  relativeComplex : ER
  smoothRelativeComplex : ESR
  H2complex : EH

abbrev SC20CurrentData := SC20CurrentCore
  (ChainComplex (ModuleCat.{0} ℚ) ℕ)
  (ℕ → ModuleCat.{0} ℚ)
  (ChainComplex (ModuleCat.{0} ℤ) ℕ)
  (∀ k, (integralSingularChains Fc).X k ⟶ asIntegerModule.obj ((Qf).X k))
  ((filledSingular x d n).Subcomplex)
  SSetPair.{0}
  (filledSmoothRelativeQChains x d n hn ⟶ filledRelativeQChains x d n hn)
  (complexifyChain.obj (Qf) ≅ (filledSingular x d n).chainComplex ccCoeff)
  (complexifyChain.obj (filledRelativeQChains x d n hn) ≅ (P).chainComplex ccCoeff)
  (complexifyChain.obj (filledSmoothRelativeQChains x d n hn) ≅ (Ps).chainComplex ccCoeff)
  (complexify.obj ((rationalH 2).obj (TopCat.of Fc)) ≅ currentH2CObject Fc)

def actualSC20Current : SC20CurrentData x d n hn :=
  ⟨filledQChains x d n, originalRelativeCohomology x d n hn, integralSingularChains Fc,
    originalIntegerQDegree, filledSmoothSingular x d n hn, filledSmoothBoundaryPair x d n hn,
    filledRelativeComparison x d n hn, filledCoefficientExtension x d n,
    filledRelativeCoefficientExtension x d n hn, filledSmoothRelativeCoefficientExtension x d n hn,
    filledH2CoefficientExtension x d n⟩

theorem actualSC20Current_scalar_natural :
    complexifyChain.map (actualSC20Current x d n hn).relativeComparison ≫
      (actualSC20Current x d n hn).relativeComplex.hom =
    (actualSC20Current x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff :=
  filledSmoothRelativeCoefficientExtension_natural x d n hn

#print axioms actualSC20Current_scalar_natural
#print axioms actualSC20Current
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
