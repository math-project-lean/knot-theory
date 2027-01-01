import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalParallel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CircleCharacter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarCurveFTC075
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG21PhysicalCoefficient GG21ConjugationFunctor GG21DiagonalAdjoint GG21AdjointForward GG21ScalarTransport
open GG21 GG18 GG19 GG20
universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

/-- Direct exponential of the GIVEN connection period. This is not a square
root or logarithm chosen from a desired lower-root character. -/
def originalFundamentalCircleCharacter
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →* Circle where
  toFun g := Circle.exp (Multiplicative.toAdd (actualSmoothScalarPeriodHom S hAb side x g))
  map_one' := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_one]
    simp
  map_mul' a b := by
    rw [(actualSmoothScalarPeriodHom S hAb side x).map_mul]
    change Circle.exp (_+_) = _
    rw [Circle.exp_add]

def originalEndCircleAction (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    Circle →* (Fiber S.bundle q ≃ₗᵢ[ℝ] Fiber S.bundle q) where
  toFun c := ((originalAdjointEndFrame S.bundle side q hq).trans (cartanAdjoint c)).trans
    (originalAdjointEndFrame S.bundle side q hq).symm
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro A
    simp [cartanAdjoint_one]
  map_mul' c d := by
    apply LinearIsometryEquiv.ext
    intro A
    simp [cartanAdjoint_mul]

/-- Actual end-fibre loop map, composed AFTER direct given-coefficient
integration and original unitary-frame transport have been constructed.
Its generator value is not replaced by eta. -/
def originalEndLoopTransportHom (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side))
      (endBoundary S.completion side anchor q) →* (Fiber S.bundle q ≃ₗᵢ[ℝ] Fiber S.bundle q) :=
  (originalEndCircleAction S side q hq).comp
    (originalFundamentalCircleCharacter S hAb side (endBoundary S.completion side anchor q))

theorem originalFundamentalCircleCharacter_curve
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (p : Path x x)
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma)
    (length : ℝ) (hlength : 0 < length)
    (hread : ∀t : unitInterval,p t=gamma (length*(t:ℝ))) :
    originalFundamentalCircleCharacter S hAb side x (FundamentalGroup.fromPath ⟦p⟧) =
      givenPhase (actualBoundaryCurveScalarIntegrand S side gamma) 0 length := by
  change Circle.exp (actualSmoothScalarPathValue S hAb side p) = _
  rw [actualSmoothScalarPathValue_eq_intervalIntegral S hAb side p gamma hgamma length hlength hread]
  rfl

theorem originalEndLoopTransport_factor
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side)
    (meridianAnchor : Circle) (D19 : GG19Data (ASDGeometry.endKnot (K := K) side) meridianAnchor)
    (p : Path (endBoundary S.completion side anchor q) (endBoundary S.completion side anchor q)) :
    originalEndLoopTransportHom S hAb side anchor q hq (FundamentalGroup.fromPath ⟦p⟧) =
      (originalEndCircleAction S side q hq
        (Additive.toMul (exteriorCircleCharacterOnH1 _ (endBoundary S.completion side anchor q)
          (originalFundamentalCircleCharacter S hAb side (endBoundary S.completion side anchor q))
          (originalExteriorPositiveMeridianClass _ meridianAnchor)))) ^
        actualLoopLinking _ meridianAnchor D19 p := by
  change originalEndCircleAction S side q hq
    (originalFundamentalCircleCharacter S hAb side (endBoundary S.completion side anchor q)
      (FundamentalGroup.fromPath ⟦p⟧)) = _
  rw [exteriorCircleCharacter_factor _ meridianAnchor D19 _
    (originalFundamentalCircleCharacter S hAb side (endBoundary S.completion side anchor q)) p,
    map_zpow]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport.originalEndLoopTransportHom
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport.originalFundamentalCircleCharacter_curve
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport.originalEndLoopTransport_factor
