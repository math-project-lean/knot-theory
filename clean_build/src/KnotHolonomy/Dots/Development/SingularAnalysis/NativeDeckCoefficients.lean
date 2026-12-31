import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckCovector
import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedDeckAction

/-! Exact full tensor/color deck equivariance of the literal native 0+1 lift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection CompatibleCover SU2OneForm SU2HilbertTrace

/-- All four actual native pullback coefficients transform by the proved
covector rotation; the scalar and true-speed longitude slots stay fixed. -/
theorem coveredExtendedCoefficients_deck (K : Representative) (n : ℕ)
    (c : Circle) (hc : c^n=1) (u : NativeField K) (x : nativeTubeSourceOpen K) :
    coveredExtendedCoefficients K n u (nativeDeckRotation K c x) =
      normalFormRotation c (coveredExtendedCoefficients K n u x) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (u (nativeTubeCoveredParam K n (nativeDeckRotation K c x))).1 =
      (u (nativeTubeCoveredParam K n x)).1
    rw [nativeTubeCoveredParam_deck K n c hc x]
  · exact nativeCartesianCoefficient_deck_longitude K n c hc (fun p => (u p).2) x
  · exact (nativeCartesianCoefficient_deck_normals K n c hc (fun p => (u p).2) x).1
  · exact (nativeCartesianCoefficient_deck_normals K n c hc (fun p => (u p).2) x).2

/-- Genuine full-SU2 and tangent/form-index equivariance of the actual lifted
native field. No deck certificate is added to the input section. -/
theorem regularCoverCoefficients_deck (K : Representative) (n ell : ℕ)
    (c : Circle) (hc : c^n=1) (u : NativeField K) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K n ell u (nativeDeckRotation K c x) =
      extendedDeckAction ell c (regularCoverCoefficients K n ell u x) := by
  rw [regularCoverCoefficients, extendedDeckAction_apply]
  change extendedGauge (killingGauge ell (normalRotation c x.1.2))
    (coveredExtendedCoefficients K n u (nativeDeckRotation K c x)) = _
  rw [killingGauge_rotation ell c x.property.2, coveredExtendedCoefficients_deck K n c hc u x,
    extendedGauge_mul, extendedGauge_normalFormRotation]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
