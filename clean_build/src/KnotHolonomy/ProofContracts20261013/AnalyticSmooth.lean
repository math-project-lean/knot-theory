import KnotHolonomy.ProofContracts20261013.AnalyticRegularity
import KnotHolonomy.ProofContracts20261013.AnalyticOriginal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticSmooth
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge FixedConeFamilyBridge EuclideanDirac
open KnotHolonomy.Analysis.SU2AngularConnection
open AnalyticRegularity AnalyticOriginal

/-- A concrete all-order condition on the exact localized value of this H class.
Every chart, cutoff, distribution carrier and small-principal hypothesis is the
one already used by NativeExteriorFirstRegularity. -/
def HasAllNativeLocalOrders (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (u : H K nu) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (chi eta : 𝓢(Spatial, ℝ)),
    (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) →
    (∀ x ∈ tsupport eta,
      (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) →
    principalSize (fun j => (complexifiedSchwartzCoefficient
      (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 →
    ∀ n : ℕ, SpatialH1Order n
      (complexifyRealL2 (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta u))

/-- 05.04 generic bridge. Local orders are a named upstream output of 05.03,
never an additional assumption of the original target theorem. The output
retains the original patchedConeMeasure class and genuine smooth native field. -/
def SmoothRepresentativeOfAllLocalOrders : Prop :=
  ∀ (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle) (u : H K nu),
    HasAllNativeLocalOrders K hnu z₀ u → HasSmoothNativeRepresentative K nu z₀ u

end KnotHolonomy.ProofContracts20261013.AnalyticSmooth
