import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorFirstRegularity
import KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore

/-! Recursive weak H1 orders in the existing SpatialL2, and original local
native graph goals. No differentiated equation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticRegularity
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge FixedConeFamilyBridge EuclideanDirac
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Order zero already means H1. Successor means that the same H1 value and
every actual directional weak derivative recursively have the stated order.
This is a concrete predicate in SpatialL2, not a new Sobolev carrier. -/
def SpatialH1Order : ℕ → SpatialL2 → Prop
  | 0, u => ∃ w : SpatialH1, EuclideanDerivatives.value w = u
  | n + 1, u => ∃ w : SpatialH1, EuclideanDerivatives.value w = u ∧
      ∀ v : Spatial, SpatialH1Order n (EuclideanDerivatives.derivative v w)

section Local
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (p₀ : Complement K) (chi eta : 𝓢(Spatial, ℝ))


/-- 05.03 first output regularity: the actual localized output has an H1
representative when the original squared equation has genuine compact smooth RHS.
The side conditions are precisely the existing native local H1 inputs. -/
def SquaredLocalOutputH1 : Prop :=
  (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) →
  (∀ x ∈ tsupport eta,
    (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) →
  principalSize (fun j => (complexifiedSchwartzCoefficient
    (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 →
  let T := minimalHessian K hnu z₀ A hA hreg
  ∀ (u : T.domain) (hTu : T u ∈ T.domain) (b : compactSmoothCore K nu z₀),
    T ⟨T u, hTu⟩ = compactCoreToH K z₀ hnu b →
    ∃ g : SpatialH1, EuclideanDerivatives.value g = complexifyRealL2
      (nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta
        (nativeDomainToGraph K hnu z₀ A hA hreg u))

/-- 05.03: same input value and its true localized operator output at all orders.
The actual compact RHS for 04.06 is compactCoreHessian(..., original B). -/
def SquaredLocalAllOrders : Prop :=
  (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) →
  (∀ x ∈ tsupport eta,
    (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) →
  principalSize (fun j => (complexifiedSchwartzCoefficient
    (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 →
  let T := minimalHessian K hnu z₀ A hA hreg
  ∀ (u : T.domain) (hTu : T u ∈ T.domain) (b : compactSmoothCore K nu z₀),
    T ⟨T u, hTu⟩ = compactCoreToH K z₀ hnu b →
    ∀ n : ℕ,
      SpatialH1Order n (complexifyRealL2
        (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta
          (nativeDomainToGraph K hnu z₀ A hA hreg u))) ∧
      SpatialH1Order n (complexifyRealL2
        (nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta
          (nativeDomainToGraph K hnu z₀ A hA hreg u)))

/-- 05.03 independent kernel branch: no scalar correction witness is an input. -/
def KernelLocalAllOrders : Prop :=
  (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) →
  (∀ x ∈ tsupport eta,
    (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) →
  principalSize (fun j => (complexifiedSchwartzCoefficient
    (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 →
  ∀ u : NativeGraphDomain K hnu z₀ A hA hreg,
    nativeGraphOutput K hnu z₀ A hA hreg u = 0 →
    ∀ n : ℕ, SpatialH1Order n (complexifyRealL2
      (nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta u))

end Local
end KnotHolonomy.ProofContracts20261013.AnalyticRegularity
