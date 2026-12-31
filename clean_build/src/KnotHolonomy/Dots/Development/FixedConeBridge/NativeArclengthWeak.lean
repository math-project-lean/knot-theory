import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthWeakTransport

/-! The actual native maximal graph yields the ordinary Cartesian compact-test
weak equation in an arclength chart. The compatible rational-cover hypothesis,
the genuine native collar condition, the source radius, and the bounded physical
longitude coefficient are all explicit. No weak equation is assumed as an input.

The supplied Arclength inputs are freshly type-checked draft inputs; this file
does not promote their historical parent-acceptance status. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Native maximal-graph membership, including the actual normal-axis removal,
produces the genuine compact-test Cartesian weak pairing after the already
defined longitude multiplier is moved to the output and both L2 classes are
transported through the actual arclength chart. -/
theorem native_maximal_arclength_weak_pairing
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) {R S : ℝ}
    (hR0 : 0 < R) (hR : R ≤ innerRadius K) (hRS : R ≤ S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K
      (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (phi : Spatial → RealForm) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ tubeArclengthSpatialRegion K c R) :
    let U := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let G := wholeRegularCoverL2Map K hn ell z₀ b hR g -
      regularLongitudeMultiplier K R beta hbeta B hB U
    Integrable (fun v => ⟪regularArclengthL2 K c R G v, phi v⟫_ℝ) volume ∧
    Integrable (fun v => ⟪regularArclengthL2 K c R U v,
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i))⟫_ℝ) volume ∧
    (∫ v, ⟪regularArclengthL2 K c R G v, phi v⟫_ℝ) =
    (∫ v, ⟪regularArclengthL2 K c R U v,
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i))⟫_ℝ) := by
  exact regularArclengthWeak_transport K c hR
    (wholeRegularCoverL2Map K hn ell z₀ b hR u)
    (wholeRegularCoverL2Map K hn ell z₀ b hR g -
      regularLongitudeMultiplier K R beta hbeta B hB
        (wholeRegularCoverL2Map K hn ell z₀ b hR u))
    (by
      intro F hF hFc hFs
      exact maximalHessian_regularSource_principal_pairing K hn ell z₀ b hR hRS
        A hA hreg q hcompat beta hbeta hcollar B hB u g hw F hF hFc hFs hR0)
    phi hphi hc hs

end KnotHolonomy.Dots.Development.FixedConeBridge
