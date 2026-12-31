import KnotHolonomy.Dots.Development.FixedConeBridge.NativeArclengthWeak
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialWeakRegularity

/-! Local H¹ regularity for the actual native maximal graph, on a compatible
rational cover. The coefficient bound is derived from the smooth longitude form.
The cone exponent is still the fixed integer n and n*q=ell remains explicit;
this is not the all-real holonomy or maximal=minimal theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone EuclideanDirac
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- A bound supplied by actual smoothness on the compact longitude circle. -/
def nativeLongitudeBound (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) : ℝ :=
  (regularLongitudeCoefficient_bounded K beta hbeta).choose

theorem nativeLongitudeBound_nonneg (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    0 ≤ nativeLongitudeBound K beta hbeta :=
  (regularLongitudeCoefficient_bounded K beta hbeta).choose_spec.1

theorem nativeLongitudeBound_spec (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ nativeLongitudeBound K beta hbeta :=
  (regularLongitudeCoefficient_bounded K beta hbeta).choose_spec.2

/-- The actual native maximal graph supplies the original Cartesian L² value,
its existing Bessel H¹ representative, the exact localized principal output,
and the energy bound. There is no regularity or weak-equation input. -/
theorem native_maximal_arclength_local_H1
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
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K
      (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (chi : 𝓢(Spatial, ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R) :
    let U := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let G := wholeRegularCoverL2Map K hn ell z₀ b hR g -
      regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
        (nativeLongitudeBound_spec K beta hbeta) U
    let Uc := complexifyRealL2 (regularArclengthL2 K c R U)
    let Gc := complexifyRealL2 (regularArclengthL2 K c R G)
    ∃ v : SpatialH1,
      EuclideanDerivatives.value v = schwartzL2Product (realSchwartz chi) Uc ∧
      spatialH1Operator v = schwartzL2Product (realSchwartz chi) Gc +
        cutoffCommutator (realSchwartz chi) Uc ∧
      ‖v‖ ≤ ‖schwartzL2Product (realSchwartz chi) Uc‖ +
        (2 * Real.pi)⁻¹ * ‖schwartzL2Product (realSchwartz chi) Gc +
          cutoffCommutator (realSchwartz chi) Uc‖ := by
  dsimp only
  apply spatial_weak_local_H1 (tubeArclengthSpatialRegion K c R) _ _ ?_ chi hc hs
  intro phi hphi hpc hps
  exact (native_maximal_arclength_weak_pairing K hn ell z₀ b c hR0 hR hRS
    A hA hreg q hcompat beta hbeta hcollar
    (nativeLongitudeBound K beta hbeta) (nativeLongitudeBound_spec K beta hbeta)
    u g hw phi hphi hpc hps).2.2

/-- Actual local H¹ regularity at every point of the Cartesian cover chart,
including the removed normal axis after the proved weak-axis transport. The
nontrivial compact cutoff is constructed from the open chart region. -/
theorem native_maximal_arclength_H1_at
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
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K
      (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (x : Spatial) (hx : x ∈ tubeArclengthSpatialRegion K c R) :
    let U := wholeRegularCoverL2Map K hn ell z₀ b hR u
    ∃ chi : 𝓢(Spatial, ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      tsupport chi ⊆ tubeArclengthSpatialRegion K c R ∧
      (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1) ∧
      ∃ v : SpatialH1,
        EuclideanDerivatives.value v = schwartzL2Product (realSchwartz chi)
          (complexifyRealL2 (regularArclengthL2 K c R U)) := by
  obtain ⟨chi,hc,hs,h1,_⟩ := exists_spatial_local_cutoff
    (tubeArclengthSpatialRegion K c R) (tubeArclengthSpatialRegion_isOpen K c R) x hx
  obtain ⟨v,hv,_,_⟩ := native_maximal_arclength_local_H1 K hn ell z₀ b c hR0 hR hRS
    A hA hreg q hcompat beta hbeta hcollar u g hw chi hc hs
  exact ⟨chi,hc,hs,h1,v,hv⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
