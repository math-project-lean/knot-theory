import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthGraphTransport
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeArclengthRegularity

/-! The actual smooth longitude coefficient supplies its own bounded multiplier.
Consequently the real H1 compact graph sequence has the literal full beta-H
source output, with no assumed regularity or graph approximation supplier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 150000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace SchwartzMap
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open KnotHolonomy.Dots.Development.EuclideanDirac
open SphereIntegration ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual smooth bounded longitude multiplier, with its bound supplied
by compact-circle smoothness rather than a new numerical hypothesis. -/
def smoothLongitudeMultiplier (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
    (nativeLongitudeBound_spec K beta hbeta)

theorem smoothLongitudeMultiplier_norm_le (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    ‖smoothLongitudeMultiplier K R beta hbeta‖ ≤ 2 * nativeLongitudeBound K beta hbeta :=
  regularLongitudeMultiplier_norm_le K R beta hbeta _
    (nativeLongitudeBound_nonneg K beta hbeta) (nativeLongitudeBound_spec K beta hbeta)

/-- The genuine full operator applied to the very same compact source test. -/
def arclengthSchwartzSourceFullOutput (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) : WholeRegularSourceL2 K R :=
  (regularSourceRows_memLp K hR beta hbeta (regularArclengthTest K c f)
    (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
    (regularArclengthTest_hasCompactSupport K c f hc ht)).toLp
      (regularSourceRows K beta (regularArclengthTest K c f))

/-- The full output is the literal principal output plus the actual multiplier. -/
theorem arclengthSchwartzSourceFullOutput_split (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) :
    arclengthSchwartzSourceFullOutput K c hR beta hbeta f hc ht =
      arclengthSchwartzSourceOutput K c hR f hc ht +
        smoothLongitudeMultiplier K R beta hbeta (arclengthSchwartzSourceValue K c hR f hc ht) := by
  simpa only [arclengthSchwartzSourceFullOutput, arclengthSchwartzSourceOutput,
    arclengthSchwartzSourceValue, smoothLongitudeMultiplier, regularSourcePrincipal_memLp] using!
    (regularSourceRows_toLp_split K hR beta hbeta
      (nativeLongitudeBound K beta hbeta) (nativeLongitudeBound_spec K beta hbeta)
      (regularArclengthTest K c f)
      (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
      (regularArclengthTest_hasCompactSupport K c f hc ht))

/-- A genuine Cartesian graph sequence yields convergence of the actual whole
source value and full beta-H output in their original L2 norm. -/
theorem arclength_full_compact_graph_tendsto (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (f : ℕ → 𝓢(Spatial, RealForm))
    (hc : ∀ k, HasCompactSupport (f k : Spatial → RealForm))
    (ht : ∀ k, tsupport (f k) ⊆ (tubeArclengthSpatialChart K c).target)
    (U G : Lp RealForm 2 (volume : Measure Spatial))
    (hfg : Tendsto (fun k => ((f k).toLp 2 volume, spatialRealSchwartzOutput (f k)))
      atTop (𝓝 (U, G))) :
    Tendsto (fun k => (arclengthSchwartzSourceValue K c hR (f k) (hc k) (ht k),
      arclengthSchwartzSourceFullOutput K c hR beta hbeta (f k) (hc k) (ht k))) atTop
      (𝓝 (regularArclengthExtensionL2 K c R U,
        regularArclengthExtensionL2 K c R G +
          smoothLongitudeMultiplier K R beta hbeta (regularArclengthExtensionL2 K c R U))) := by
  let M := smoothLongitudeMultiplier K R beta hbeta
  have hcont : Continuous (fun p : WholeRegularSourceL2 K R × WholeRegularSourceL2 K R =>
      (p.1, p.2 + M p.1)) := by fun_prop
  have h := (hcont.tendsto _).comp (arclength_compact_graph_tendsto K c hR f hc ht U G hfg)
  simpa only [comp_def, arclengthSchwartzSourceFullOutput_split, M] using! h

/-- The already proved H1 density supplies the whole actual full-source graph
sequence. Every approximant is a literal compact smooth inverse-chart test. -/
theorem exists_arclength_full_compact_graph_sequence (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target) (v : SpatialH1) :
    let U := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product chi (EuclideanDerivatives.value v)))
    let G := regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product chi (spatialH1Operator v) +
        cutoffCommutator chi (EuclideanDerivatives.value v)))
    ∃ (f : ℕ → 𝓢(Spatial, RealForm))
      (hc : ∀ k, HasCompactSupport (f k : Spatial → RealForm))
      (hft : ∀ k, tsupport (f k) ⊆ (tubeArclengthSpatialChart K c).target),
      (∀ k, tsupport (f k) ⊆ tsupport chi) ∧
      Tendsto (fun k => (arclengthSchwartzSourceValue K c hR (f k) (hc k) (hft k),
        arclengthSchwartzSourceFullOutput K c hR beta hbeta (f k) (hc k) (hft k)))
        atTop (𝓝 (U, G + smoothLongitudeMultiplier K R beta hbeta U)) := by
  obtain ⟨f, hc, hfs, hfg⟩ := exists_spatial_real_compact_graph_sequence chi hchi v
  let hft := fun k => (hfs k).trans ht
  exact ⟨f, hc, hft, hfs, arclength_full_compact_graph_tendsto K c hR beta hbeta f hc hft _ _ hfg⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
