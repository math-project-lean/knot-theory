import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthTestDifferential
import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthPairingTransport
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularPrincipalWeakReduction

/-! Actual weak principal equations transport to ordinary Cartesian Spatial
volume through constructed compact tests, including the normal axis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The existing full-source principal weak equation yields the exact ordinary
Cartesian weak equation for every genuine compact test inside the actual chart. -/
theorem regularArclengthWeak_transport (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (U G : WholeRegularSourceL2 K R)
    (hw : ∀ (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
      (hc : HasCompactSupport F), tsupport F ⊆ {x : Source | ‖x.2‖ < R} →
      ⟪G,(regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F⟫_ℝ =
      ⟪U,(regularSourcePrincipal_memLp K hR F hF hc).toLp (regularSourceRows K 0 F)⟫_ℝ)
    (phi : Spatial → RealForm) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ tubeArclengthSpatialRegion K c R) :
    Integrable (fun v => ⟪regularArclengthL2 K c R G v,phi v⟫_ℝ) volume ∧
    Integrable (fun v => ⟪regularArclengthL2 K c R U v,
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i))⟫_ℝ) volume ∧
    (∫ v, ⟪regularArclengthL2 K c R G v,phi v⟫_ℝ) =
    (∫ v, ⟪regularArclengthL2 K c R U v,
      ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i))⟫_ℝ) := by
  have ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target := by
    intro v hv
    rw [tubeArclengthSpatialChart_target]
    exact (hs hv).1
  have hr (v : Spatial) (hv : v ∈ tubeArclengthSpatialRegion K c R) :
      v ∈ (tubeArclengthSpatialChart K c).target := by
    rw [tubeArclengthSpatialChart_target]
    exact hv.1
  let F := regularArclengthTest K c phi
  have hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F := regularArclengthTest_contMDiff K c phi hphi hc ht
  have hFc : HasCompactSupport F := regularArclengthTest_hasCompactSupport K c phi hc ht
  have hFs : tsupport F ⊆ (tubeArclengthSpatialChart K c).source :=
    regularArclengthTest_tsupport_source K c phi hc ht
  have hFr : tsupport F ⊆ {x : Source | ‖x.2‖ < R} := regularArclengthTest_tsupport_radius K c R phi hc hs
  obtain ⟨hl,hel⟩ := regularArclengthL2_pairing K c R G F
    (regularWholeSourceCompactTest_memLp K hR F hF hFc) hFs phi
    (fun v hv => regularArclengthTest_symm K c phi v (hr v hv))
  obtain ⟨hd,hed⟩ := regularArclengthL2_pairing K c R U (regularSourceRows K 0 F)
    (regularSourcePrincipal_memLp K hR F hF hFc) ((regularSourceRows_tsupport K 0 F).trans hFs)
    (fun v => ∑ i : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (fun v hv => regularArclengthTest_principal K c phi hphi hc ht v (hr v hv))
  exact ⟨hl,hd,hel.trans ((hw F hF hFc hFr).trans hed.symm)⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
