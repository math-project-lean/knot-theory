import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialRealCompactGraphApproximation
import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthPairingTransport
import KnotHolonomy.Dots.Development.SingularAnalysis.ArclengthTestDifferential
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceTestOutput

/-!
# Actual inverse arclength transport of compact spatial graph approximants

The supplied literal pullback is a contraction on the genuine L2 spaces.  Its
Hilbert adjoint is therefore a continuous inverse extension.  The exact supplied
pairing formula identifies that adjoint with the actual zero-extended source
test, and with its actual principal output, for every supported compact smooth
spatial test.  These identities transport genuine graph sequences back to the
regular source without asserting a new native-domain admission.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open KnotHolonomy.Dots.Development.EuclideanDirac
open SphereIntegration ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

private theorem arclength_indicator_comp_congr (K : Representative) (c : Circle) (R : ℝ)
    {F G : Source → RealForm} (h : F =ᵐ[regularTubeSourceMeasure K R] G) :
    (tubeArclengthSpatialRegion K c R).indicator
        (F ∘ (tubeArclengthSpatialChart K c).symm) =ᵐ[volume]
      (tubeArclengthSpatialRegion K c R).indicator
        (G ∘ (tubeArclengthSpatialChart K c).symm) := by
  apply (ae_eq_restrict_iff_indicator_ae_eq
    (tubeArclengthSpatialRegion_isOpen K c R).measurableSet).mp
  exact (tubeArclengthSpatialChart_measurePreserving K c R).quasiMeasurePreserving.ae_eq_comp
    h.restrict

/-- The existing actual chart pullback is genuinely linear on L2 classes. -/
def regularArclengthPullbackLinear (K : Representative) (c : Circle) (R : ℝ) :
    WholeRegularSourceL2 K R →ₗ[ℝ] Lp RealForm 2 (volume : Measure Spatial) where
  toFun := regularArclengthL2 K c R
  map_add' U V := by
    apply Lp.ext
    have hab := arclength_indicator_comp_congr K c R (Lp.coeFn_add U V)
    filter_upwards [regularArclengthL2_ae K c R (U + V),
      Lp.coeFn_add (regularArclengthL2 K c R U) (regularArclengthL2 K c R V),
      regularArclengthL2_ae K c R U, regularArclengthL2_ae K c R V, hab]
      with x hsum hout hu hv habx
    rw [hsum, hout, Pi.add_apply, hu, hv]
    by_cases hx : x ∈ tubeArclengthSpatialRegion K c R
    · simpa only [regularArclengthFunction, indicator_of_mem hx, comp_apply,
        Pi.add_apply] using habx
    · simp only [regularArclengthFunction, indicator_of_notMem hx, add_zero]
  map_smul' a U := by
    apply Lp.ext
    have hsm := arclength_indicator_comp_congr K c R (Lp.coeFn_smul a U)
    filter_upwards [regularArclengthL2_ae K c R (a • U),
      Lp.coeFn_smul a (regularArclengthL2 K c R U),
      regularArclengthL2_ae K c R U, hsm] with x hin hout hu hsmx
    change regularArclengthL2 K c R (a • U) x =
      (a • regularArclengthL2 K c R U) x
    rw [hin, hout, Pi.smul_apply, hu]
    by_cases hx : x ∈ tubeArclengthSpatialRegion K c R
    · simpa only [regularArclengthFunction, indicator_of_mem hx, comp_apply,
        Pi.smul_apply] using hsmx
    · simp only [regularArclengthFunction, indicator_of_notMem hx, smul_zero]

/-- Actual contractive source-to-Spatial L2 transport, with no abstract map input. -/
def regularArclengthPullbackCLM (K : Representative) (c : Circle) (R : ℝ) :
    WholeRegularSourceL2 K R →L[ℝ] Lp RealForm 2 (volume : Measure Spatial) :=
  (regularArclengthPullbackLinear K c R).mkContinuous 1
    (fun U => by
      change ‖regularArclengthL2 K c R U‖ ≤ 1 * ‖U‖
      simpa using regularArclengthL2_norm_le K c R U)

@[simp] theorem regularArclengthPullbackCLM_apply (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) :
    regularArclengthPullbackCLM K c R U = regularArclengthL2 K c R U := rfl

theorem regularArclengthPullbackCLM_norm_le (K : Representative) (c : Circle) (R : ℝ) :
    ‖regularArclengthPullbackCLM K c R‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  simpa using regularArclengthL2_norm_le K c R U

/-- Continuous inverse chart extension, specified by the genuine Hilbert adjoint.
The following theorem identifies it with the literal supported source functions. -/
def regularArclengthExtensionL2 (K : Representative) (c : Circle) (R : ℝ) :
    Lp RealForm 2 (volume : Measure Spatial) →L[ℝ] WholeRegularSourceL2 K R :=
  ContinuousLinearMap.adjoint (regularArclengthPullbackCLM K c R)

theorem regularArclengthExtensionL2_norm_le (K : Representative) (c : Circle) (R : ℝ) :
    ‖regularArclengthExtensionL2 K c R‖ ≤ 1 := by
  change ‖ContinuousLinearMap.adjoint (regularArclengthPullbackCLM K c R)‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  exact regularArclengthPullbackCLM_norm_le K c R

/-- The adjoint is the actual zero-extended source class whenever the genuine
source representative and its literal chart identity are supplied. -/
theorem regularArclengthExtensionL2_toLp (K : Representative) (c : Circle) (R : ℝ)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R))
    (hs : tsupport F ⊆ (tubeArclengthSpatialChart K c).source)
    (phi : Spatial → RealForm) (hphi : MemLp phi 2 (volume : Measure Spatial))
    (he : ∀ v ∈ tubeArclengthSpatialRegion K c R,
      F ((tubeArclengthSpatialChart K c).symm v) = phi v) :
    regularArclengthExtensionL2 K c R (hphi.toLp phi) = hF.toLp F := by
  apply ext_inner_left ℝ
  intro U
  change ⟪U, ContinuousLinearMap.adjoint (regularArclengthPullbackCLM K c R)
    (hphi.toLp phi)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    ⟪regularArclengthPullbackCLM K c R U, hphi.toLp phi⟫_ℝ =
        ∫ v, ⟪regularArclengthL2 K c R U v, phi v⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hphi.coeFn_toLp] with v hv
      rw [hv]
      rfl
    _ = ⟪U, hF.toLp F⟫_ℝ := (regularArclengthL2_pairing K c R U F hF hs phi he).2

/-- The actual zero-extended compact test value in whole regular-source L2. -/
def arclengthSchwartzSourceValue (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) : WholeRegularSourceL2 K R :=
  (regularWholeSourceCompactTest_memLp K hR (regularArclengthTest K c f)
    (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
    (regularArclengthTest_hasCompactSupport K c f hc ht)).toLp (regularArclengthTest K c f)

/-- The actual differentiated principal output of that same compact source test. -/
def arclengthSchwartzSourceOutput (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) : WholeRegularSourceL2 K R :=
  (regularSourceRows_memLp K hR 0 contMDiff_const (regularArclengthTest K c f)
    (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
    (regularArclengthTest_hasCompactSupport K c f hc ht)).toLp
      (regularSourceRows K 0 (regularArclengthTest K c f))

theorem arclengthSchwartzSourceValue_ae (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) :
    arclengthSchwartzSourceValue K c hR f hc ht =ᵐ[regularTubeSourceMeasure K R]
      regularArclengthTest K c f :=
  (regularWholeSourceCompactTest_memLp K hR (regularArclengthTest K c f)
    (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
    (regularArclengthTest_hasCompactSupport K c f hc ht)).coeFn_toLp

theorem arclengthSchwartzSourceOutput_ae (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) :
    arclengthSchwartzSourceOutput K c hR f hc ht =ᵐ[regularTubeSourceMeasure K R]
      regularSourceRows K 0 (regularArclengthTest K c f) :=
  (regularSourceRows_memLp K hR 0 contMDiff_const (regularArclengthTest K c f)
    (regularArclengthTest_contMDiff K c f f.smooth' hc ht)
    (regularArclengthTest_hasCompactSupport K c f hc ht)).coeFn_toLp

/-- The continuous extension equals the literal source test value, not merely
an unnamed weak representative. -/
theorem arclengthSchwartzSourceValue_eq_extension (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) :
    arclengthSchwartzSourceValue K c hR f hc ht =
      regularArclengthExtensionL2 K c R (f.toLp 2 volume) := by
  symm
  apply regularArclengthExtensionL2_toLp K c R
    (regularArclengthTest K c f) _ (regularArclengthTest_tsupport_source K c f hc ht)
    f (f.memLp 2 volume)
  intro v hv
  apply regularArclengthTest_symm K c f v
  rw [tubeArclengthSpatialChart_target]
  exact hv.1

/-- The same continuous extension transports the literal principal derivative. -/
theorem arclengthSchwartzSourceOutput_eq_extension (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : 𝓢(Spatial, RealForm))
    (hc : HasCompactSupport (f : Spatial → RealForm))
    (ht : tsupport f ⊆ (tubeArclengthSpatialChart K c).target) :
    arclengthSchwartzSourceOutput K c hR f hc ht =
      regularArclengthExtensionL2 K c R (spatialRealSchwartzOutput f) := by
  symm
  apply regularArclengthExtensionL2_toLp K c R
    (regularSourceRows K 0 (regularArclengthTest K c f)) _
    ((regularSourceRows_tsupport K 0 (regularArclengthTest K c f)).trans
      (regularArclengthTest_tsupport_source K c f hc ht))
    (spatialRealSchwartzDifferential f) ((spatialRealSchwartzDifferential f).memLp 2 volume)
  intro v hv
  rw [spatialRealSchwartzDifferential_apply]
  apply regularArclengthTest_principal K c f f.smooth' hc ht v
  rw [tubeArclengthSpatialChart_target]
  exact hv.1

/-- A genuine Cartesian compact graph sequence converges in both actual source
classes after inverse arclength transport. -/
theorem arclength_compact_graph_tendsto (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (f : ℕ → 𝓢(Spatial, RealForm))
    (hc : ∀ k, HasCompactSupport (f k : Spatial → RealForm))
    (ht : ∀ k, tsupport (f k) ⊆ (tubeArclengthSpatialChart K c).target)
    (U G : Lp RealForm 2 (volume : Measure Spatial))
    (hfg : Tendsto (fun k => ((f k).toLp 2 volume, spatialRealSchwartzOutput (f k)))
      atTop (𝓝 (U, G))) :
    Tendsto (fun k => (arclengthSchwartzSourceValue K c hR (f k) (hc k) (ht k),
      arclengthSchwartzSourceOutput K c hR (f k) (hc k) (ht k))) atTop
      (𝓝 (regularArclengthExtensionL2 K c R U, regularArclengthExtensionL2 K c R G)) := by
  have hh : Continuous (fun p : Lp RealForm 2 (volume : Measure Spatial) ×
      Lp RealForm 2 (volume : Measure Spatial) =>
      (regularArclengthExtensionL2 K c R p.1, regularArclengthExtensionL2 K c R p.2)) := by
    fun_prop
  have h := (hh.tendsto _).comp hfg
  simpa only [comp_def, arclengthSchwartzSourceValue_eq_extension,
    arclengthSchwartzSourceOutput_eq_extension] using h

/-- Actual compact source graph approximants supplied by the proved H1 density,
with a fixed compact Spatial support inside the genuine arclength chart. -/
theorem exists_arclength_source_compact_graph_sequence (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) (chi : 𝓢(Spatial, ℂ))
    (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target) (v : SpatialH1) :
    ∃ (f : ℕ → 𝓢(Spatial, RealForm))
      (hc : ∀ k, HasCompactSupport (f k : Spatial → RealForm))
      (hft : ∀ k, tsupport (f k) ⊆ (tubeArclengthSpatialChart K c).target),
      (∀ k, tsupport (f k) ⊆ tsupport chi) ∧
      Tendsto (fun k => (arclengthSchwartzSourceValue K c hR (f k) (hc k) (hft k),
        arclengthSchwartzSourceOutput K c hR (f k) (hc k) (hft k))) atTop
        (𝓝 (regularArclengthExtensionL2 K c R
          (spatialRealRecoveryL2 (schwartzL2Product chi (EuclideanDerivatives.value v))),
          regularArclengthExtensionL2 K c R
          (spatialRealRecoveryL2 (schwartzL2Product chi (spatialH1Operator v) +
            cutoffCommutator chi (EuclideanDerivatives.value v))))) := by
  obtain ⟨f, hc, hfs, hfg⟩ := exists_spatial_real_compact_graph_sequence chi hchi v
  let hft := fun k => (hfs k).trans ht
  exact ⟨f, hc, hft, hfs, arclength_compact_graph_tendsto K c hR f hc hft _ _ hfg⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
