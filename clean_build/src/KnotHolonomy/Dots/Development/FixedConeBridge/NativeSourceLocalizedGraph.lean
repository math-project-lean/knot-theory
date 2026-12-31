import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAveragedAxisDescent
import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarLocalization

/-! Concrete source-space localization of the actual native minimal graph.
Both the localized value and the literal full operator output are identified;
the smooth longitudinal term cancels by its proved scalar commutation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.EuclideanDirac
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

theorem arclengthRegion_target_subset (K : Representative) (c : Circle) (R : ℝ) :
    tubeArclengthSpatialRegion K c R ⊆ (tubeArclengthSpatialChart K c).target := by
  intro x hx
  rw [tubeArclengthSpatialChart_target]
  exact hx.1

/-- The actual smooth longitudinal multiplier commutes with the scalar
constructed from the same arclength cutoff. -/
theorem arclengthSourceScalarMultiplier_longitude (K : Representative) (c : Circle) (R : ℝ)
    (phi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (phi : Spatial → ℝ))
    (ht : tsupport phi ⊆ (tubeArclengthSpatialChart K c).target)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (U : WholeRegularSourceL2 K R) :
    arclengthSourceScalarMultiplier K c R phi hc ht (smoothLongitudeMultiplier K R beta hbeta U) =
      smoothLongitudeMultiplier K R beta hbeta (arclengthSourceScalarMultiplier K c R phi hc ht U) := by
  apply Lp.ext
  filter_upwards [arclengthSourceScalarMultiplier_ae K c R phi hc ht
      (smoothLongitudeMultiplier K R beta hbeta U),
    regularLongitudeMultiplier_ae K R beta hbeta (nativeLongitudeBound K beta hbeta)
      (nativeLongitudeBound_spec K beta hbeta) U,
    regularLongitudeMultiplier_ae K R beta hbeta (nativeLongitudeBound K beta hbeta)
      (nativeLongitudeBound_spec K beta hbeta) (arclengthSourceScalarMultiplier K c R phi hc ht U),
    arclengthSourceScalarMultiplier_ae K c R phi hc ht U] with x hl hb hr hu
  dsimp only [smoothLongitudeMultiplier] at hl ⊢
  rw [hl,hb,hr,hu]
  exact (map_smul (regularLongitudeActionCLM (regularLongitudeCoefficient K beta x.1))
    (arclengthSourceScalar K c phi x) (U x)).symm

/-- Exact source localization of the double-cutoff value, for arbitrary
whole-source data. -/
theorem arclength_double_cutoff_value (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (U : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product (realSchwartz eta)
        (schwartzL2Product (realSchwartz chi) (complexifyRealL2 (regularArclengthL2 K c R U))))) =
      arclengthSourceScalarMultiplier K c R eta hec het
        (arclengthSourceScalarMultiplier K c R chi hc ht U) := by
  rw [spatialRealRecoveryL2_real_product,spatialRealRecoveryL2_real_product,
    spatialRealRecoveryL2_complexify,← regularArclengthL2_scalar K c R chi hc ht U,
    regularArclengthExtensionL2_scalar]

/-- Exact source localization of the principal operator output after both
cutoffs, including both derivative commutators. -/
theorem arclength_double_cutoff_principal_output (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (U G : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product (realSchwartz eta)
        (schwartzL2Product (realSchwartz chi) (complexifyRealL2 (regularArclengthL2 K c R G)) +
          cutoffCommutator (realSchwartz chi) (complexifyRealL2 (regularArclengthL2 K c R U))) +
        cutoffCommutator (realSchwartz eta)
          (schwartzL2Product (realSchwartz chi) (complexifyRealL2 (regularArclengthL2 K c R U))))) =
      arclengthSourceScalarMultiplier K c R eta hec het
        (arclengthSourceScalarMultiplier K c R chi hc ht G +
          arclengthSourceCutoffCommutator K c R chi hc ht U) +
        arclengthSourceCutoffCommutator K c R eta hec het
          (arclengthSourceScalarMultiplier K c R chi hc ht U) := by
  simp only [map_add,spatialRealRecoveryL2_real_product,
    spatialRealRecoveryL2_cutoffCommutator,spatialRealRecoveryL2_complexify]
  rw [← regularArclengthL2_scalar K c R chi hc ht G,
    ← regularArclengthL2_cutoffCommutator K c R chi hc ht U,
    ← regularArclengthL2_scalar K c R chi hc ht U]
  rw [regularArclengthExtensionL2_scalar,regularArclengthExtensionL2_scalar,
    regularArclengthExtensionL2_cutoffCommutator]

/-- Reattaching the literal smooth longitude term cancels the subtraction
used in the Euclidean weak equation. No unproved coefficient transport is
assumed in this identity. -/
theorem arclength_double_cutoff_full_output (K : Representative) (c : Circle) (R : ℝ)
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (het : tsupport eta ⊆ (tubeArclengthSpatialChart K c).target)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (U G : WholeRegularSourceL2 K R) :
    arclengthSourceScalarMultiplier K c R eta hec het
      (arclengthSourceScalarMultiplier K c R chi hc ht
          (G - smoothLongitudeMultiplier K R beta hbeta U) +
        arclengthSourceCutoffCommutator K c R chi hc ht U) +
      arclengthSourceCutoffCommutator K c R eta hec het
        (arclengthSourceScalarMultiplier K c R chi hc ht U) +
      smoothLongitudeMultiplier K R beta hbeta
        (arclengthSourceScalarMultiplier K c R eta hec het
          (arclengthSourceScalarMultiplier K c R chi hc ht U)) =
    arclengthSourceScalarMultiplier K c R eta hec het
      (arclengthSourceScalarMultiplier K c R chi hc ht G) +
      arclengthSourceScalarMultiplier K c R eta hec het
        (arclengthSourceCutoffCommutator K c R chi hc ht U) +
      arclengthSourceCutoffCommutator K c R eta hec het
        (arclengthSourceScalarMultiplier K c R chi hc ht U) := by
  rw [map_sub,map_add,map_sub,
    arclengthSourceScalarMultiplier_longitude K c R chi hc ht,
    arclengthSourceScalarMultiplier_longitude K c R eta hec het]
  abel

/-- Actual native minimal graph membership with both components written as
literal source scalar localizations and genuine source derivative commutators.
This is the concrete input for finite arclength partition assembly. -/
theorem native_maximal_source_double_cutoff_mem_minimal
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
    (chi : 𝓢(Spatial,ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
    (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R)
    (eta : 𝓢(Spatial,ℝ)) (hec : HasCompactSupport (eta : Spatial → ℝ))
    (hes : tsupport eta ⊆ tubeArclengthSpatialRegion K c R) :
    let Sc := arclengthSourceScalarMultiplier K c R chi hc
      (hs.trans (arclengthRegion_target_subset K c R))
    let Se := arclengthSourceScalarMultiplier K c R eta hec
      (hes.trans (arclengthRegion_target_subset K c R))
    let Cc := arclengthSourceCutoffCommutator K c R chi hc
      (hs.trans (arclengthRegion_target_subset K c R))
    let Ce := arclengthSourceCutoffCommutator K c R eta hec
      (hes.trans (arclengthRegion_target_subset K c R))
    let W := wholeRegularCoverL2Map K hn ell z₀ b hR u
    let G := wholeRegularCoverL2Map K hn ell z₀ b hR g
    (nativeWholeSourceDescent K hn ell z₀ b hR (Se (Sc W)),
      nativeWholeSourceDescent K hn ell z₀ b hR (Se (Sc G) + Se (Cc W) + Ce (Sc W))) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph := by
  dsimp only
  have ht := hs.trans (arclengthRegion_target_subset K c R)
  have het := hes.trans (arclengthRegion_target_subset K c R)
  have hm := native_maximal_arclength_cutoff_mem_minimal K hn ell z₀ b c
    hR0 hR hRS A hA hreg q hcompat beta hbeta hcollar u g hw chi hc hs eta hec hes
  dsimp only at hm
  rw [arclength_double_cutoff_value K c R chi hc ht eta hec het,
    arclength_double_cutoff_principal_output K c R chi hc ht eta hec het,
    arclength_double_cutoff_full_output K c R chi hc ht eta hec het] at hm
  exact hm

end KnotHolonomy.Dots.Development.FixedConeBridge
