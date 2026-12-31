import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialWeakPairing
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialLocalCutoff

/-! An actual L² weak pair, tested by real smooth compact fields, supplies the
localized distribution equation and the existing spatial Bessel H¹ carrier.
The compact cutoff and chart support remain explicit geometric inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- Directional differentiation commutes with the actual real scalar inclusion. -/
theorem realSchwartz_derivative (m : Spatial) (f : 𝓢(Spatial, ℝ)) :
    ∂_{m} (realSchwartz f) = realSchwartz (∂_{m} f) := by
  ext x
  change fderiv ℝ (fun y => Complex.ofRealCLM (f y)) x m =
    Complex.ofRealCLM (fderiv ℝ f x m)
  exact congrArg (fun L : Spatial →L[ℝ] ℂ => L m)
    ((Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv)

/-- Equality of the actual Bochner pairings under physical complexification. -/
theorem complexifyRealL2_real_test (U : RealSpatialL2) (f : 𝓢(Spatial, ℝ)) :
    (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) (realSchwartz f) =
      realEmbedding (∫ x, f x • U x) := by
  have hi : Integrable (fun x => f x • U x) :=
    memLp_one_iff_integrable.mp ((f.memLp 2 volume).smul (Lp.memLp U))
  rw [Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, realEmbedding (f x • U x) := by
      apply integral_congr_ae
      filter_upwards [complexifyRealL2_ae U] with x hx
      rw [hx, map_smul, realSchwartz_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (f x) (realEmbedding (U x))).symm
    _ = _ := realEmbedding.toContinuousLinearMap.integral_comp_comm hi

/-- Every real compact scalar Schwartz test satisfies the literal complex
spatial-distribution equation; this is derived from the real vector tests. -/
theorem spatial_weak_real_distribution_test (Ω : Set Spatial) (U G : RealSpatialL2)
    (hw : SpatialWeakPairing Ω U G) (f : 𝓢(Spatial, ℝ))
    (hc : HasCompactSupport (f : Spatial → ℝ)) (hs : tsupport f ⊆ Ω) :
    spatialDistributionDirac (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) (realSchwartz f) =
      (complexifyRealL2 G : 𝓢'(Spatial, ComplexForm)) (realSchwartz f) := by
  rw [complexifyRealL2_real_test, real_scalar_weak_identity Ω U G hw f hc hs]
  simp only [spatialDistributionDirac, sum_apply, distributionPost_apply,
    TemperedDistribution.lineDerivOp_apply_apply, realSchwartz_derivative,
    map_neg, complexifyRealL2_real_test, spatialCoefficient,
    complexClifford_realEmbedding, map_sum, Finset.sum_neg_distrib]


/-- Real tests span every genuine compact complex scalar Schwartz test.
No density assertion or regularity assumption is inserted here. -/
theorem spatial_weak_distribution_test (Ω : Set Spatial) (U G : RealSpatialL2)
    (hw : SpatialWeakPairing Ω U G) (psi : 𝓢(Spatial, ℂ))
    (hc : HasCompactSupport (psi : Spatial → ℂ)) (hs : tsupport psi ⊆ Ω) :
    spatialDistributionDirac (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm)) psi =
      (complexifyRealL2 G : 𝓢'(Spatial, ComplexForm)) psi := by
  let fr : 𝓢(Spatial, ℝ) := psi.postcompCLM Complex.reCLM
  let fi : 𝓢(Spatial, ℝ) := psi.postcompCLM Complex.imCLM
  have hcr : HasCompactSupport (fr : Spatial → ℝ) := by
    change HasCompactSupport (fun x : Spatial => (psi x).re)
    exact hc.comp_left (g := Complex.re) rfl
  have hci : HasCompactSupport (fi : Spatial → ℝ) := by
    change HasCompactSupport (fun x : Spatial => (psi x).im)
    exact hc.comp_left (g := Complex.im) rfl
  have hsr : tsupport fr ⊆ tsupport psi := by
    apply closure_mono
    intro x hx
    change (psi x).re ≠ 0 at hx
    change psi x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl)
  have hsi : tsupport fi ⊆ tsupport psi := by
    apply closure_mono
    intro x hx
    change (psi x).im ≠ 0 at hx
    change psi x ≠ 0
    intro hz
    exact hx (by rw [hz]; rfl)
  have he : psi = realSchwartz fr + Complex.I • realSchwartz fi := by
    ext x
    change psi x = ((psi x).re : ℂ) + Complex.I * ((psi x).im : ℂ)
    rw [mul_comm]
    exact (Complex.re_add_im (psi x)).symm
  rw [he]
  simp only [map_add, map_smul]
  rw [spatial_weak_real_distribution_test Ω U G hw fr hcr (hsr.trans hs),
    spatial_weak_real_distribution_test Ω U G hw fi hci (hsi.trans hs)]

/-- The original real weak equation supplies the localized distribution input
required by the existing elliptic theorem. -/
theorem spatial_weak_localized_distribution (Ω : Set Spatial) (U G : RealSpatialL2)
    (hw : SpatialWeakPairing Ω U G) (chi : 𝓢(Spatial, ℝ))
    (hc : HasCompactSupport (chi : Spatial → ℝ)) (hs : tsupport chi ⊆ Ω) :
    TemperedDistribution.smulLeftCLM ComplexForm (realSchwartz chi)
      (spatialDistributionDirac (complexifyRealL2 U : 𝓢'(Spatial, ComplexForm))) =
      (schwartzL2Product (realSchwartz chi) (complexifyRealL2 G) :
        𝓢'(Spatial, ComplexForm)) := by
  rw [schwartzL2Product_distribution]
  ext psi : 1
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  let test := SchwartzMap.smulLeftCLM ℂ (realSchwartz chi) psi
  have htest : (test : Spatial → ℂ) = fun x => (chi x : ℂ) * psi x := by
    ext x
    simp [test, SchwartzMap.smulLeftCLM_apply_apply
      (by fun_prop : (realSchwartz chi : Spatial → ℂ).HasTemperateGrowth)]
  apply spatial_weak_distribution_test Ω U G hw test
  · rw [htest]
    exact (hc.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).mul_right
  · rw [htest]
    refine (tsupport_mul_subset_left (f := fun x => (chi x : ℂ)) (g := psi)).trans ?_
    have he : tsupport (fun x => (chi x : ℂ)) ⊆ tsupport chi := by
      apply closure_mono
      intro x hx
      change (chi x : ℂ) ≠ 0 at hx
      change chi x ≠ 0
      intro hz
      exact hx (by rw [hz]; rfl)
    exact he.trans hs

/-- A compact localization of the actual real weak pair belongs to the existing
spatial Bessel H¹ space, with its literal L² value, operator output, and estimate. -/
theorem spatial_weak_local_H1 (Ω : Set Spatial) (U G : RealSpatialL2)
    (hw : SpatialWeakPairing Ω U G) (chi : 𝓢(Spatial, ℝ))
    (hc : HasCompactSupport (chi : Spatial → ℝ)) (hs : tsupport chi ⊆ Ω) :
    ∃ v : SpatialH1,
      EuclideanDerivatives.value v = schwartzL2Product (realSchwartz chi) (complexifyRealL2 U) ∧
      spatialH1Operator v = schwartzL2Product (realSchwartz chi) (complexifyRealL2 G) +
        cutoffCommutator (realSchwartz chi) (complexifyRealL2 U) ∧
      ‖v‖ ≤ ‖schwartzL2Product (realSchwartz chi) (complexifyRealL2 U)‖ +
        (2 * Real.pi)⁻¹ * ‖schwartzL2Product (realSchwartz chi) (complexifyRealL2 G) +
          cutoffCommutator (realSchwartz chi) (complexifyRealL2 U)‖ :=
  localized_distribution_H1 (realSchwartz chi) (complexifyRealL2 U)
    (schwartzL2Product (realSchwartz chi) (complexifyRealL2 G))
    (spatial_weak_localized_distribution Ω U G hw chi hc hs)

/-- The weak field has an actual H¹ representative after a cutoff equal to
one near any specified point of the actual open set. -/
theorem spatial_weak_H1_at (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (U G : RealSpatialL2) (hw : SpatialWeakPairing Ω U G)
    (x : Spatial) (hx : x ∈ Ω) :
    ∃ chi : 𝓢(Spatial, ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      tsupport chi ⊆ Ω ∧ (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1) ∧
      ∃ v : SpatialH1,
        EuclideanDerivatives.value v = schwartzL2Product (realSchwartz chi) (complexifyRealL2 U) := by
  obtain ⟨chi,hc,hs,h1,_⟩ := exists_spatial_local_cutoff Ω hΩ x hx
  obtain ⟨v,hv,_,_⟩ := spatial_weak_local_H1 Ω U G hw chi hc hs
  exact ⟨chi,hc,hs,h1,v,hv⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
