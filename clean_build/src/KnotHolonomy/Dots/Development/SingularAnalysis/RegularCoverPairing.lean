import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverL2

/-! Actual physical pairing transport, including the native tube restriction
and the one finite covering degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Exact real physical pairing for the actual variable fiber transformation. -/
theorem regularCoverFiberMap_inner (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) (u v : RealForm) :
    ⟪regularCoverFiberMap K n ell z₀ x u, regularCoverFiberMap K n ell z₀ x v⟫_ℝ = ⟪u,v⟫_ℝ := by
  let e : RealForm →ₗᵢ[ℝ] RealForm := {
    toLinearMap := (regularCoverFiberMap K n ell z₀ x).toLinearMap
    norm_map' := regularCoverFiberMap_norm K hn ell z₀ x hx }
  exact e.inner_map_map u v

/-- Pairing transport is computed against the genuine restricted native cone volume. -/
theorem regularCoverL2Map_inner (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u v : H K (n : ℝ)) :
    ⟪regularCoverL2Map K hn ell z₀ b hR u, regularCoverL2Map K hn ell z₀ b hR v⟫_ℝ =
      (n : ℝ) * ∫ p in complementTubeBall K R, ⟪u p,v p⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := by
  rw [L2.inner_def]
  have he : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      regularCoverL2Map K hn ell z₀ b hR v x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪u (nativeTubeCoveredParam K n x),v (nativeTubeCoveredParam K n x)⟫_ℝ) := by
    filter_upwards [regularCoverLift_ae K hn ell z₀ b hR u,
      regularCoverLift_ae K hn ell z₀ b hR v, regularOpenSourceMeasure_ae_radius K hR]
      with x hu hv hx
    change ⟪regularCoverLift K hn ell z₀ b hR u x,regularCoverLift K hn ell z₀ b hR v x⟫_ℝ = _
    rw [hu,hv]
    exact regularCoverFiberMap_inner K hn ell z₀ x (hx.le.trans hR) _ _
  rw [integral_congr_ae he]
  have hm : AEStronglyMeasurable (fun p => ⟪u p,v p⟫_ℝ)
      (Measure.map (nativeTubeCoveredParam K n) (regularOpenSourceMeasure K R)) := by
    rw [nativeTubeCoveredParam_map K hn b hR]
    exact (((Lp.memLp u).restrict _).aestronglyMeasurable.inner
      ((Lp.memLp v).restrict _).aestronglyMeasurable).smul_measure _
  rw [← integral_map (nativeTubeCoveredParam_contMDiff K n).continuous.measurable.aemeasurable hm,
    nativeTubeCoveredParam_map K hn b hR, integral_smul_measure]
  simp

/-- If one true H representative vanishes a.e. off the tube, the same formula
is n times the full native H pairing. -/
theorem regularCoverL2Map_inner_supported (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u v : H K (n : ℝ))
    (hv : ∀ᵐ p ∂patchedConeMeasure K (n : ℝ), p ∉ complementTubeBall K R → v p = 0) :
    ⟪regularCoverL2Map K hn ell z₀ b hR u, regularCoverL2Map K hn ell z₀ b hR v⟫_ℝ =
      (n : ℝ) * ⟪u,v⟫_ℝ := by
  rw [regularCoverL2Map_inner K hn ell z₀ b hR, L2.inner_def]
  congr 1
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hv] with p hp
  intro h
  rw [hp h, inner_zero_right]

/-- The a.e. support of the actual native toH class follows from the literal
physical coefficient support; no representative is silently replaced. -/
theorem toH_vanish_off (K : Representative) (nu : ℝ) (z₀ : Circle) (u : NativeField K)
    (hu : NativeMemL2 K nu z₀ u) (s : Set (Complement K))
    (hs : Function.support (fieldCoordinates K nu z₀ u) ⊆ s) :
    ∀ᵐ p ∂patchedConeMeasure K nu, p ∉ s → toH K nu z₀ u hu p = 0 := by
  filter_upwards [toH_ae K nu z₀ u hu] with p hp
  intro hn
  rw [hp]
  exact notMem_support.mp (fun hm => hn (hs hm))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
