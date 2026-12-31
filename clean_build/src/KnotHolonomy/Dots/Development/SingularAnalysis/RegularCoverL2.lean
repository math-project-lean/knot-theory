import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverMemLp

/-! A genuine bounded linear lift from the fixed native Hilbert space to the
regular-cover L2 carrier. It restricts the global field to the actual smaller tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual regular-source L2 carrier, independent of the auxiliary holonomy. -/
abbrev RegularSourceL2 (K : Representative) (R : ℝ) :=
  Lp RealForm 2 (regularOpenSourceMeasure K R)

/-- Full physical covector and SU2 lift of a genuine native L2 class. -/
def regularCoverLift (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) : RegularSourceL2 K R :=
  (regularCoverFunction_memLp K hn ell z₀ b hR (Lp.memLp u)).toLp
    (regularCoverFunction K n ell z₀ u)

theorem regularCoverLift_ae (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) :
    (regularCoverLift K hn ell z₀ b hR u : nativeTubeSourceOpen K → RealForm) =ᵐ[
      regularOpenSourceMeasure K R] regularCoverFunction K n ell z₀ u :=
  MemLp.coeFn_toLp _

/-- The norm formula uses the actual restricted native L2 norm and one square-root degree factor. -/
theorem regularCoverLift_norm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) :
    ‖regularCoverLift K hn ell z₀ b hR u‖ = Real.sqrt (n : ℝ) *
      (eLpNorm u 2 ((patchedConeMeasure K (n : ℝ)).restrict (complementTubeBall K R))).toReal := by
  rw [regularCoverLift, Lp.norm_toLp, regularCoverFunction_eLpNorm K hn ell z₀ b hR (Lp.memLp u),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  congr 1
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Global-to-local norm bound; no injectivity on fields supported outside the tube is asserted. -/
theorem regularCoverLift_norm_le (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) :
    ‖regularCoverLift K hn ell z₀ b hR u‖ ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
  rw [regularCoverLift_norm K hn ell z₀ b hR, Lp.norm_def]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_mono_measure u Measure.restrict_le_self)

theorem regularCoverLift_add (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u v : H K (n : ℝ)) :
    regularCoverLift K hn ell z₀ b hR (u + v) =
      regularCoverLift K hn ell z₀ b hR u + regularCoverLift K hn ell z₀ b hR v := by
  apply Lp.ext
  filter_upwards [regularCoverLift_ae K hn ell z₀ b hR (u+v),
    regularCoverLift_ae K hn ell z₀ b hR u, regularCoverLift_ae K hn ell z₀ b hR v,
    Lp.coeFn_add (regularCoverLift K hn ell z₀ b hR u) (regularCoverLift K hn ell z₀ b hR v),
    nativeTubeCoveredParam_ae K hn b hR (Lp.coeFn_add u v)] with x huv hu hv ha hb
  rw [huv, ha, Pi.add_apply, hu, hv]
  simp only [regularCoverFunction, hb, Pi.add_apply, map_add]

theorem regularCoverLift_smul (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (c : ℝ) (u : H K (n : ℝ)) :
    regularCoverLift K hn ell z₀ b hR (c • u) = c • regularCoverLift K hn ell z₀ b hR u := by
  apply Lp.ext
  filter_upwards [regularCoverLift_ae K hn ell z₀ b hR (c • u),
    regularCoverLift_ae K hn ell z₀ b hR u,
    Lp.coeFn_smul c (regularCoverLift K hn ell z₀ b hR u),
    nativeTubeCoveredParam_ae K hn b hR (Lp.coeFn_smul c u)] with x hcu hu ha hb
  rw [hcu, ha, Pi.smul_apply, hu]
  simp only [regularCoverFunction, hb, Pi.smul_apply, map_smul]

/-- The actual quotient-level continuous real-linear map to the regular-source carrier. -/
def regularCoverL2Map (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) :
    H K (n : ℝ) →L[ℝ] RegularSourceL2 K R :=
  LinearMap.mkContinuous {
    toFun := regularCoverLift K hn ell z₀ b hR
    map_add' := regularCoverLift_add K hn ell z₀ b hR
    map_smul' := regularCoverLift_smul K hn ell z₀ b hR }
    (Real.sqrt (n : ℝ)) (regularCoverLift_norm_le K hn ell z₀ b hR)

/-- The L2 lift of every genuine native representative is its literal covered
four-component field, with both tangent and full-SU2 transformations. -/
theorem regularCoverL2Map_toH_ae (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : NativeField K) (hu : NativeMemL2 K (n : ℝ) z₀ u) :
    (regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ u hu) :
      nativeTubeSourceOpen K → RealForm) =ᵐ[regularOpenSourceMeasure K R]
        regularCoverCoefficients K n ell u := by
  filter_upwards [regularCoverLift_ae K hn ell z₀ b hR (toH K (n : ℝ) z₀ u hu),
    nativeTubeCoveredParam_ae K hn b hR (toH_ae K (n : ℝ) z₀ u hu)] with x hx hp
  change regularCoverLift K hn ell z₀ b hR (toH K (n : ℝ) z₀ u hu) x = _
  rw [hx, regularCoverFunction, hp, regularCoverFiberMap_field K hn]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
