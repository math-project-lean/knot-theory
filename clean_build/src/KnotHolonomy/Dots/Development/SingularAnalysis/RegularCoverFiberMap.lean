import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCompactTests

/-! The literal physical fiber transformation underlying the regular-cover L2 lift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- Reconstruct the actual native covector, pull it through the genuine covered
parameter and Cartesian frame, and apply the full SU2 killing gauge. -/
def regularCoverFiberMap (K : Representative) (n ell : ℕ) (z₀ : Circle)
    (x : nativeTubeSourceOpen K) : RealForm →L[ℝ] RealForm :=
  LinearMap.toContinuousLinearMap {
    toFun v := extendedGauge (killingGauge ell x.1.2) (WithLp.toLp 2
      (nativeTubeCoveredPairCoefficients K n x
        (fiberReconstruct K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) v)))
    map_add' v w := by
      rw [← map_add]
      congr 1
      apply PiLp.ext
      intro j
      fin_cases j <;>
        simp [nativeTubeCoveredPairCoefficients, fiberReconstruct, Fin.sum_univ_succ] <;> abel
    map_smul' c v := by
      rw [← map_smul]
      congr 1
      apply PiLp.ext
      intro j
      fin_cases j <;>
        simp [nativeTubeCoveredPairCoefficients, fiberReconstruct, Fin.sum_univ_succ,
          smul_add, smul_smul, mul_comm] }

theorem regularCoverFiberMap_apply (K : Representative) (n ell : ℕ) (z₀ : Circle)
    (x : nativeTubeSourceOpen K) (v : RealForm) :
    regularCoverFiberMap K n ell z₀ x v =
      extendedGauge (killingGauge ell x.1.2) (WithLp.toLp 2
        (nativeTubeCoveredPairCoefficients K n x
          (fiberReconstruct K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) v))) := rfl

/-- The fiber map agrees with the actual field pullback on every native section. -/
theorem regularCoverFiberMap_field (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (u : NativeField K) (x : nativeTubeSourceOpen K) :
    regularCoverFiberMap K n ell z₀ x
      (fieldCoordinates K (n : ℝ) z₀ u (nativeTubeCoveredParam K n x)) =
        regularCoverCoefficients K n ell u x := by
  rw [regularCoverFiberMap_apply, fieldCoordinates,
    fiberReconstruct_coordinates K (by exact_mod_cast hn)]
  rfl

/-- Exact physical isometry on the genuine inner covered tube. -/
theorem regularCoverFiberMap_norm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) (v : RealForm) :
    ‖regularCoverFiberMap K n ell z₀ x v‖ = ‖v‖ := by
  let u : NativeField K := fun p => fiberReconstruct K (n : ℝ) z₀ p v
  have he : fieldCoordinates K (n : ℝ) z₀ u (nativeTubeCoveredParam K n x) = v :=
    fiberCoordinates_reconstruct K (by exact_mod_cast hn) z₀ _ v
  rw [← he, regularCoverFiberMap_field K hn]
  exact regularCoverCoefficients_norm K hn ell z₀ u x hx

/-- Measurability will use genuine continuity of this variable fiber map,
proved by actual native smooth constant-coefficient test sections. -/
theorem regularCoverFiberMap_continuous (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) : Continuous (regularCoverFiberMap K n ell z₀) := by
  apply continuous_clm_apply.mpr
  intro v
  let u := scalarTestField K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀
    (fun _ => (1 : ℝ)) contMDiff_const v
  have he : (fun x => regularCoverFiberMap K n ell z₀ x v) =
      (fun x => regularCoverCoefficients K n ell (smoothNativeField K u) x) := by
    funext x
    have hc := scalarTestField_coordinates K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀
      (fun _ => (1 : ℝ)) contMDiff_const v
    have hv : fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K u)
        (nativeTubeCoveredParam K n x) = v := by
      rw [hc]
      exact one_smul ℝ v
    rw [← hv, regularCoverFiberMap_field K hn]
  rw [he]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => HilbertSU2)).comp (continuous_pi fun i =>
    (regularCoverCoefficients_component_contMDiff K n ell u i).continuous)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
