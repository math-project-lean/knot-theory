import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactRootAbsorption
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceDifferenceCoefficients

/-!
# Sharp actual reference variation in the native inner tube

The original moving-frame Hessian rows cancel their common derivative and
frame-rotation terms. The remaining angular generator has norm exactly twice
the root norm. All physical norm transports below use the proved actual tube
isometry, and the final L2 estimate is on the unchanged original compact core.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual unit reference adjoint action in all four physical rows. -/
def nativeReferenceGenerator (u : RealForm) : RealForm :=
  WithLp.toLp 2 (fun j => adjoint (angularConnection 1) (u j))

@[simp] theorem nativeReferenceGenerator_apply (u : RealForm) (j : Fin 4) :
    nativeReferenceGenerator u j = adjoint (angularConnection 1) (u j) := rfl

private theorem reference_generator_color_norm (X : HilbertSU2) :
    ‖adjoint (angularConnection 1) X‖ = 2 * ‖X.snd‖ := by
  rw [hilbertAdjoint_generator_coordinates, norm_root]
  simp only [norm_mul, Complex.norm_I, mul_one]
  norm_num

/-- The exact factor two acts only on the genuine root projection. -/
theorem nativeReferenceGenerator_norm (u : RealForm) :
    ‖nativeReferenceGenerator u‖ = 2 * ‖nativeRootProjection u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, nativeRootProjection_norm_sq]
  simp only [nativeReferenceGenerator_apply, reference_generator_color_norm,
    mul_pow, Finset.mul_sum]

private theorem native_clifford_axis_norm (i : Fin 3) (u : RealForm) :
    ‖nativeCliffordAxis i u‖ = ‖u‖ := by
  rw [nativeCliffordAxis, SpatialHessian.clifford_apply, SpatialHessian.norm_cliffordVector,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, one_mul]

private theorem extended_tube_coefficients_sub (K : Representative) (nu : ℝ)
    (u v : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    nativeExtendedTubeCoefficients K nu (u-v) x =
      nativeExtendedTubeCoefficients K nu u x - nativeExtendedTubeCoefficients K nu v x := by
  ext j
  fin_cases j <;> rfl

private theorem smooth_coordinates_sub (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u v : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (u-v)) p =
      fieldCoordinates K nu z₀ (smoothNativeField K u) p -
        fieldCoordinates K nu z₀ (smoothNativeField K v) p := by
  ext j
  fin_cases j <;> rfl

/-- Exact original Hessian variation in actual moving tube coefficients.
The meridional sign and the radius factor are retained literally. -/
theorem nativeReferenceHessian_difference_tube (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ < innerRadius K) :
    nativeExtendedTubeCoefficients K nu (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u) x -
      nativeExtendedTubeCoefficients K nu (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u) x =
      -(nu * (omega'-omega) / ‖x.1.2‖) •
        nativeCliffordAxis 2 (nativeReferenceGenerator (nativeExtendedTubeCoefficients K nu u x)) := by
  let D := fun w => nativeExtendedTubeDerivative K nu (referenceConnection K w)
    (referenceConnection_mem_su2 K w) u x
  have h0 : D omega' 0 = D omega 0 := by
    ext j
    change nativeTubeCoefficientDerivative K nu (referenceConnection K omega')
        (referenceConnection_mem_su2 K omega')
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 0 =
      nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega)
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 0
    rw [nativeTubeReferenceDerivative_longitude K omega' nu _ x hx.le,
      nativeTubeReferenceDerivative_longitude K omega nu _ x hx.le]
  have h1 : D omega' 1 = D omega 1 := by
    ext j
    change nativeTubeCoefficientDerivative K nu (referenceConnection K omega')
        (referenceConnection_mem_su2 K omega')
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 1 =
      nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega)
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 1
    rw [nativeTubeReferenceDerivative_radial K omega' nu _ x hx.le,
      nativeTubeReferenceDerivative_radial K omega nu _ x hx.le]
  have h2 : D omega' 2 - D omega 2 = -(nu * (omega'-omega) / ‖x.1.2‖) •
      nativeReferenceGenerator (nativeExtendedTubeCoefficients K nu u x) := by
    ext j
    change nativeTubeCoefficientDerivative K nu (referenceConnection K omega')
        (referenceConnection_mem_su2 K omega')
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 2 -
      nativeTubeCoefficientDerivative K nu (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega)
        (fun y => nativeExtendedTubeCoefficients K nu u y j) x 2 =
      -(nu * (omega'-omega) / ‖x.1.2‖) •
        adjoint (angularConnection 1) (nativeExtendedTubeCoefficients K nu u x j)
    rw [nativeTubeReferenceDerivative_angular K omega' nu _ x hx.le,
      nativeTubeReferenceDerivative_angular K omega nu _ x hx.le]
    module
  have hp := nativeExtendedTubeCoefficients_hessian_clifford K hnu z₀
    (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
    (referenceConnection_contMDiff K omega') u x hx
  have hq := nativeExtendedTubeCoefficients_hessian_clifford K hnu z₀
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) u x hx
  calc
    _ = nativeCliffordAxis 2 (D omega' 2 - D omega 2) := by
      rw [hp, hq]
      change nativeCliffordAxis 0 (D omega' 0) + nativeCliffordAxis 1 (D omega' 1) +
          nativeCliffordAxis 2 (D omega' 2 + ‖x.1.2‖⁻¹ •
            nativeAngularRotation (nativeExtendedTubeCoefficients K nu u x)) -
        (nativeCliffordAxis 0 (D omega 0) + nativeCliffordAxis 1 (D omega 1) +
          nativeCliffordAxis 2 (D omega 2 + ‖x.1.2‖⁻¹ •
            nativeAngularRotation (nativeExtendedTubeCoefficients K nu u x))) = _
      rw [h0, h1]
      simp only [map_add, map_sub]
      abel
    _ = _ := by rw [h2, map_smul]

/-- The original physical output difference has the sharp root-only norm at
every actual inner tube point. No inherited model tangent norm is used. -/
theorem nativeReferenceHessian_difference_norm_tube (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ < innerRadius K) :
    ‖fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u)) (nativeTubeParam K x) -
      fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u)) (nativeTubeParam K x)‖ =
      (2 * nu * |omega'-omega|) *
        ‖nativeCompactRootInverse K nu u (nativeTubeParam K x)‖ := by
  let B := fun w => nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K w)
    (referenceConnection_mem_su2 K w) (referenceConnection_contMDiff K w)
  have he := nativeExtendedTubeCoefficients_inner K hnu z₀ (B omega' u - B omega u)
    (B omega' u - B omega u) x hx.le
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    smooth_coordinates_sub, extended_tube_coefficients_sub] at he
  have hi : ‖fieldCoordinates K nu z₀ (smoothNativeField K (B omega' u)) (nativeTubeParam K x) -
      fieldCoordinates K nu z₀ (smoothNativeField K (B omega u)) (nativeTubeParam K x)‖ =
      ‖nativeExtendedTubeCoefficients K nu (B omega' u) x -
        nativeExtendedTubeCoefficients K nu (B omega u) x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  rw [hi, nativeReferenceHessian_difference_tube K hnu z₀ omega omega' u x hx,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos hnu,
    abs_of_nonneg (norm_nonneg _), native_clifford_axis_norm, nativeReferenceGenerator_norm,
    nativeCompactRootInverse, nativeCompactCollarValue_source K nu u x hx,
    nativeCollarInverseRadius_source K x hx.le, nativeRootProjection_smul, norm_smul,
    Real.norm_eq_abs]
  change nu * |omega'-omega| / ‖x.1.2‖ * (2 * ‖nativeRootProjection (nativeExtendedTubeCoefficients K nu u x)‖) =
    (2 * nu * |omega'-omega|) * (|‖x.1.2‖⁻¹| * ‖nativeRootProjection (nativeExtendedTubeCoefficients K nu u x)‖)
  rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), div_eq_mul_inv]
  ring

/-- The same sharp identity stated on the original complement and actual
inner tube set, ready for the original patched-cone integral. -/
theorem nativeReferenceHessian_difference_norm_inner (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K) (p : Complement K)
    (hp : p ∈ complementTubeBall K (innerRadius K)) :
    ‖fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u)) p -
      fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u)) p‖ =
      (2 * nu * |omega'-omega|) * ‖nativeCompactRootInverse K nu u p‖ := by
  have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
  obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt p).mp hp
  simpa only [nativeTubeParam_sourceOfPoint] using
    nativeReferenceHessian_difference_norm_tube K hnu z₀ omega omega' u
      (nativeTubeSourceOfPoint K p ht) hr

/-- The genuine finite L2 difference is controlled by the actual inverse root
on unchanged compact input whose support is genuinely in the inner tube. -/
theorem nativeReferenceDifferenceH_inner_root_le (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    ‖nativeReferenceDifferenceH K hnu z₀ omega omega' u hu‖ ≤
      (2 * nu * |omega'-omega|) * ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖ := by
  let c : ℝ := 2 * nu * |omega'-omega|
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hnu.le) (abs_nonneg _)
  have hI : (nativeCompactRootInverseL2 K hnu z₀ u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] nativeCompactRootInverse K nu u :=
    (nativeCompactRootInverse_memLp K hnu z₀ u hu).coeFn_toLp
  have hnorm : ‖nativeReferenceDifferenceH K hnu z₀ omega omega' u hu‖ ≤
      ‖c • nativeCompactRootInverseL2 K hnu z₀ u hu‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [nativeReferenceDifferenceH_ae K hnu z₀ omega omega' u hu, hI,
      Lp.coeFn_smul c (nativeCompactRootInverseL2 K hnu z₀ u hu)] with p hd hi hs
    rw [hd, hs, Pi.smul_apply,
      norm_smul c ((nativeCompactRootInverseL2 K hnu z₀ u hu) p),
      Real.norm_eq_abs, abs_of_nonneg hc, hi]
    by_cases hp : p ∈ complementTubeBall K (innerRadius K)
    · rw [← nativeReferenceHessian_difference_coordinates K hnu.ne' z₀ omega omega' u p]
      exact (nativeReferenceHessian_difference_norm_inner K hnu z₀ omega omega' u p hp).le
    · have hz : fieldCoordinates K nu z₀ (smoothNativeField K u) p = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (hinner hh))).eq_of_nhds
      rw [hz]
      change ‖(omega'-omega) • spatialConnectionBlockBilinear
        (nativeReferenceUnitCoefficient K nu z₀ p) 0‖ ≤ _
      rw [map_zero, smul_zero, norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using hnorm

/-- Actual compact relative graph estimate for two real reference residues,
using only the proved gap and genuine inner support. -/
theorem nativeReferenceDifferenceH_inner_graph_le (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    ‖nativeReferenceDifferenceH K hnu z₀ omega omega' u hu‖ ≤
      (2 * nu * |omega'-omega| / (nu * boundaryGap a b - 1)) *
        ‖nativeReferenceOutputH K hnu z₀ omega u hu‖ := by
  have h := (nativeReferenceDifferenceH_inner_root_le K hnu z₀ omega omega' u hu hinner).trans
    (mul_le_mul_of_nonneg_left
      (nativeCompact_reference_root_graph_bound K hnu z₀ ha hb homega hgap u hu hinner)
      (mul_nonneg (mul_nonneg (by norm_num) hnu.le) (abs_nonneg _)))
  simpa only [nativeReferenceOutputH, div_eq_mul_inv, mul_assoc] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
