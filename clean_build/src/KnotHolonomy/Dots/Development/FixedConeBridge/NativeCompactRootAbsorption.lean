import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactRootHardy
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactEnergyBound
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore

/-! Actual root-only absorption in the unchanged native compact core.
The scalar Hardy input, finite Hilbert representatives, moving-frame rotation
identity and original Hessian energy have all been proved. The diagonal
stabilizer is retained and no diagonal inverse-radius estimate is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Literal root projection of the actual angular moving-frame correction. -/
theorem nativeCompact_root_angular_split (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (p : Complement K) :
    nativeCompactRootDerivative K nu omega u p =
      nativeRootProjection (nativeCompactCollarAngular K nu omega u p) -
        nativeAngularRotation (nativeCompactRootInverse K nu u p) := by
  simp only [nativeCompactRootDerivative,nativeCompactCollarAngular,nativeCompactRootInverse,
    nativeRootProjection_add,nativeRootProjection_smul,nativeRootProjection_rotation,map_smul,
    add_sub_cancel_right]

/-- The same exact identity in the original finite L2 space, with the a.e.
representatives supplied by the actual native compact input. -/
theorem nativeCompact_root_angular_L2_split (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeCompactRootDerivativeL2 K hnu z₀ omega u hu =
      nativeRootProjectionCLM.compLp (nativeCompactCollarAngularL2 K hnu z₀ omega u hu) -
        nativeAngularRotation.compLp (nativeCompactRootInverseL2 K hnu z₀ u hu) := by
  have hd : (nativeCompactRootDerivativeL2 K hnu z₀ omega u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] nativeCompactRootDerivative K nu omega u :=
    (nativeCompactRootDerivative_memLp K hnu z₀ omega u hu).coeFn_toLp
  have hq : (nativeCompactCollarAngularL2 K hnu z₀ omega u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] nativeCompactCollarAngular K nu omega u :=
    (nativeCompactCollarAngular_memLp K hnu z₀ omega u hu).coeFn_toLp
  have hi : (nativeCompactRootInverseL2 K hnu z₀ u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] nativeCompactRootInverse K nu u :=
    (nativeCompactRootInverse_memLp K hnu z₀ u hu).coeFn_toLp
  apply Lp.ext
  filter_upwards [hd,hq,hi,
    Lp.coeFn_sub (nativeRootProjectionCLM.compLp (nativeCompactCollarAngularL2 K hnu z₀ omega u hu))
      (nativeAngularRotation.compLp (nativeCompactRootInverseL2 K hnu z₀ u hu)),
    nativeRootProjectionCLM.coeFn_compLp (nativeCompactCollarAngularL2 K hnu z₀ omega u hu),
    nativeAngularRotation.coeFn_compLp (nativeCompactRootInverseL2 K hnu z₀ u hu)]
    with p hd hq hi hs hr hj
  rw [hd,hs,Pi.sub_apply,hr,hj,hq,hi]
  exact nativeCompact_root_angular_split K nu omega u p

/-- Finite Minkowski estimate for the actual angular root derivative.
The correction costs at most one copy of the genuine inverse-radius root norm. -/
theorem nativeCompact_root_angular_triangle (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeCompactRootDerivativeL2 K hnu z₀ omega u hu‖ ≤
      ‖nativeCompactCollarAngularL2 K hnu z₀ omega u hu‖ +
        ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖ := by
  rw [nativeCompact_root_angular_L2_split K hnu z₀ omega u hu]
  exact (norm_sub_le _ _).trans (add_le_add
    (nativeRootProjectionCLM_compLp_norm_le (patchedConeMeasure K nu) _)
    (nativeAngularRotation_compLp_norm_le (patchedConeMeasure K nu) _))

/-- Root-only angular absorption for every real holonomy in the given gap
interval. It is derived from the actual Hardy and rotation identities. -/
theorem nativeCompact_root_absorption (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    (nu * boundaryGap a b - 1) * ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖ ≤
      ‖nativeCompactCollarAngularL2 K hnu z₀ omega u hu‖ := by
  have h := (nativeCompact_root_hardy_L2 K hnu z₀ ha hb homega u hu hinner).trans
    (nativeCompact_root_angular_triangle K hnu z₀ omega u hu)
  rw [sub_mul,one_mul]
  linarith

/-- The actual angular energy is bounded by the norm of the unchanged
original native reference Hessian output on genuine inner-supported input. -/
theorem nativeCompact_reference_angular_L2_le (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    ‖nativeCompactCollarAngularL2 K hnu z₀ omega u hu‖ ≤
      ‖toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u))
        (compactHessian_output_memL2 K hnu z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) u hu)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [nativeCompactCollarAngularL2,toH,native_memLp_toLp_norm_sq,native_memLp_toLp_norm_sq]
  exact nativeCompact_reference_angular_energy_le K hnu z₀ omega u hu hinner

/-- Actual root-only compact graph estimate. The positive gap denominator is
supplied by nu*delta > 1, and the right side is the original Hessian output. -/
theorem nativeCompact_reference_root_graph_bound (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖ ≤
      (nu * boundaryGap a b - 1)⁻¹ *
        ‖toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
          (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
          (referenceConnection_contMDiff K omega) u))
          (compactHessian_output_memL2 K hnu z₀ (referenceConnection K omega)
            (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) u hu)‖ := by
  have hp : 0 < nu * boundaryGap a b - 1 := sub_pos.mpr hgap
  have h := (nativeCompact_root_absorption K hnu z₀ ha hb homega u hu hinner).trans
    (nativeCompact_reference_angular_L2_le K hnu z₀ omega u hu hinner)
  calc
    _ = (nu * boundaryGap a b - 1)⁻¹ *
        ((nu * boundaryGap a b - 1) * ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖) := by
      rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)

end KnotHolonomy.Dots.Development.FixedConeBridge
