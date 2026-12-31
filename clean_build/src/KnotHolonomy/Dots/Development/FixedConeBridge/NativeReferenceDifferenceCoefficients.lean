import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianBlockVariation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeInnerRadialCutoff

/-! Literal real-holonomy variation of the actual reference connection.
The exterior constant is extracted from continuity on the genuine compact
exterior of the constructed positive-radius inner cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

/-- The actual cutoff reference form depends linearly on its real residue. -/
theorem native_referenceConnection_scale (K : Representative) (omega : ℝ)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    referenceConnection K omega p v = omega • referenceConnection K 1 p v := by
  by_cases hp : p ∈ puncturedTube K
  · rw [referenceConnection_eq_tube K omega hp, referenceConnection_eq_tube K 1 hp]
    change radialCutoff K (tubeInverse K p).2 •
        (sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p v) •
          (-omega • KnotHolonomy.Analysis.SU2AngularConnection.H)) =
      omega • (radialCutoff K (tubeInverse K p).2 •
        (sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p v) •
          (-(1 : ℝ) • KnotHolonomy.Analysis.SU2AngularConnection.H)))
    module
  · rw [referenceConnection_eq_zero_of_notMem_tube K omega hp,
      referenceConnection_eq_zero_of_notMem_tube K 1 hp, zero_apply, smul_zero]

/-- Faithful native color coordinates preserve the same exact scaling. -/
theorem nativeMatrixOneForm_reference_scale (K : Representative) (omega : ℝ)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    nativeMatrixOneForm K (referenceConnection K omega) (referenceConnection_mem_su2 K omega) p v =
      omega • nativeMatrixOneForm K (referenceConnection K 1) (referenceConnection_mem_su2 K 1) p v := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix _ = toMatrix _
  rw [map_smul, nativeMatrixOneForm_toMatrix, nativeMatrixOneForm_toMatrix]
  exact native_referenceConnection_scale K omega p v

/-- The unit-residue coefficient in the unchanged physical patched frame. -/
def nativeReferenceUnitCoefficient (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Complement K → RealForm :=
  fieldCoordinates K nu z₀ (smoothNativeField K
    (nativeMatrixExtended K (referenceConnection K 1) (referenceConnection_mem_su2 K 1)
      (referenceConnection_contMDiff K 1)))

/-- The actual reference difference is exactly the residue difference times
the same physical unit coefficient, globally including the outer collar. -/
theorem nativeReferenceDifference_coefficient_scale (K : Representative) (nu : ℝ) (z₀ : Circle)
    (omega omega' : ℝ) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeDifferenceExtended K (referenceConnection K omega') (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega') (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega') (referenceConnection_contMDiff K omega))) p =
      (omega' - omega) • nativeReferenceUnitCoefficient K nu z₀ p := by
  rw [nativeDifferenceExtended_coordinates]
  apply PiLp.ext
  intro i
  fin_cases i
  · change (0 : HilbertSU2) = (omega' - omega) • 0
    rw [smul_zero]
  all_goals
    change nativeMatrixOneForm K (referenceConnection K omega') _ p _ -
        nativeMatrixOneForm K (referenceConnection K omega) _ p _ =
      (omega' - omega) • nativeMatrixOneForm K (referenceConnection K 1) _ p _
    rw [nativeMatrixOneForm_reference_scale K omega', nativeMatrixOneForm_reference_scale K omega]
    module

/-- Exact original Hessian variation, expressed in the actual coefficient
and actual input values; the derivative terms cancel by the proved rows. -/
theorem nativeReferenceHessian_difference_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu z₀
        (referenceConnection K omega') (referenceConnection_mem_su2 K omega')
        (referenceConnection_contMDiff K omega') u)) p -
      fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu z₀
        (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (referenceConnection_contMDiff K omega) u)) p =
      (omega' - omega) • spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p)
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p) := by
  rw [nativeHessian_connection_difference_coordinates, nativeReferenceDifference_coefficient_scale]
  change spatialConnectionBlockBilinear ((omega' - omega) • _) _ = _
  rw [map_smul, smul_apply]
  rfl

/-- A genuine finite bound on the actual exterior unit coefficient. -/
theorem nativeReferenceUnitCoefficient_exterior_exists_bound (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∉ complementTubeBall K (nativeInnerCutoffCoreRadius K),
      ‖nativeReferenceUnitCoefficient K nu z₀ p‖ ≤ C := by
  have hRt : nativeInnerCutoffCoreRadius K ≤ tubeRadius K :=
    ((nativeInnerCutoffCoreRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le
  obtain ⟨C, hC⟩ :=
    (complementTubeBall_compl_isCompact K (nativeInnerCutoffCoreRadius_pos K) hRt).exists_bound_of_continuousOn
      (smoothNativeField_coordinates_continuous K hnu z₀
        (nativeMatrixExtended K (referenceConnection K 1) (referenceConnection_mem_su2 K 1)
          (referenceConnection_contMDiff K 1))).continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun p hp => (hC p hp).trans (le_max_right _ _)⟩

/-- The fixed exterior constant depends only on the cone geometry and frame. -/
def nativeReferenceExteriorBound (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ℝ := (nativeReferenceUnitCoefficient_exterior_exists_bound K hnu z₀).choose

theorem nativeReferenceExteriorBound_nonneg (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : 0 ≤ nativeReferenceExteriorBound K hnu z₀ :=
  (nativeReferenceUnitCoefficient_exterior_exists_bound K hnu z₀).choose_spec.1

theorem nativeReferenceExteriorBound_coefficient (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (hp : p ∉ complementTubeBall K (nativeInnerCutoffCoreRadius K)) :
    ‖nativeReferenceUnitCoefficient K nu z₀ p‖ ≤ nativeReferenceExteriorBound K hnu z₀ :=
  (nativeReferenceUnitCoefficient_exterior_exists_bound K hnu z₀).choose_spec.2 p hp

/-- The actual original compact Hessian output, in its unchanged L2 space. -/
def nativeReferenceOutputH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) u))
    (compactHessian_output_memL2 K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) u hu)

theorem nativeReferenceOutputH_ae (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    (nativeReferenceOutputH K hnu z₀ omega u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) u)) :=
  toH_ae K nu z₀ _ _

/-- Literal difference of two actual reference Hessian outputs. -/
def nativeReferenceDifferenceH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (omega omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  nativeReferenceOutputH K hnu z₀ omega' u hu - nativeReferenceOutputH K hnu z₀ omega u hu

theorem nativeReferenceDifferenceH_ae (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (omega omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    (nativeReferenceDifferenceH K hnu z₀ omega omega' u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] (fun p =>
        (omega' - omega) • spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p)
          (fieldCoordinates K nu z₀ (smoothNativeField K u) p)) := by
  filter_upwards [nativeReferenceOutputH_ae K hnu z₀ omega' u hu,
    nativeReferenceOutputH_ae K hnu z₀ omega u hu,
    Lp.coeFn_sub (nativeReferenceOutputH K hnu z₀ omega' u hu)
      (nativeReferenceOutputH K hnu z₀ omega u hu)] with p hp hq hs
  change (nativeReferenceOutputH K hnu z₀ omega' u hu -
    nativeReferenceOutputH K hnu z₀ omega u hu) p = _
  rw [hs, Pi.sub_apply, hp, hq]
  exact nativeReferenceHessian_difference_coordinates K hnu.ne' z₀ omega omega' u p

end KnotHolonomy.Dots.Development.FixedConeBridge
