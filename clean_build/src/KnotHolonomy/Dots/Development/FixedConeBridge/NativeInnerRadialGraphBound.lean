import KnotHolonomy.Dots.Development.FixedConeBridge.NativeInnerRadialCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCutoffL2

/-!
# A genuine graph bound for the constructed native inner cutoff

The scalar differential is zero on a fixed positive inner tube. Its physical
cometric energy therefore has compact support on the actual complement. The
constant below is obtained from continuity and that proved compact support;
it depends only on the fixed geometry and is independent of the connection.
The final estimate uses the actual native Hessian and original compact core.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The exact physical squared norm of the differential of the constructed
inner radial scalar, in the unchanged patched cone metric. -/
def nativeInnerRadialEnergy (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) : ℝ :=
  patchedConeCometric K nu z₀ p (mvfderiv (𝓡 3) (nativeInnerRadialCutoff K) p)
    (mvfderiv (𝓡 3) (nativeInnerRadialCutoff K) p)

theorem nativeInnerRadialEnergy_continuous (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : Continuous (nativeInnerRadialEnergy K nu z₀) := by
  have hi (i : Fin 3) : Continuous (fun p : Complement K =>
      mvfderiv (𝓡 3) (nativeInnerRadialCutoff K) p (patchedConeFrame K nu z₀ p i)) :=
    ((mvfderiv_evaluation_contMDiff (𝓡 3) (nativeInnerRadialCutoff K)
      (nativeInnerRadialCutoff_contMDiff K)).comp (patchedConeFrame_contMDiff K hnu z₀ i)).continuous
  have he : nativeInnerRadialEnergy K nu z₀ = fun p => ∑ i : Fin 3,
      (mvfderiv (𝓡 3) (nativeInnerRadialCutoff K) p (patchedConeFrame K nu z₀ p i))^2 := by
    funext p
    rw [nativeInnerRadialEnergy, patchedConeCometric_eq_frame_sum K hnu]
    simp only [pow_two]
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hi i).pow 2)

theorem nativeInnerRadialEnergy_hasCompactSupport (K : Representative) (nu : ℝ) (z₀ : Circle) :
    HasCompactSupport (nativeInnerRadialEnergy K nu z₀) := by
  have hRt : nativeInnerCutoffCoreRadius K ≤ tubeRadius K :=
    ((nativeInnerCutoffCoreRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le
  apply HasCompactSupport.of_support_subset_isCompact
    (complementTubeBall_compl_isCompact K (nativeInnerCutoffCoreRadius_pos K) hRt)
  intro p hp
  change p ∉ complementTubeBall K (nativeInnerCutoffCoreRadius K)
  intro hb
  apply hp
  rw [nativeInnerRadialEnergy, nativeInnerRadialCutoff_mvfderiv_zero K hb,
    patchedConeCometric_eq_apply_sharp, zero_apply]

/-- Existence of an actual finite geometric differential bound, with no
assumed operator or graph estimate and no holonomy parameter. -/
theorem nativeInnerRadialEnergy_exists_bound (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, nativeInnerRadialEnergy K nu z₀ p ≤ M^2 := by
  obtain ⟨C, hC⟩ := (nativeInnerRadialEnergy_hasCompactSupport K nu z₀).exists_bound_of_continuous
    (nativeInnerRadialEnergy_continuous K hnu z₀)
  refine ⟨max C 1, (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_right C 1), ?_⟩
  intro p
  have hCp : |nativeInnerRadialEnergy K nu z₀ p| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC p
  have he : nativeInnerRadialEnergy K nu z₀ p ≤ max C 1 :=
    (le_abs_self _).trans (hCp.trans (le_max_left C 1))
  have h1 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  nlinarith

/-- A fixed constant extracted from the proved bounded actual differential. -/
def nativeInnerRadialDerivativeBound (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ℝ := (nativeInnerRadialEnergy_exists_bound K hnu z₀).choose

theorem nativeInnerRadialDerivativeBound_nonneg (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : 0 ≤ nativeInnerRadialDerivativeBound K hnu z₀ :=
  (nativeInnerRadialEnergy_exists_bound K hnu z₀).choose_spec.1

theorem nativeInnerRadialDerivativeBound_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    nativeInnerRadialEnergy K nu z₀ p ≤ (nativeInnerRadialDerivativeBound K hnu z₀)^2 :=
  (nativeInnerRadialEnergy_exists_bound K hnu z₀).choose_spec.2 p

/-- The actual L2 class of the constructed localized original compact field. -/
def nativeInnerLocalizedH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  toH K nu z₀ (smoothNativeField K (nativeInnerLocalized K u))
    (smoothNativeField_memL2 K hnu z₀ _ (nativeInnerLocalized_compact K nu z₀ u hu))

theorem nativeInnerLocalizedH_norm_le (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeInnerLocalizedH K hnu z₀ u hu‖ ≤
      ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [nativeInnerLocalizedH, toH_norm_sq_coordinates K hnu, toH_norm_sq_coordinates K hnu]
  have hi := (smoothNativeField_memL2 K hnu z₀ _ (nativeInnerLocalized_compact K nu z₀ u hu)).norm.integrable_sq
  have ho := (smoothNativeField_memL2 K hnu z₀ u hu).norm.integrable_sq
  apply integral_mono hi ho
  intro p
  dsimp only
  rw [nativeInnerLocalized_coordinates K nu z₀ u p, norm_smul, mul_pow]
  have hb := nativeInnerRadialCutoff_norm_le K p
  have hn := norm_nonneg (nativeInnerRadialCutoff K p)
  have hs : ‖nativeInnerRadialCutoff K p‖^2 ≤ 1 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (one_mul _)

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The literal Hessian commutator with the actual constructed cutoff. -/
def nativeInnerLocalizationError (u : SmoothExtended K) : SmoothExtended K :=
  nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (nativeInnerLocalized K u) -
    nativeInnerLocalized K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)

theorem nativeInnerLocalizationError_coordinates (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u)) p =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (nativeInnerLocalized K u))) p -
      nativeInnerRadialCutoff K p • fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) p := by
  ext i
  fin_cases i <;> rfl

theorem nativeInnerLocalizationError_compact (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    HasCompactSupport (fieldCoordinates K nu z₀
      (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u))) := by
  have he : fieldCoordinates K nu z₀
      (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u)) =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (nativeInnerLocalized K u))) -
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeInnerLocalized K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))) := by
    funext p
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact (nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg _
    (nativeInnerLocalized_compact K nu z₀ u hu)).sub
      (nativeInnerLocalized_compact K nu z₀ _
        (nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu))

theorem nativeInnerLocalizationError_norm_sq (u : SmoothExtended K) (p : Complement K) :
    ‖fieldCoordinates K nu z₀
      (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u)) p‖^2 =
      nativeInnerRadialEnergy K nu z₀ p *
        ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖^2 := by
  rw [nativeInnerLocalizationError_coordinates K hnu z₀ A hA hreg u p]
  have he := nativeHessian_scalar_commutator_norm_sq K hnu.ne' z₀ A hA hreg
    (nativeInnerRadialCutoff K) (nativeInnerRadialCutoff_contMDiff K) u p
  simpa only [nativeInnerLocalized, nativeInnerRadialEnergy] using he

def nativeInnerLocalizationErrorH (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  toH K nu z₀ (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u))
    (smoothNativeField_memL2 K hnu z₀ _ (nativeInnerLocalizationError_compact K hnu z₀ A hA hreg u hu))

theorem nativeInnerLocalizationErrorH_norm_le (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeInnerLocalizationErrorH K hnu z₀ A hA hreg u hu‖ ≤
      nativeInnerRadialDerivativeBound K hnu.ne' z₀ *
        ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ := by
  apply le_of_sq_le_sq _
    (mul_nonneg (nativeInnerRadialDerivativeBound_nonneg K hnu.ne' z₀) (norm_nonneg _))
  rw [mul_pow, nativeInnerLocalizationErrorH, toH_norm_sq_coordinates K hnu,
    toH_norm_sq_coordinates K hnu, ← integral_const_mul]
  have hi := (smoothNativeField_memL2 K hnu z₀ _
    (nativeInnerLocalizationError_compact K hnu z₀ A hA hreg u hu)).norm.integrable_sq
  have ho := (smoothNativeField_memL2 K hnu z₀ u hu).norm.integrable_sq
  apply integral_mono hi (ho.const_mul ((nativeInnerRadialDerivativeBound K hnu.ne' z₀)^2))
  intro p
  dsimp only
  rw [nativeInnerLocalizationError_norm_sq K hnu z₀ A hA hreg u p]
  exact mul_le_mul_of_nonneg_right (nativeInnerRadialDerivativeBound_sq K hnu.ne' z₀ p) (sq_nonneg _)

/-- The actual localized Hessian L2 value is the sum of the original output
multiplied by the same scalar and its genuine finite commutator. -/
theorem nativeInnerLocalized_hessian_L2 (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    toH K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (nativeInnerLocalized K u)))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (nativeInnerLocalized_compact K nu z₀ u hu)) =
      nativeInnerLocalizedH K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)
        (nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu) +
      nativeInnerLocalizationErrorH K hnu z₀ A hA hreg u hu := by
  let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
  let bu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (B u))) :=
    nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu
  have hl := toH_ae K nu z₀ (smoothNativeField K (B (nativeInnerLocalized K u)))
    (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (nativeInnerLocalized_compact K nu z₀ u hu))
  have hp : (nativeInnerLocalizedH K hnu z₀ (B u) bu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] fieldCoordinates K nu z₀ (smoothNativeField K (nativeInnerLocalized K (B u))) :=
    toH_ae K nu z₀ (smoothNativeField K (nativeInnerLocalized K (B u)))
      (smoothNativeField_memL2 K hnu z₀ _ (nativeInnerLocalized_compact K nu z₀ (B u) bu))
  have he : (nativeInnerLocalizationErrorH K hnu z₀ A hA hreg u hu : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] fieldCoordinates K nu z₀
        (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u)) :=
    toH_ae K nu z₀ (smoothNativeField K (nativeInnerLocalizationError K hnu z₀ A hA hreg u))
      (smoothNativeField_memL2 K hnu z₀ _ (nativeInnerLocalizationError_compact K hnu z₀ A hA hreg u hu))
  apply Lp.ext
  filter_upwards [hl, hp, he,
    Lp.coeFn_add (nativeInnerLocalizedH K hnu z₀ (B u) bu)
      (nativeInnerLocalizationErrorH K hnu z₀ A hA hreg u hu)] with p hl hp he hadd
  rw [hadd, Pi.add_apply, hl, hp, he, nativeInnerLocalized_coordinates,
    nativeInnerLocalizationError_coordinates K hnu z₀ A hA hreg u p]
  module

/-- A graph estimate for the constructed inner localization on every element
of the unchanged original compact core. The finite constant is geometric and
the same statement applies to every smooth native connection. -/
theorem nativeInnerLocalized_hessian_norm_le (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖toH K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (nativeInnerLocalized K u)))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (nativeInnerLocalized_compact K nu z₀ u hu))‖ ≤
      ‖toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu)‖ +
      nativeInnerRadialDerivativeBound K hnu.ne' z₀ *
        ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ := by
  rw [nativeInnerLocalized_hessian_L2 K hnu z₀ A hA hreg u hu]
  exact (norm_add_le _ _).trans (add_le_add
    (nativeInnerLocalizedH_norm_le K hnu z₀ _
      (nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu))
    (nativeInnerLocalizationErrorH_norm_le K hnu z₀ A hA hreg u hu))

end KnotHolonomy.Dots.Development.FixedConeBridge
