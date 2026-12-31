import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeExtendedCutoff

/-! Actual compact Hessian commutator fields and their physical H estimates.
Only a proved coefficient bound on the genuine inner tube is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections DiagonalCutoff ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The actual smooth commutator of native B with the constructed cutoff. -/
def cutoffHessianError (u : SmoothExtended K) (n : ℕ) : SmoothExtended K :=
  nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n) -
    cutoffExtended K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n

/-- The actual commutator is a compact smooth field, by the proved native locality. -/
theorem cutoffHessianError_compact (u : SmoothExtended K) (n : ℕ) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (cutoffHessianError K hnu z₀ A hA hreg u n))) := by
  have he : fieldCoordinates K nu z₀ (smoothNativeField K (cutoffHessianError K hnu z₀ A hA hreg u n)) =
      fieldCoordinates K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n))) -
      fieldCoordinates K nu z₀ (smoothNativeField K
        (cutoffExtended K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n)) := by
    funext p
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact (nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg _
    (cutoffExtended_compact K nu z₀ u n)).sub
      (cutoffExtended_compact K nu z₀ _ n)

/-- Pointwise exact physical error energy for the actual full native Hessian. -/
theorem cutoffHessianError_norm_sq (u : SmoothExtended K) (n : ℕ) (p : Complement K) :
    ‖fieldCoordinates K nu z₀ (smoothNativeField K (cutoffHessianError K hnu z₀ A hA hreg u n)) p‖^2 =
      nativeEnergy K nu z₀ (nativeCutoffWidth K n) p *
        ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖^2 := by
  have h := nativeHessian_scalar_product K hnu.ne' z₀ A hA hreg
    (nativeCutoff K (nativeCutoffWidth K n))
    (nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le) u p
  change smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n)) p =
    nativeCutoff K (nativeCutoffWidth K n) p •
      smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) p +
      nativeClifford K nu z₀ p (mvfderiv (𝓡 3) (nativeCutoff K (nativeCutoffWidth K n)) p)
        (smoothNativeField K u p) at h
  change ‖fiberCoordinates K nu z₀ p
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n)) p -
        nativeCutoff K (nativeCutoffWidth K n) p •
          smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) p)‖^2 = _
  rw [h,add_sub_cancel_left,nativeClifford_norm_sq K hnu.ne']
  rfl

/-- The actual H class of the compact commutator field. -/
def cutoffHessianErrorH (u : SmoothExtended K) (n : ℕ) : H K nu :=
  toH K nu z₀ (smoothNativeField K (cutoffHessianError K hnu z₀ A hA hreg u n))
    (smoothNativeField_memL2 K hnu z₀ _ (cutoffHessianError_compact K hnu z₀ A hA hreg u n))

/-- Integrated physical commutator bound; boundedness is needed only on the genuine inner tube. -/
theorem cutoffHessianErrorH_norm_sq_le (u : SmoothExtended K) (bound : ℝ) (hC : 0 ≤ bound)
    (hbound : ∀ p ∈ complementTubeBall K (innerRadius K),
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) (n : ℕ) :
    ‖cutoffHessianErrorH K hnu z₀ A hA hreg u n‖^2 ≤
      (∫ p, nativeEnergy K nu z₀ (nativeCutoffWidth K n) p ∂patchedConeMeasure K nu) * bound^2 := by
  have hm := smoothNativeField_memL2 K hnu z₀ _ (cutoffHessianError_compact K hnu z₀ A hA hreg u n)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he := nativeEnergy_integrable K (nativeCutoffWidth_pos K n) hnu z₀ (nativeCutoffWidth_small K n)
  rw [cutoffHessianErrorH,toH_norm_sq_coordinates K hnu,← integral_mul_const]
  apply integral_mono hi (he.mul_const (bound^2))
  intro p
  dsimp only
  rw [cutoffHessianError_norm_sq]
  by_cases hp : p ∈ complementTubeBall K (innerRadius K)
  · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound p hp))
      (nativeEnergy_nonneg K (nativeCutoffWidth_pos K n) hnu.ne' z₀ (nativeCutoffWidth_small K n) p)
  · have hzero : nativeEnergy K nu z₀ (nativeCutoffWidth K n) p=0 := by
      rw [nativeEnergy_eq_indicator K (nativeCutoffWidth_pos K n) hnu.ne' z₀ (nativeCutoffWidth_small K n),
        Set.indicator_of_notMem hp]
    rw [hzero,zero_mul,zero_mul]

/-- The actual full Hessian commutator tends to zero in the unchanged H. -/
theorem cutoffHessianErrorH_tendsto (u : SmoothExtended K) (bound : ℝ) (hC : 0 ≤ bound)
    (hbound : ∀ p ∈ complementTubeBall K (innerRadius K),
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    Tendsto (cutoffHessianErrorH K hnu z₀ A hA hreg u) atTop (𝓝 0) := by
  have ht : Tendsto (fun n =>
      (∫ p, nativeEnergy K nu z₀ (nativeCutoffWidth K n) p ∂patchedConeMeasure K nu) * bound^2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def,zero_mul] using
      ((nativeEnergy_tendsto_zero K hnu z₀).comp (nativeCutoffWidth_tendsto K)).mul_const (bound^2)
  have hs : Tendsto (fun n => ‖cutoffHessianErrorH K hnu z₀ A hA hreg u n‖^2) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => sq_nonneg _) (cutoffHessianErrorH_norm_sq_le K hnu z₀ A hA hreg u bound hC hbound) ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,sub_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
