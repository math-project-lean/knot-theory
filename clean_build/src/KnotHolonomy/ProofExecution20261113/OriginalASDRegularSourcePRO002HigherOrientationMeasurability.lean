import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private preferredOrientationSign modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability

/-- Finite measured probes recover the same scalar multiplier wherever at
least one denominator probe is nonzero. The recovered scalar is unchanged. -/
theorem same_scalar_aestronglyMeasurable_of_finite_probe_products
    {P ι : Type*} [MeasurableSpace P] [Fintype ι]
    (μ : Measure P) (s : P → ℝ) (a b : ι → P → ℝ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ)
    (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hrel : ∀ᵐ q ∂μ, ∀ i, a i q = s q * b i q)
    (hne : ∀ᵐ q ∂μ, ∃ i, b i q ≠ 0) :
    AEStronglyMeasurable s μ := by
  classical
  let num : P → ℝ := fun q => ∑ i, a i q * b i q
  let den : P → ℝ := fun q => ∑ i, b i q * b i q
  have hn : AEStronglyMeasurable num μ :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ => (ha i).mul (hb i))
  have hd : AEStronglyMeasurable den μ :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ => (hb i).mul (hb i))
  apply (hn.div₀ hd).congr
  filter_upwards [hrel, hne] with q hq hqn
  have hdpos : 0 < den q := by
    obtain ⟨i, hi⟩ := hqn
    have hp : 0 < b i q * b i q := mul_self_pos.mpr hi
    exact hp.trans_le (Finset.single_le_sum
      (fun j _ => mul_self_nonneg (b j q)) (Finset.mem_univ i))
  apply (div_eq_iff hdpos.ne').2
  dsimp [num, den]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hq i]
  ring

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The same twelve-dimensional frame cannot have all self-dual pair probes
zero: its scalar projection has dimension only three. -/
theorem same_twelve_frame_has_nonzero_selfdual_probe
    (q : ASDGeometry.Complement S.completion)
    (frame : EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue)
    (hFrame : ∀ v, (WithLp.ofLp (frame v)).2 ∈ nativeSelfDualValues S q) :
    ∃ (i : Fin 12) (k : Fin 3) (c : Fin ASDDomains.coefficientDimension),
      nativePairCoefficient (WithLp.ofLp (frame (PiLp.basisFun 2 ℝ (Fin 12) i))).2
        (ASDGeometry.complementaryPair (Fin.castAdd 3 k)) c ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  let bas := PiLp.basisFun 2 ℝ (Fin 12)
  have hCol (i : Fin 12) : (WithLp.ofLp (frame (bas i))).2 = 0 := by
    apply native_selfdual_zero_of_first_three_pairs S q _ (hFrame (bas i))
    intro k c
    have hp := original_selfdual_zero_value_has_same_orientation_pair_relation
      S q (WithLp.ofLp (frame (bas i))).2 (hFrame (bas i)) (Fin.castAdd 3 k) c
    rw [hn i k c, mul_zero] at hp
    exact hp
  let L : EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] NativeZeroValue :=
    (LinearMap.fst ℝ NativeZeroValue NativeTwoValue).comp
      ((WithLp.linearEquiv 2 ℝ (NativeZeroValue × NativeTwoValue)).toLinearMap.comp
        frame.toLinearMap)
  let B : EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] NativeTwoValue :=
    (LinearMap.snd ℝ NativeZeroValue NativeTwoValue).comp
      ((WithLp.linearEquiv 2 ℝ (NativeZeroValue × NativeTwoValue)).toLinearMap.comp
        frame.toLinearMap)
  have hB (v : EuclideanSpace ℝ (Fin 12)) : B v = 0 := by
    have hb (i : Fin 12) : B (bas i) = 0 := hCol i
    rw [← bas.sum_repr v, map_sum]
    simp only [map_smul, hb, smul_zero, Finset.sum_const_zero]
  have hL : Function.Injective L := by
    intro x y hxy
    apply frame.injective
    apply (WithLp.equiv 2 (NativeZeroValue × NativeTwoValue)).injective
    apply Prod.ext hxy
    change B x = B y
    rw [hB, hB]
  have hr : ASDDomains.coefficientDimension = 3 := by
    change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
    rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  have h0 : Module.finrank ℝ NativeZeroValue = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ
      ((Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension)) = 3
    simp [hr]
  have hd := LinearMap.finrank_le_finrank_of_injective hL
  have hbad : 12 ≤ 3 := by simpa [h0] using hd
  omega

/-- AE measurable columns in the original self-dual fiber force AE
measurability of the original preferred orientation sign itself. -/
theorem original_orientation_sign_aestronglyMeasurable_of_same_target_frame :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (frame : ASDGeometry.Complement S.completion →
      EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (∀ v, AEStronglyMeasurable (fun q => frame q v) S.measure) →
      (∀ᵐ q ∂S.measure, ∀ v,
        (WithLp.ofLp (frame q v)).2 ∈ nativeSelfDualValues S q) →
      AEStronglyMeasurable (preferredOrientationSign S.completion) S.measure := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro frame hColumns hFiber
  let Idx := Fin 12 × Fin 3 × Fin ASDDomains.coefficientDimension
  let bas := PiLp.basisFun 2 ℝ (Fin 12)
  let a : Idx → ASDGeometry.Complement S.completion → ℝ := fun z q =>
    nativePairCoefficient (WithLp.ofLp (frame q (bas z.1))).2
      (Fin.castAdd 3 z.2.1) z.2.2
  let b : Idx → ASDGeometry.Complement S.completion → ℝ := fun z q =>
    nativePairCoefficient (WithLp.ofLp (frame q (bas z.1))).2
      (ASDGeometry.complementaryPair (Fin.castAdd 3 z.2.1)) z.2.2
  have hm (i : Fin 12) (l : Fin 6) (c : Fin ASDDomains.coefficientDimension) :
      AEStronglyMeasurable (fun q =>
        nativePairCoefficient (WithLp.ofLp (frame q (bas i))).2 l c) S.measure := by
    have hc : Continuous (fun z : NativeTargetValue =>
        nativePairCoefficient (WithLp.ofLp z).2 l c) := by
      dsimp [nativePairCoefficient]
      fun_prop
    exact hc.comp_aestronglyMeasurable (hColumns (bas i))
  apply same_scalar_aestronglyMeasurable_of_finite_probe_products S.measure
    (preferredOrientationSign S.completion) a b (fun z => hm _ _ _) (fun z => hm _ _ _)
  · filter_upwards [hFiber] with q hq
    intro z
    exact original_selfdual_zero_value_has_same_orientation_pair_relation S q _
      (hq (bas z.1)) _ _
  · filter_upwards [hFiber] with q hq
    obtain ⟨i, k, c, hne⟩ := same_twelve_frame_has_nonzero_selfdual_probe S q (frame q) hq
    exact ⟨(i, k, c), hne⟩

/-- The exact contract IY alone supplies the original orientation sign's AE
measurability through its unchanged twelve-dimensional physical readout. -/
theorem same_original_IY_forces_original_orientation_sign_aestronglyMeasurable
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      AEStronglyMeasurable (preferredOrientationSign S.completion) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY₁ hTY₁ IY targetFrame hRead
  apply original_orientation_sign_aestronglyMeasurable_of_same_target_frame S targetFrame
  · exact original_target_frame_columns_are_aestronglyMeasurable S hGeom TY₁ IY targetFrame hRead
  · exact original_target_frame_range_is_in_same_selfdual_fiber_ae S targetFrame
      (original_target_frame_columns_have_same_selfdual_two_row S hGeom TY₁ hTY₁ IY targetFrame hRead)

abbrev NativeOneValue :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0

/-- The same signed native bracket coefficient is measurable on every measured
original one-form row. Only the sign already recovered from IY is used. -/
theorem same_native_model_coefficient_aestronglyMeasurable :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    AEStronglyMeasurable (preferredOrientationSign S.completion) S.measure →
      ∀ (a : ASDGeometry.Complement S.completion → NativeOneValue),
        AEStronglyMeasurable a S.measure →
        AEStronglyMeasurable (fun q => modelRows ASDDomains.coefficientDimension
          ASDDomains.coefficientBasis (preferredOrientationSign S.completion q) (a q))
          S.measure := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hSign a ha
  classical
  let good : Set (ASDGeometry.Complement S.completion) :=
    {q | 0 < preferredOrientationSign S.completion q}
  have hgood : NullMeasurableSet good S.measure :=
    nullMeasurableSet_lt aemeasurable_const hSign.aemeasurable
  let pos := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis 1
  let neg := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis (-1)
  have hp := pos.continuous.comp_aestronglyMeasurable ha
  have hn := neg.continuous.comp_aestronglyMeasurable ha
  have hsplit := (hp.indicator₀ hgood).add (hn.indicator₀ hgood.compl)
  apply hsplit.congr
  apply Eventually.of_forall
  intro q
  have hs : preferredOrientationSign S.completion q = 1 ∨
      preferredOrientationSign S.completion q = -1 := by
    unfold preferredOrientationSign
    split <;> simp
  rcases hs with hs | hs <;> simp [good, hs, pos, neg]

/-- The exact original signed trace/self-dual bracket rows are measurable for
measured original inputs, including rough physical realizations. -/
theorem same_native_model_bracket_rows_aestronglyMeasurable :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    AEStronglyMeasurable (preferredOrientationSign S.completion) S.measure →
      ∀ (a b : ASDGeometry.Complement S.completion → NativeOneValue),
        AEStronglyMeasurable a S.measure → AEStronglyMeasurable b S.measure →
        AEStronglyMeasurable (fun q => modelRows ASDDomains.coefficientDimension
          ASDDomains.coefficientBasis (preferredOrientationSign S.completion q) (a q) (b q))
          S.measure := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hSign a b ha hb
  have hc := same_native_model_coefficient_aestronglyMeasurable S hSign a ha
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hc.prodMk hb)

/-- The actual native coefficient has the same global L4 bound once its original
one-form row does. This is the unchanged coefficient, not a new frame. -/
theorem same_native_model_coefficient_memLp_four :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    AEStronglyMeasurable (preferredOrientationSign S.completion) S.measure →
      ∀ (a : ASDGeometry.Complement S.completion → NativeOneValue), MemLp a 4 S.measure →
      MemLp (fun q => modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (preferredOrientationSign S.completion q) (a q)) 4 S.measure ∧
      ∃ C > (0 : ℝ), ∀ q,
        ‖modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
          (preferredOrientationSign S.completion q) (a q)‖ ≤ C * ‖a q‖ := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hSign a ha
  let pos := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis 1
  let neg := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis (-1)
  let C := max ‖pos‖ ‖neg‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbd (q : ASDGeometry.Complement S.completion) :
      ‖modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (preferredOrientationSign S.completion q) (a q)‖ ≤ C * ‖a q‖ := by
    have hs : preferredOrientationSign S.completion q = 1 ∨
        preferredOrientationSign S.completion q = -1 := by
      unfold preferredOrientationSign
      split <;> simp
    rcases hs with hs | hs
    · rw [hs]
      exact (pos.le_opNorm (a q)).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    · rw [hs]
      exact (neg.le_opNorm (a q)).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
  refine ⟨(ha.norm.const_smul C).mono'
    (same_native_model_coefficient_aestronglyMeasurable S hSign a ha.aestronglyMeasurable)
    (.of_forall fun q => ?_), C, hC, hbd⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using hbd q

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability
