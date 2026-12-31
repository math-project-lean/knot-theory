import Pro002V004.EndSourceParts.Part04

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalCylinderLiteralTensorProfiles
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndRetainedReferenceAbsorption

/-- The actual reference output of a retained native core is supported
where the original cutoff is nonzero. Therefore the same auxiliary time
return fixes it. Density of those original cores gives the completed
reference identity; no new locality assumption is imposed on the operator. -/
theorem same_native_cutoff_core_support_absorbs_the_auxiliary_reference_return
    {Core X P V : Type*} {B E : Type}
    [MeasurableSpace P] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (physical : Measure P) (U : Set P) (q : B × HalfTime → P)
    (hMP : MeasurePreserving q (mu.prod halfTimeMeasure) (physical.restrict U))
    (F : B × HalfTime → V →L[ℝ] E)
    (half : Lp V 2 physical →L[ℝ] Lp E 2 (mu.prod halfTimeMeasure))
    (hHalf : ∀ y, (fun p => half y p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => F p (y (q p)))
    (core : Core → X) (hDense : DenseRange core)
    (M : X →L[ℝ] X) (PRef : X →L[ℝ] Lp V 2 physical)
    (chi : P → ℝ)
    (hCoreSupport : ∀ a, ∀ᵐ z ∂physical, chi z = 0 → PRef (M (core a)) z = 0)
    (rho : ℝ → ℝ)
    (hRho : ∀ p : B × HalfTime, chi (q p) ≠ 0 → rho p.2.val = 1)
    (W : Lp (Lp E 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp E 2 mu) 2 (volume : Measure ℝ))
    (hW : ∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) :
    ∀ x, W (fullCylinderLinearProfile (half (PRef (M x)))) =
      fullCylinderLinearProfile (half (PRef (M x))) := by
  let read := fullCylinderLinearProfile.toContinuousLinearMap.comp
    (half.comp (PRef.comp M))
  have hCore (a : Core) : W (read (core a)) = read (core a) := by
    apply same_absorbed_halfline_cutoff_fixes_the_original_full_profile
      mu rho W hW (half (PRef (M (core a))))
    have hs := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hCoreSupport a))
    filter_upwards [hHalf (PRef (M (core a))),hs] with p hp hs
    rw [hp]
    by_cases h : chi (q p) = 0
    · rw [hs h,map_zero,smul_zero]
    · rw [hRho p h,one_smul]
  have hAll := hDense.equalizer (W.comp read).continuous read.continuous (funext hCore)
  intro x
  exact congrFun hAll x

end Pro002V004.OriginalEndRetainedReferenceAbsorption
end

end -- isolated original source unit
