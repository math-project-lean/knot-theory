import Pro002V004.OriginalGlobalAndEndReferenceFoundation
import Pro002V004.EndSourceParts.Part04

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace ContDiff
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalCylinderLiteralTensorProfiles
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndTargetCutoffRows

/-- The actual end indicator roundtrip returns precisely the retained
target cutoff on its original global L2 carrier. -/
theorem same_end_indicator_roundtrip_returns_the_original_target_cutoff
    {P E L : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (mu : Measure P) (U : Set P)
    (T : Lp E 2 mu →L[ℝ] L) (N : L →L[ℝ] Lp E 2 mu)
    (hNT : ∀ y, (fun q => N (T y) q) =ᵐ[mu] U.indicator y)
    (chi : P → ℝ) (M : Lp E 2 mu →L[ℝ] Lp E 2 mu)
    (hM : ∀ y, (fun q => M y q) =ᵐ[mu] fun q => chi q • y q)
    (hOff : ∀ q, q ∉ U → chi q = 0) :
    N.comp (T.comp M) = M := by
  apply ContinuousLinearMap.ext
  intro y
  apply Lp.ext
  filter_upwards [hNT (M y),hM y] with q hnt hm
  change N (T (M y)) q = M y q
  rw [hnt]
  by_cases hq : q ∈ U
  · exact Set.indicator_of_mem hq _
  · rw [Set.indicator_of_notMem hq,hm,hOff q hq,zero_smul]

/-- Reading and returning any global target becomes the identity after
the same retained cutoff, because its support lies in the actual end. -/
theorem same_end_indicator_roundtrip_is_identity_after_the_original_target_cutoff
    {P E L : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (mu : Measure P) (U : Set P)
    (T : Lp E 2 mu →L[ℝ] L) (N : L →L[ℝ] Lp E 2 mu)
    (hNT : ∀ y, (fun q => N (T y) q) =ᵐ[mu] U.indicator y)
    (chi : P → ℝ) (M : Lp E 2 mu →L[ℝ] Lp E 2 mu)
    (hM : ∀ y, (fun q => M y q) =ᵐ[mu] fun q => chi q • y q)
    (hOff : ∀ q, q ∉ U → chi q = 0) :
    M.comp (N.comp T) = M := by
  apply ContinuousLinearMap.ext
  intro y
  apply Lp.ext
  filter_upwards [hM (N (T y)),hNT y,hM y] with q hm hnt hy
  change M (N (T y)) q = M y q
  rw [hm,hnt,hy]
  by_cases hq : q ∈ U
  · rw [Set.indicator_of_mem hq]
  · rw [hOff q hq,zero_smul,zero_smul]

/-- The actual Borel target read commutes with the literal retained scalar
cutoff, on the very same pointwise coordinate isometries. -/
theorem same_actual_end_target_read_keeps_the_given_cutoff
    {P C E V : Type*} [MeasurableSpace P] [MeasurableSpace C]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (mu : Measure P) (nu : Measure C) (U : Set P) (j : C → P)
    (hMP : MeasurePreserving j nu (mu.restrict U))
    (F : C → E ≃ₗᵢ[ℝ] V)
    (half : Lp E 2 mu →L[ℝ] Lp V 2 nu)
    (hHalf : ∀ y, (fun c => half y c) =ᵐ[nu] fun c => F c (y (j c)))
    (chi : P → ℝ) (M : Lp E 2 mu →L[ℝ] Lp E 2 mu)
    (hM : ∀ y, (fun q => M y q) =ᵐ[mu] fun q => chi q • y q) :
    ∀ y, (fun c => half (M y) c) =ᵐ[nu] fun c => chi (j c) • half y c := by
  intro y
  have hp := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hM y))
  filter_upwards [hHalf (M y),hHalf y,hp] with c hm hy hp
  rw [hm,hy,hp,map_smul]

/-- The same auxiliary time return is absorbed by the actual retained
target cutoff, while its derivative is annihilated before cylinder extension.
The support premise is the original retained χ support. -/
theorem same_retained_target_cutoff_absorbs_both_auxiliary_time_rows
    {B E Y : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (half : Y →L[ℝ] Lp E 2 (mu.prod halfTimeMeasure))
    (M : Y →L[ℝ] Y) (chi : B × HalfTime → ℝ)
    (hHalf : ∀ y, (fun c => half (M y) c) =ᵐ[mu.prod halfTimeMeasure]
      fun c => chi c • half y c)
    (rho drho : ℝ → ℝ)
    (hRho : ∀ c : B × HalfTime, chi c ≠ 0 → rho c.2.val = 1)
    (hDrho : ∀ c : B × HalfTime, chi c * drho c.2.val = 0)
    (Rho DRho : Lp (Lp E 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp E 2 mu) 2 (volume : Measure ℝ))
    (hRhoRead : ∀ f, (fun t => Rho f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t)
    (hDrhoRead : ∀ f, (fun t => DRho f t) =ᵐ[(volume : Measure ℝ)] fun t => drho t • f t) :
    (∀ y, Rho (fullCylinderLinearProfile (half (M y))) =
      fullCylinderLinearProfile (half (M y))) ∧
    (∀ y, DRho (fullCylinderLinearProfile (half (M y))) = 0) := by
  constructor
  · intro y
    apply same_absorbed_halfline_cutoff_fixes_the_original_full_profile
      mu rho Rho hRhoRead (half (M y))
    filter_upwards [hHalf y] with c hc
    rw [hc]
    by_cases h : chi c = 0
    · rw [h,zero_smul,smul_zero]
    · rw [hRho c h,one_smul]
  · intro y
    apply same_annihilated_halfline_coefficient_has_zero_full_time_product
      mu drho DRho hDrhoRead (half (M y))
    filter_upwards [hHalf y] with c hc
    rw [hc,smul_smul,mul_comm, hDrho,zero_smul]

end Pro002V004.OriginalEndTargetCutoffRows
end

end -- isolated original source unit
