import Pro002V004.EndSourceParts.Part04

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalCylinderLiteralTensorProfiles
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndNativeEntranceReferenceRow
open Pro002V004.OriginalHalfLineContinuousGraphReads

/-- Literal scalar multiplication on the same halfline classes becomes
the given full-time multiplier through the original profile. -/
theorem same_literal_halfline_time_read_has_its_given_full_profile
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (rho : ℝ → ℝ)
    (W : Lp (Lp E 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp E 2 mu) 2 (volume : Measure ℝ))
    (hW : ∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t)
    (f g : Lp E 2 (mu.prod halfTimeMeasure))
    (hRead : (fun p => g p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => rho p.2.val • f p) :
    fullCylinderLinearProfile g = W (fullCylinderLinearProfile f) := by
  have h := same_full_profile_commutes_with_the_literal_boundary_and_time_read
    mu rho (ContinuousLinearMap.id ℝ E) W hW f g hRead
  have hId : ((ContinuousLinearMap.id ℝ E).compLpL 2 mu).compLpL 2 (volume : Measure ℝ)
      (fullCylinderLinearProfile f) = fullCylinderLinearProfile f := by
    apply Lp.ext
    filter_upwards [((ContinuousLinearMap.id ℝ E).compLpL 2 mu).coeFn_compLpL (fullCylinderLinearProfile f)] with t ht
    rw [ht]
    apply Lp.ext
    exact (ContinuousLinearMap.id ℝ E).coeFn_compLpL (fullCylinderLinearProfile f t)
  exact h.trans (congrArg W hId)

/-- The native zero, time and Hessian rows on the original dense cores
give the completed entrance its exact signed reference row. The profile
and both temporal multipliers are the supplied original maps. -/
theorem same_original_native_core_profiles_give_the_exact_completed_entrance_row
    {Core X : Type*} {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (core : Core → X) (hDense : DenseRange core)
    (rho : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (C0 C1 : ℝ) (hRhoBound : ∀ t, ‖rho t‖ ≤ C0)
    (hDerivBound : ∀ t, ‖deriv rho t‖ ≤ C1) :
    let Half := Lp E 2 (mu.prod halfTimeMeasure)
    let L := Lp (Lp E 2 mu) 2 (volume : Measure ℝ)
    ∀ (W DW : L →L[ℝ] L),
      (∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) →
      (∀ f, (fun t => DW f t) =ᵐ[(volume : Measure ℝ)] fun t => deriv rho t • f t) →
    ∀ (read0 readTime readSpace reference : X →L[ℝ] Half)
      (c d b : Core → B × HalfTime → E),
      (∀ a, (fun p => read0 (core a) p) =ᵐ[mu.prod halfTimeMeasure] c a) →
      (∀ a, (fun p => readTime (core a) p) =ᵐ[mu.prod halfTimeMeasure] d a) →
      (∀ a, (fun p => readSpace (core a) p) =ᵐ[mu.prod halfTimeMeasure] b a) →
    ∀ (sigma shift : ℝ),
      reference = sigma • readTime + readSpace + shift • read0 →
    ∀ (Cyl : ClosedSubmodule ℝ (L × L × L)) (I : X →L[ℝ] Cyl)
      (Pi : Cyl →L[ℝ] L),
      (∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1) →
      (∀ a,
        ((I (core a)).val.1 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p => rho p.2.val • c a p))) ∧
        ((I (core a)).val.2.1 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p =>
            deriv rho p.2.val • c a p + rho p.2.val • d a p))) ∧
        ((I (core a)).val.2.2 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p => rho p.2.val • b a p)))) →
      ∀ x, Pi (I x) = W (fullCylinderLinearProfile (reference x)) +
        sigma • DW (fullCylinderLinearProfile (read0 x)) := by
  intro Half L W DW hW hDW read0 readTime readSpace reference c d b
    hRead0 hReadTime hReadSpace sigma shift hReference Cyl I Pi hPi hI
  have hTimeMeas : Measurable (fun p : B × HalfTime => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  obtain ⟨M,hM⟩ := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := E) (mu.prod halfTimeMeasure) (fun p : B × HalfTime => rho p.2.val)
      (hRho.continuous.measurable.comp hTimeMeas).aestronglyMeasurable C0
      (Eventually.of_forall fun p => hRhoBound p.2.val)
  obtain ⟨DM,hDM⟩ := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := E) (mu.prod halfTimeMeasure) (fun p : B × HalfTime => deriv rho p.2.val)
      ((hRho.continuous_deriv (by simp)).measurable.comp hTimeMeas).aestronglyMeasurable C1
      (Eventually.of_forall fun p => hDerivBound p.2.val)
  let profile : Half →L[ℝ] L := fullCylinderLinearProfile.toContinuousLinearMap
  have hProfile (f : Half) : profile (M f) = W (profile f) :=
    same_literal_halfline_time_read_has_its_given_full_profile mu rho W hW f (M f) (hM f)
  have hDProfile (f : Half) : profile (DM f) = DW (profile f) :=
    same_literal_halfline_time_read_has_its_given_full_profile
      mu (deriv rho) DW hDW f (DM f) (hDM f)
  have hReferenceAt (x : X) : profile (reference x) =
      sigma • profile (readTime x) + profile (readSpace x) + shift • profile (read0 x) := by
    have h := congrArg (fun F => F x) hReference
    change reference x = sigma • readTime x + readSpace x + shift • read0 x at h
    rw [h,map_add,map_add,map_smul,map_smul]
  have hCoreEq (a : Core) : Pi (I (core a)) =
      W (profile (reference (core a))) + sigma • DW (profile (read0 (core a))) := by
    let x := core a
    have h0 : (fun p => M (read0 x) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => rho p.2.val • c a p := by
      filter_upwards [hM (read0 x),hRead0 a] with p hm hc
      rw [hm,hc]
    have h1 : (fun p => (DM (read0 x) + M (readTime x)) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => deriv rho p.2.val • c a p + rho p.2.val • d a p := by
      filter_upwards [Lp.coeFn_add (DM (read0 x)) (M (readTime x)),
        hDM (read0 x),hM (readTime x),hRead0 a,hReadTime a]
        with p ha hd hm hc ht
      simp only [_root_.Pi.add_apply] at ha
      rw [ha,hd,hm,hc,ht]
    have h2 : (fun p => M (readSpace x) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => rho p.2.val • b a p := by
      filter_upwards [hM (readSpace x),hReadSpace a] with p hm hb
      rw [hm,hb]
    have hv : (I x).val.1 = W (profile (read0 x)) := by
      have h := same_halfline_coefficient_class_has_the_given_full_profile
        (M (read0 x)) _ h0 (I x).val.1 (hI a).1
      exact h.symm.trans (hProfile (read0 x))
    have ht : (I x).val.2.1 = DW (profile (read0 x)) + W (profile (readTime x)) := by
      have h := same_halfline_coefficient_class_has_the_given_full_profile
        (DM (read0 x) + M (readTime x)) _ h1 (I x).val.2.1 (hI a).2.1
      calc
        (I x).val.2.1 = profile (DM (read0 x) + M (readTime x)) := h.symm
        _ = profile (DM (read0 x)) + profile (M (readTime x)) := map_add _ _ _
        _ = _ := by rw [hDProfile,hProfile]
    have hb : (I x).val.2.2 = W (profile (readSpace x)) := by
      have h := same_halfline_coefficient_class_has_the_given_full_profile
        (M (readSpace x)) _ h2 (I x).val.2.2 (hI a).2.2
      exact h.symm.trans (hProfile (readSpace x))
    change Pi (I x) = W (profile (reference x)) + sigma • DW (profile (read0 x))
    rw [hPi,hv,ht,hb,hReferenceAt,map_add,map_add,map_smul,map_smul,smul_add]
    abel
  let left : X →L[ℝ] L := Pi.comp I
  let right : X →L[ℝ] L :=
    W.comp (profile.comp reference) + sigma • DW.comp (profile.comp read0)
  have hAll := hDense.equalizer left.continuous right.continuous (funext hCoreEq)
  intro x
  exact congrFun hAll x

end Pro002V004.OriginalEndNativeEntranceReferenceRow
end

end -- isolated original source unit
