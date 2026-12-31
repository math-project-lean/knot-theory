import KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
local notation "RI" => 𝓘(ℝ, ℝ)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods

open private actual_outward_scalar actual_clock_realizes_small_radius
  actual_outward_clock_licensed cartan_im_read from
  KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod

private theorem collar_unique (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (freq : ℝ)
    (β γ : CircleForm) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (hb : NativeCollarNormalForm K A freq β r)
    (hg : NativeCollarNormalForm K A freq γ R) : β = γ := by
  let ρ := min (min r R) (innerRadius K)
  have hρ : 0 < ρ := lt_min (lt_min hr hR) (innerRadius_pos K)
  have hi : ρ / 2 < innerRadius K := (half_lt_self hρ).trans_le (min_le_right _ _)
  obtain ⟨a,ha⟩ := actual_clock_realizes_small_radius K (ρ/2) (half_pos hρ) hi
  let y := collarInnerSource K (outwardClockLift 0 a 0)
  have hy : ‖y.val.2‖ < min r R :=
    ((actual_outward_clock_licensed K 0 a 0).trans ha).trans_lt
      ((half_lt_self hρ).trans_le (min_le_left _ _))
  funext s
  apply ContinuousLinearMap.ext
  intro v
  let p : nativeTubeSourceOpen K := ⟨(s,y.val.2),y.property.1,y.property.2⟩
  let w : TangentSpace sourceModel (p : Source) := (v,0)
  let u := (nativeTubeSourceDerivativeEquiv K p).symm w
  have h := add_left_cancel ((hb p (lt_of_lt_of_le hy (min_le_left _ _)) u).symm.trans
    (hg p (lt_of_lt_of_le hy (min_le_right _ _)) u))
  have hu : nativeTubeSourceDerivativeEquiv K p u = w :=
    (nativeTubeSourceDerivativeEquiv K p).apply_symm_apply w
  rw [hu] at h
  exact (cartan_im_read (β s v)).symm.trans
    ((congrArg (fun M : Matrix2 => (M 0 0).im) h).trans (cartan_im_read (γ s v)))

private def rimDensity4503 (β : CircleForm) (θ : ℝ) : ℝ :=
  β (Circle.exp θ) (realCurveTangent (𝓡 1) Circle.exp θ)

private theorem rimDensity4503_comp (β : CircleForm) (f : ℝ → ℝ) (t c : ℝ)
    (h : HasDerivAt f c t) :
    β ((Circle.exp ∘ f) t) (realCurveTangent (𝓡 1) (Circle.exp ∘ f) t) =
      c • rimDensity4503 β (f t) := by
  unfold rimDensity4503 realCurveTangent
  rw [mfderiv_comp t ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
    h.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
  change β (Circle.exp (f t)) (mfderiv RI (𝓡 1) Circle.exp (f t)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f t)).symm (fderiv ℝ f t 1))) = _
  rw [fderiv_apply_one_eq_deriv, h.deriv, ← map_smul, ← map_smul, ← map_smul,
    smul_eq_mul, mul_one]

private theorem angular_period (β : CircleForm) :
    (∫ θ in Icc (-Real.pi) Real.pi, rimDensity4503 β θ) = sourceBetaPeriod β := by
  have hp : Periodic (rimDensity4503 β) (2 * Real.pi) := by
    intro t
    let f := fun s : ℝ => s + 2 * Real.pi
    have hf : Circle.exp ∘ f = Circle.exp := funext Circle.exp_add_two_pi
    have h := rimDensity4503_comp β f t 1 ((hasDerivAt_id t).add_const _)
    rw [hf, one_smul] at h
    exact h.symm
  have h₁ := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h₁
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]), h₁]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (rimDensity4503 β) (2 * Real.pi)
  rw [mul_zero,mul_one] at hs
  rw [← hs, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr (fun t _ =>
    (rimDensity4503_comp β (fun u => 2 * Real.pi * u) t (2 * Real.pi)
      (hasDerivAt_const_mul (2 * Real.pi))).symm)

private theorem incoming_eq_outward_zero
    (A : TangentMatrixForm (𝓡 3) (M := Complement unknotRepresentative)) (a : ℝ) :
    incomingPreferredRealPeriod A a = outwardRealPeriod unknotRepresentative 0 a A := by
  let K := unknotRepresentative
  let F := collarOpenCover (innerRadius K) (innerRadius_pos K)
  have he : outwardClock K 0 a = (collarTubeMap K ∘ F) ∘ clockLift a := by
    have h : outwardClockLift 0 a = clockLift a := by
      funext t
      simp [outwardClockLift, clockLift]
    rw [outwardClock,h]
    rfl
  change _ = outwardRealPeriod K 0 a A
  unfold incomingPreferredRealPeriod outwardRealPeriod
  rw [he]
  apply intervalIntegral.integral_congr
  intro t _
  let w := clockLift a t
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (deriv (clockLift a) t)
  have hf := collarOpenCover_contMDiff (innerRadius K) (innerRadius_pos K)
  have hg := collarTubeMap_contMDiff K
  have hL : ContDiff ℝ ∞ (clockLift a) :=
    (contDiff_const.mul contDiff_id).prodMk (contDiff_const.prodMk contDiff_const)
  have hc := coordinatePullback_comp (𝓡 3) A (collarTubeMap K ∘ F) (clockLift a) t
    ((hg.comp hf).mdifferentiableAt (by simp)) (hL.differentiable (by simp) t)
  have hv := congrArg (fun L : ℝ →L[ℝ] Matrix2 => (L 1 0 0).im) hc
  simp only [coordinatePullback_apply, pullbackForm_apply, fderiv_apply_one_eq_deriv] at hv
  refine Eq.trans ?_ hv.symm
  have hd := mfderiv_comp_apply w (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) u
  exact congrArg (fun v => (A (collarTubeMap K (F w)) v 0 0).im) hd.symm

private theorem incoming_zero
    (A : TangentMatrixForm (𝓡 3) (M := Complement unknotRepresentative)) (freq : ℝ)
    (β : CircleForm) (R : ℝ) (hR : 0 < R)
    (hc : NativeCollarNormalForm unknotRepresentative A freq β R)
    (hi : ∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
      incomingPreferredRealPeriod A a = 0) :
    sourceBetaPeriod β = 0 := by
  let ρ := min R (collarExtensionInnerRadius unknotRepresentative)
  have hρ : 0 < ρ := lt_min hR (collarExtensionInnerRadius_pos _)
  have hs : ρ / 2 < collarExtensionInnerRadius unknotRepresentative :=
    (half_lt_self hρ).trans_le (min_le_right _ _)
  obtain ⟨a,ha⟩ := actual_incoming_preferred_radius_covers_every_small_positive_radius
    (ρ / 2) (half_pos hρ) hs
  have hr : outwardClockRadius unknotRepresentative a < R :=
    ha.trans_lt ((half_lt_self hρ).trans_le (min_le_left _ _))
  refine Eq.trans ?_ (hi a (ha.trans_lt hs))
  rw [incoming_eq_outward_zero]
  apply intervalIntegral.integral_congr
  intro t _
  simpa only [Int.cast_zero, zero_mul, mul_zero, sub_zero] using
    (actual_outward_scalar unknotRepresentative A freq R β hc 0 a hr t).symm


theorem the_two_actual_native_collar_forms_have_the_signed_reference_and_zero_incoming_periods :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    ∀ (A : TangentMatrixForm (𝓡 3) (M := Complement unknotRepresentative))
      (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
      (∀ e, 0 < r e) →
      NativeCollarNormalForm (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (referenceB m hm x.val).form x.val (β true) (r true) →
      NativeCollarNormalForm unknotRepresentative A x.val (β false) (r false) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod A a = 0) →
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 := by
  intro m hm x hx ν ell hν hc A β r hr hout hin hz
  obtain ⟨_,_,_,_,_,_,_,hcal,_⟩ :=
    the_same_actual_boundary_has_real_zero_preferred_longitude_and_signed_beta.{0}
      m hm x hx ν ell hν hc
  have he := collar_unique (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (referenceB m hm x.val).form x.val (β true)
    (sourceBeta m hm x.val (targetReferenceBeta m hm x.val))
    (r true) (r0 m hm) (hr true) (SourceOriginalCollarGaugeNormalization.radius_spec m hm).1
    hout (SourceOriginalCollarGaugeNormalization.reference_collar m hm x.val)
  constructor
  · refine (angular_period (β true)).trans ?_
    rw [he, hcal]
    ring
  · exact (angular_period (β false)).trans (incoming_zero A x.val (β false) (r false) (hr false) hin hz)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    ∀ (A : TangentMatrixForm (𝓡 3) (M := Complement unknotRepresentative))
      (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
      (∀ e, 0 < r e) →
      NativeCollarNormalForm (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (referenceB m hm x.val).form x.val (β true) (r true) →
      NativeCollarNormalForm unknotRepresentative A x.val (β false) (r false) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod A a = 0) →
        (∫ θ in Icc (-Real.pi) Real.pi, β true (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) =
          -(x.val * (2 * Real.pi)) * (correctionInteger m : ℝ) ∧
        (∫ θ in Icc (-Real.pi) Real.pi, β false (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = 0 := the_two_actual_native_collar_forms_have_the_signed_reference_and_zero_incoming_periods

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeCollarLongitudesHaveTheirExactRealRimPeriods
