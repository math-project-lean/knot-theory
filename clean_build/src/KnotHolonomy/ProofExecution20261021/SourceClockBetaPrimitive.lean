import KnotHolonomy.ProofExecution20261021.SourceNativeClockLog
import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000

/-
F1 draft only. No Native/whole-type/interface verification has been run.
Original clock02/R1, original Circle and full longitudinal target beta are used.
All external beta parameters are fixed in each spatial theorem.
No global angular lift, zero-period assumption, G/B, cover gauge or domain claim.
Selected native tangent/cast elaborations remain unverified in REGISTRATION_DRAFT.
-/

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotComplement
open KnotHolonomy.ProofExecution20261021 SourceMarkedFamilyAlignment
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open scoped Manifold ContDiff Interval

namespace KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive

open SourceNativeClockLog

noncomputable section

private theorem sourceCircleDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact
attribute [local instance] sourceCircleDimension

run_cmd do
  IO.FS.createDirAll "temp"
  IO.FS.writeFile "temp/SourceClockBetaPrimitive.LAST.txt" "F1:01:DATA"
  Lean.logInfo "SOURCE_CLOCK_BETA_PRIMITIVE:F1:01:DATA"

/-- The actual canonical unit of the flat real tangent space. -/
def realUnit (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1

/-- Same original source clock, and the full-axis real log proved in clock02. -/
def clockHomotopy (m : ℕ) (hm : 2 ≤ m) (p : Source) (t : ℝ) : Circle :=
  TwoBoxSourceClock.sourceDiffeomorph m p.1 * Circle.exp (t * clockLog m hm p)

def clockHomotopyVelocity (m : ℕ) (hm : 2 ≤ m) (p : Source) (t : ℝ) :
    TangentSpace (𝓡 1) (clockHomotopy m hm p t) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (clockHomotopy m hm p) t (realUnit t)

/-- Actual path integral, with standard real Lebesgue volume and interval 0..1. -/
def betaClockPrimitive (m : ℕ) (hm : 2 ≤ m)
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ) (p : Source) : ℝ :=
  ∫ t in (0 : ℝ)..1, beta (clockHomotopy m hm p t) (clockHomotopyVelocity m hm p t)

/-- Real lift coefficient, retaining the original exp tangent. -/
def betaLiftCoefficient (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (u : ℝ) : ℝ :=
  beta (Circle.exp u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u (realUnit u))

/-- This real primitive is not asserted to be periodic. -/
def betaLiftPrimitive (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (u : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..u, betaLiftCoefficient beta w

def referencePrimitive (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : Source → ℝ :=
  betaClockPrimitive m hm (targetReferenceBeta m hm omega)

def fullNativePrimitive (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) : Source → ℝ :=
  betaClockPrimitive m hm (targetFullNativeBeta m hm t)

def fullResiduePrimitive (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : Source → ℝ :=
  betaClockPrimitive m hm (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))

private def realUnitSection (t : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨t, realUnit t⟩

set_option backward.isDefEq.respectTransparency false in
private theorem realUnitSection_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞ realUnitSection := by
  apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := realUnit)).2
  change ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ))
  exact contDiff_const

private theorem realTangent_eq_smul_unit (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) t u) • realUnit t := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
  simp [realUnit]

set_option backward.isDefEq.respectTransparency false in
private theorem betaAlongCurve_contMDiff
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (gamma : ℝ → Circle) (hgamma : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ gamma) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ => beta (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) gamma t (realUnit t))) := by
  have ht := hgamma.contMDiff_tangentMap (m := ∞) (by simp)
  simpa only [Function.comp_def, tangentMap, realUnitSection] using
    hbeta.comp (ht.comp realUnitSection_contMDiff)

private theorem clockHomotopy_contMDiff (m : ℕ) (hm : 2 ≤ m) (p : Source) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (clockHomotopy m hm p) := by
  exact contMDiff_const.mul
    (contMDiff_circleExp.comp (contMDiff_id.mul contMDiff_const))

private theorem betaLiftCoefficient_contDiff
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2)) :
    ContDiff ℝ ∞ (betaLiftCoefficient beta) :=
  (betaAlongCurve_contMDiff beta hbeta Circle.exp contMDiff_circleExp).contDiff

private theorem betaLiftPrimitive_hasDerivAt
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2)) (u : ℝ) :
    HasDerivAt (betaLiftPrimitive beta) (betaLiftCoefficient beta u) u :=
  ((betaLiftCoefficient_contDiff beta hbeta).continuous.integral_hasStrictDerivAt 0 u).hasDerivAt

private theorem betaLiftPrimitive_contDiff
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2)) :
    ContDiff ℝ ∞ (betaLiftPrimitive beta) := by
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨fun u => (betaLiftPrimitive_hasDerivAt beta hbeta u).differentiableAt, ?_⟩
  have heq : fderiv ℝ (betaLiftPrimitive beta) =
      fun u => ContinuousLinearMap.toSpanSingleton ℝ (betaLiftCoefficient beta u) := by
    funext u
    exact (betaLiftPrimitive_hasDerivAt beta hbeta u).hasFDerivAt.fderiv
  rw [heq]
  exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).contDiff.comp
    (betaLiftCoefficient_contDiff beta hbeta)

run_cmd do
  IO.FS.writeFile "temp/SourceClockBetaPrimitive.LAST.txt" "F1:02:LIFT_FTC"
  Lean.logInfo "SOURCE_CLOCK_BETA_PRIMITIVE:F1:02:LIFT_FTC"

set_option backward.isDefEq.respectTransparency false in
private theorem affine_mfderiv_realUnit (a v t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + r * v) t (realUnit t) =
      v • realUnit (a + t * v) := by
  have hd : HasDerivAt (fun r : ℝ => a + r * v) v t := by
    simpa only [one_mul] using (hasDerivAt_mul_const (𝕜 := ℝ) (x := t) v).const_add a
  have hunit : (NormedSpace.fromTangentSpace (𝕜 := ℝ) t :
      TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ) (realUnit t) = 1 := by
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).apply_symm_apply 1
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    hunit, smul_eq_mul, one_mul]
  change v = v * (1 : ℝ)
  exact (mul_one v).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homotopy_integrand_eq_lift (m : ℕ) (hm : 2 ≤ m)
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (p : Source) (a : ℝ) (ha : Circle.exp a = TwoBoxSourceClock.sourceDiffeomorph m p.1)
    (t : ℝ) :
    beta (clockHomotopy m hm p t) (clockHomotopyVelocity m hm p t) =
      clockLog m hm p • betaLiftCoefficient beta (a + t * clockLog m hm p) := by
  have hfun : clockHomotopy m hm p =
      fun r : ℝ => Circle.exp (a + r * clockLog m hm p) := by
    funext r
    simp only [clockHomotopy, Circle.exp_add, ha]
  unfold clockHomotopyVelocity
  rw [hfun]
  have hlin : ContDiff ℝ ∞ (fun r : ℝ => a + r * clockLog m hm p) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  change beta (Circle.exp (a + t * clockLog m hm p))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        (Circle.exp ∘ (fun r : ℝ => a + r * clockLog m hm p)) t (realUnit t)) = _
  rw [mfderiv_comp_apply t
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
    (hlin.contMDiff.mdifferentiableAt (by simp)) (realUnit t)]
  rw [affine_mfderiv_realUnit]
  simp only [map_smul, betaLiftCoefficient]

private theorem primitive_eq_lift_difference (m : ℕ) (hm : 2 ≤ m)
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (p : Source) (a : ℝ) (ha : Circle.exp a = TwoBoxSourceClock.sourceDiffeomorph m p.1) :
    betaClockPrimitive m hm beta p =
      betaLiftPrimitive beta (a + clockLog m hm p) - betaLiftPrimitive beta a := by
  let v := clockLog m hm p
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => a + r * v) v t := by
    simpa only [one_mul] using (hasDerivAt_mul_const (𝕜 := ℝ) (x := t) v).const_add a
  have hb := (betaLiftCoefficient_contDiff beta hbeta).continuous
  calc
    betaClockPrimitive m hm beta p =
        ∫ t in (0 : ℝ)..1, v • betaLiftCoefficient beta (a + t * v) := by
      unfold betaClockPrimitive
      congr 1
      funext t
      exact homotopy_integrand_eq_lift m hm beta p a ha t
    _ = ∫ u in a..(a + v), betaLiftCoefficient beta u := by
      simpa only [Function.comp_def, zero_mul, add_zero, one_mul] using
        intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := 1)
          (fun t _ => hd t) continuous_const.continuousOn hb
    _ = betaLiftPrimitive beta (a + v) - betaLiftPrimitive beta a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => betaLiftPrimitive_hasDerivAt beta hbeta u)
        (hb.intervalIntegrable a (a + v))

/- Proof-local rotated clock angle; never part of the primitive Data. -/
private def localClockAngle (m : ℕ) (p0 p : Source) : ℝ :=
  Complex.arg (TwoBoxSourceClock.sourceDiffeomorph m p0.1 : ℂ) +
    Complex.arg (((TwoBoxSourceClock.sourceDiffeomorph m p0.1)⁻¹ *
      TwoBoxSourceClock.sourceDiffeomorph m p.1 : Circle) : ℂ)

private theorem localClockAngle_exp (m : ℕ) (p0 p : Source) :
    Circle.exp (localClockAngle m p0 p) = TwoBoxSourceClock.sourceDiffeomorph m p.1 := by
  simp only [localClockAngle, Circle.exp_add, Circle.exp_arg]
  simp [mul_assoc]

private theorem localClockAngle_contMDiffAt (m : ℕ) (p0 : Source) :
    ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ (localClockAngle m p0) p0 := by
  let q : Source → Circle := fun p =>
    (TwoBoxSourceClock.sourceDiffeomorph m p0.1)⁻¹ * TwoBoxSourceClock.sourceDiffeomorph m p.1
  have hq : ContMDiff sourceModel (𝓡 1) ∞ q :=
    contMDiff_const.mul ((TwoBoxSourceClock.sourceDiffeomorph m).contMDiff.comp contMDiff_fst)
  have hqc : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ (fun p => (q p : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hq
  have hlog : ContDiffAt ℝ ∞ Complex.log (q p0 : ℂ) := by
    have h := (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
    simpa [q] using h
  have harg : ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞
      (fun p => Complex.arg (q p : ℂ)) p0 := by
    have h := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp p0
      (hlog.contMDiffAt.comp p0 hqc.contMDiffAt)
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using h
  exact contMDiffAt_const.add harg

private theorem primitive_contMDiffAt (m : ℕ) (hm : 2 ≤ m)
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (p : Source) (hp : p ∈ (clockSourceOpen m hm : Set Source)) :
    ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ (betaClockPrimitive m hm beta) p := by
  have ha := localClockAngle_contMDiffAt m p
  have hv := (clockLog_contMDiffOn m hm).contMDiffAt ((clockSourceOpen m hm).isOpen.mem_nhds hp)
  have hP := (betaLiftPrimitive_contDiff beta hbeta).contMDiff
  have h := (hP.contMDiffAt.comp p (ha.add hv)).sub (hP.contMDiffAt.comp p ha)
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun q =>
    (primitive_eq_lift_difference m hm beta hbeta q (localClockAngle m p q)
      (localClockAngle_exp m p q)))

run_cmd do
  IO.FS.writeFile "temp/SourceClockBetaPrimitive.LAST.txt" "F1:03:LOCAL_CLOCK"
  Lean.logInfo "SOURCE_CLOCK_BETA_PRIMITIVE:F1:03:LOCAL_CLOCK"

/- Point-equality transport is made explicit before a native beta is evaluated. -/
private theorem beta_point_cast
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (q q' : Circle) (h : q = q') (w : TangentSpace (𝓡 1) q) :
    beta q' (tangentSpaceCast (𝓡 1) q q' w) = beta q w := by
  subst q'
  rfl

private theorem beta_germ_eq
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (f g : Source → Circle) (p : Source) (hfg : f =ᶠ[𝓝 p] g)
    (xi : TangentSpace sourceModel p) :
    beta (f p) (mfderiv sourceModel (𝓡 1) f p xi) =
      beta (g p) (mfderiv sourceModel (𝓡 1) g p xi) := by
  have he : f p = g p := hfg.eq_of_nhds
  have hD := hfg.mfderiv_eq (I := sourceModel) (I' := 𝓡 1)
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply]
  exact beta_point_cast beta (g p) (f p) he.symm _

set_option backward.isDefEq.respectTransparency false in
private theorem beta_exp_chain
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (h : Source → ℝ) (p : Source) (hh : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) h p)
    (xi : TangentSpace sourceModel p) :
    beta (Circle.exp (h p)) (mfderiv sourceModel (𝓡 1) (Circle.exp ∘ h) p xi) =
      betaLiftCoefficient beta (h p) * mvfderiv sourceModel h p xi := by
  rw [mfderiv_comp_apply p ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)) hh xi]
  rw [realTangent_eq_smul_unit (h p) (mfderiv sourceModel 𝓘(ℝ, ℝ) h p xi)]
  simp only [map_smul]
  simp [betaLiftCoefficient, mvfderiv, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private theorem liftPrimitive_chain_eq_beta
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (h : Source → ℝ) (p : Source) (hh : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) h p)
    (xi : TangentSpace sourceModel p) :
    mvfderiv sourceModel (betaLiftPrimitive beta ∘ h) p xi =
      beta (Circle.exp (h p)) (mfderiv sourceModel (𝓡 1) (Circle.exp ∘ h) p xi) := by
  rw [beta_exp_chain beta h p hh xi]
  rw [mvfderiv_comp_apply p
    ((betaLiftPrimitive_contDiff beta hbeta).contMDiff.mdifferentiableAt (by simp)) hh xi]
  rw [mvfderiv_eq_fderiv, (betaLiftPrimitive_hasDerivAt beta hbeta (h p)).hasFDerivAt.fderiv]
  simp [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/- Canonical real codomain readback; this does not identify unrelated Circle fibers. -/
private theorem mvfderiv_sub_real (f g : Source → ℝ) (p : Source)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f p)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) g p)
    (xi : TangentSpace sourceModel p) :
    mvfderiv sourceModel (f - g) p xi =
      mvfderiv sourceModel f p xi - mvfderiv sourceModel g p xi := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  rw [mfderiv_sub hf hg]
  rfl

private theorem primitive_axis (m : ℕ) (hm : 2 ≤ m)
    (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ) (s : Circle) :
    betaClockPrimitive m hm beta (s, 0) = 0 := by
  have hgamma : clockHomotopy m hm (s, 0) =
      fun _ : ℝ => TwoBoxSourceClock.sourceDiffeomorph m s := by
    funext t
    simp [clockHomotopy, clockLog_axis]
  unfold betaClockPrimitive clockHomotopyVelocity
  rw [hgamma]
  simp only [mfderiv_const, ContinuousLinearMap.zero_apply, map_zero,
    intervalIntegral.integral_zero]


theorem integrand_intervalIntegrable :
  ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞ (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2) → ∀ p : Source, IntervalIntegrable (fun t : ℝ => beta (clockHomotopy m hm p t) (clockHomotopyVelocity m hm p t)) MeasureTheory.volume (0 : ℝ) 1 := by
  intro m hm beta hbeta p
  exact ((betaAlongCurve_contMDiff beta hbeta (clockHomotopy m hm p)
    (clockHomotopy_contMDiff m hm p)).continuous).intervalIntegrable 0 1


theorem betaClockPrimitive_mvfderiv :
  ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞ (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2) →
  ∀ p : Source, p ∈ (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen m hm : Set Source) → ∀ xi : TangentSpace sourceModel p,
  mvfderiv sourceModel (betaClockPrimitive m hm beta) p xi =
    beta (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm p) (mfderiv sourceModel (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm) p xi) -
    beta (TwoBoxSourceClock.sourceDiffeomorph m p.1) (mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) p xi) := by
  intro m hm beta hbeta p hp xi
  let a : Source → ℝ := localClockAngle m p
  let v : Source → ℝ := clockLog m hm
  have ha : ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ a p := localClockAngle_contMDiffAt m p
  have hv : ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ v p :=
    (clockLog_contMDiffOn m hm).contMDiffAt ((clockSourceOpen m hm).isOpen.mem_nhds hp)
  have hP := (betaLiftPrimitive_contDiff beta hbeta).contMDiff
  have hfun : betaClockPrimitive m hm beta =
      (betaLiftPrimitive beta ∘ (a + v)) - (betaLiftPrimitive beta ∘ a) := by
    funext q
    exact primitive_eq_lift_difference m hm beta hbeta q (a q) (localClockAngle_exp m p q)
  have hsigma : (Circle.exp ∘ (a + v)) =ᶠ[𝓝 p] clockSigma m hm := by
    filter_upwards [(clockSourceOpen m hm).isOpen.mem_nhds hp] with q hq
    change Circle.exp (a q + v q) = clockSigma m hm q
    rw [Circle.exp_add, localClockAngle_exp]
    exact (clockLog_reconstruct m hm q hq).symm
  have hbase : (Circle.exp ∘ a) =ᶠ[𝓝 p]
      (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) :=
    Filter.Eventually.of_forall (fun q => localClockAngle_exp m p q)
  rw [hfun]
  rw [mvfderiv_sub_real _ _ p
    ((hP.contMDiffAt.comp p (ha.add hv)).mdifferentiableAt (by simp))
    ((hP.contMDiffAt.comp p ha).mdifferentiableAt (by simp)) xi]
  rw [liftPrimitive_chain_eq_beta beta hbeta (a + v) p
    ((ha.add hv).mdifferentiableAt (by simp)) xi]
  rw [liftPrimitive_chain_eq_beta beta hbeta a p (ha.mdifferentiableAt (by simp)) xi]
  exact congrArg₂ (fun x y : ℝ => x - y)
    (beta_germ_eq beta _ _ p hsigma xi) (beta_germ_eq beta _ _ p hbase xi)


theorem betaClockPrimitive_spatial_spec :
  ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞ (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2) →
  (∀ s : Circle, betaClockPrimitive m hm beta (s,0) = 0) ∧
  ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (betaClockPrimitive m hm beta) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen m hm) ∧
  (∀ (x : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m)), ‖x.val.2‖ < KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockRadius m hm →
    ∀ (u : TangentSpace sourceModel x),
    mvfderiv sourceModel (fun y : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m) => (betaClockPrimitive m hm beta) (y : Source)) x u =
      beta (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u)) -
      beta (TwoBoxSourceClock.sourceDiffeomorph m x.val.1) (mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u))) := by
  intro m hm beta hbeta
  refine ⟨primitive_axis m hm beta, ?_, ?_⟩
  · intro p hp
    exact (primitive_contMDiffAt m hm beta hbeta p hp).contMDiffWithinAt
  · intro x hx u
    have hxU : (x : Source) ∈ (clockSourceOpen m hm : Set Source) := by
      change ‖x.val.2‖ < clockRadius m hm
      exact hx
    have hinc : ContMDiff sourceModel sourceModel ∞
        (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source)) :=
      contMDiff_subtype_val
    have hp := (primitive_contMDiffAt m hm beta hbeta (x : Source) hxU).mdifferentiableAt (by simp)
    have hchain := mvfderiv_comp_apply x hp (hinc.mdifferentiableAt (by simp)) u
    have hvalue := betaClockPrimitive_mvfderiv m hm beta hbeta (x : Source) hxU
      (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u)
    simpa only [Function.comp_def, nativeTubeSourceDerivativeEquiv_apply] using hchain.trans hvalue


run_cmd do
  IO.FS.writeFile "temp/SourceClockBetaPrimitive.LAST.txt" "F1:04:ALL_NATIVE_TANGENTS"
  Lean.logInfo "SOURCE_CLOCK_BETA_PRIMITIVE:F1:04:ALL_NATIVE_TANGENTS"


theorem reference_actual_primitive_spec :
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
  (∀ s : Circle, (referencePrimitive m hm omega) (s,0) = 0) ∧
  ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (referencePrimitive m hm omega) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen m hm) ∧
  (∀ (x : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m)), ‖x.val.2‖ < KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockRadius m hm →
    ∀ (u : TangentSpace sourceModel x),
    mvfderiv sourceModel (fun y : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m) => (referencePrimitive m hm omega) (y : Source)) x u =
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetReferenceBeta m hm omega) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u)) -
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetReferenceBeta m hm omega) (TwoBoxSourceClock.sourceDiffeomorph m x.val.1) (mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u))) := by
  intro m hm omega
  simpa only [referencePrimitive] using
    betaClockPrimitive_spatial_spec m hm (targetReferenceBeta m hm omega)
      ((targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const))

theorem full_native_actual_primitive_spec :
  ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm),
  (∀ s : Circle, (fullNativePrimitive m hm t) (s,0) = 0) ∧
  ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (fullNativePrimitive m hm t) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen m hm) ∧
  (∀ (x : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m)), ‖x.val.2‖ < KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockRadius m hm →
    ∀ (u : TangentSpace sourceModel x),
    mvfderiv sourceModel (fun y : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m) => (fullNativePrimitive m hm t) (y : Source)) x u =
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm t) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u)) -
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm t) (TwoBoxSourceClock.sourceDiffeomorph m x.val.1) (mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u))) := by
  intro m hm t
  simpa only [fullNativePrimitive] using
    betaClockPrimitive_spatial_spec m hm (targetFullNativeBeta m hm t)
      ((targetFullNativeBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const))

theorem full_residue_actual_primitive_spec :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
  (∀ s : Circle, (fullResiduePrimitive m hm lambda) (s,0) = 0) ∧
  ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (fullResiduePrimitive m hm lambda) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen m hm) ∧
  (∀ (x : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m)), ‖x.val.2‖ < KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockRadius m hm →
    ∀ (u : TangentSpace sourceModel x),
    mvfderiv sourceModel (fun y : nativeTubeSourceOpen (SourceMarkedFamilyAlignment.sourceRepresentative m) => (fullResiduePrimitive m hm lambda) (y : Source)) x u =
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullResidueParameter m hm lambda)) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma m hm) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u)) -
      (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullResidueParameter m hm lambda)) (TwoBoxSourceClock.sourceDiffeomorph m x.val.1) (mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) (x : Source) (nativeTubeSourceDerivativeEquiv (SourceMarkedFamilyAlignment.sourceRepresentative m) x u))) := by
  intro m hm lambda
  simpa only [fullResiduePrimitive] using
    betaClockPrimitive_spatial_spec m hm (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
      (targetFullResidueBeta_contMDiff m hm lambda)

/- Actual Data values are checked independently from Prop contracts. -/

theorem realUnit_readback :
    (realUnit : ∀ (t : ℝ), TangentSpace 𝓘(ℝ, ℝ) t) =
    (fun t => (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 : ∀ (t : ℝ), TangentSpace 𝓘(ℝ, ℝ) t) := rfl

theorem clockHomotopy_readback :
    (clockHomotopy : ∀ (m : ℕ) (hm : 2 ≤ m), Source → ℝ → Circle) =
    (fun m hm p t => TwoBoxSourceClock.sourceDiffeomorph m p.1 * Circle.exp (t * KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockLog m hm p) : ∀ (m : ℕ) (hm : 2 ≤ m), Source → ℝ → Circle) := rfl

theorem clockHomotopyVelocity_readback :
    (clockHomotopyVelocity : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source) (t : ℝ), TangentSpace (𝓡 1) (clockHomotopy m hm p t)) =
    (fun m hm p t => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (clockHomotopy m hm p) t (realUnit t) : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source) (t : ℝ), TangentSpace (𝓡 1) (clockHomotopy m hm p t)) := rfl

theorem betaClockPrimitive_readback :
    (betaClockPrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), Source → ℝ) =
    (fun m hm beta p => ∫ t in (0 : ℝ)..1, beta (clockHomotopy m hm p t) (clockHomotopyVelocity m hm p t) : ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), Source → ℝ) := rfl

theorem betaLiftCoefficient_readback :
    (betaLiftCoefficient : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ) =
    (fun beta u => beta (Circle.exp u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u (realUnit u)) : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ) := rfl

theorem betaLiftPrimitive_readback :
    (betaLiftPrimitive : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ) =
    (fun beta u => ∫ w in (0 : ℝ)..u, betaLiftCoefficient beta w : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ) := rfl

theorem referencePrimitive_readback :
    (referencePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), Source → ℝ) =
    (fun m hm omega => betaClockPrimitive m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetReferenceBeta m hm omega) : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), Source → ℝ) := rfl

theorem fullNativePrimitive_readback :
    (fullNativePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), Source → ℝ) =
    (fun m hm t => betaClockPrimitive m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm t) : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), Source → ℝ) := rfl

theorem fullResiduePrimitive_readback :
    (fullResiduePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), Source → ℝ) =
    (fun m hm lambda => betaClockPrimitive m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullNativeBeta m hm (KnotHolonomy.Handoff20261011.ActualTargetBirthInputs.targetFullResidueParameter m hm lambda)) : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), Source → ℝ) := rfl

end

end KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive

/- Reapply the proved dimension fact for appended whole checks; no new premise. -/
attribute [local instance] KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.sourceCircleDimension

#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.realUnit : ∀ (t : ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.clockHomotopy : ∀ (m : ℕ) (hm : 2 ≤ m), Source → ℝ → Circle)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.clockHomotopyVelocity : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source) (t : ℝ), TangentSpace (𝓡 1) (KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.clockHomotopy m hm p t))
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.betaClockPrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), Source → ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.betaLiftCoefficient : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.betaLiftPrimitive : ∀ (beta : (q : Circle) → TangentSpace (𝓡 1) q →L[ℝ] ℝ), ℝ → ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.referencePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), Source → ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.fullNativePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), Source → ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive.fullResiduePrimitive : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), Source → ℝ)

run_cmd do
  IO.FS.writeFile "temp/SourceClockBetaPrimitive.LAST.txt" "F1:05:SOURCE_EOF"
  Lean.logInfo "SOURCE_CLOCK_BETA_PRIMITIVE:F1:05:SOURCE_EOF_NOT_PASS"
