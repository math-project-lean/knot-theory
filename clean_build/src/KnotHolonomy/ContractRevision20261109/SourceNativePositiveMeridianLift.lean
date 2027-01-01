import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverDeck

/-!
The literal positive normal meridian has an explicit lift through the
ORIGINAL radius-preserving q_n. Its endpoint is the actual positive deck
rotation exp(2*pi*I/n), with unchanged radius and no axis crossing. This
local monodromy statement does not construct a global cap cover.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverTopology SourceFiniteFourier
open SourceNativeAngleCoverDeck

def nativeAnglePhase (theta : ℝ) : ℂ := Complex.exp ((theta : ℂ)*Complex.I)

theorem nativeAnglePhase_continuous : Continuous nativeAnglePhase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem nativeAnglePhase_norm (theta : ℝ) : ‖nativeAnglePhase theta‖=1 := by
  simp [nativeAnglePhase,Complex.norm_exp]

@[simp] theorem nativeAnglePhase_zero : nativeAnglePhase 0=1 := by simp [nativeAnglePhase]

theorem nativeAnglePhase_two_pi : nativeAnglePhase (2*Real.pi)=1 := by
  simpa only [nativeAnglePhase,Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

theorem nativeAnglePhase_pow (theta : ℝ) (n : ℕ) :
    (nativeAnglePhase theta)^n=nativeAnglePhase ((n : ℝ)*theta) := by
  rw [nativeAnglePhase,←Complex.exp_nat_mul,nativeAnglePhase]
  congr 1
  push_cast
  ring

theorem nativeAnglePhase_root (n : ℕ) : nativeAnglePhase (2*Real.pi/(n : ℝ))=deckRoot n := by
  unfold nativeAnglePhase deckRoot
  congr 1
  push_cast
  ring

def nativePositiveLiftValue (n : ℕ) (v : E2) (t : ℝ) : E2 :=
  nativeNormalRotation (nativeAnglePhase (2*Real.pi*t/(n : ℝ))) v

theorem nativePositiveLiftValue_continuous (n : ℕ) (v : E2) :
    Continuous (nativePositiveLiftValue n v) := by
  have ht : Continuous (fun t : ℝ => nativeAnglePhase (2*Real.pi*t/(n : ℝ))) :=
    nativeAnglePhase_continuous.comp ((continuous_const.mul continuous_id).div_const _)
  exact Complex.orthonormalBasisOneI.repr.continuous.comp
    (ht.mul continuous_const)

theorem nativePositiveLiftValue_norm (n : ℕ) (v : E2) (t : ℝ) :
    ‖nativePositiveLiftValue n v t‖=‖v‖ :=
  nativeNormalRotation_norm _ (nativeAnglePhase_norm _) v

@[simp] theorem nativePositiveLiftValue_zero (n : ℕ) (v : E2) :
    nativePositiveLiftValue n v 0=v := by
  simp only [nativePositiveLiftValue,mul_zero,zero_div,nativeAnglePhase_zero,nativeNormalRotation_one]

theorem nativePositiveLiftValue_one (n : ℕ) (v : E2) :
    nativePositiveLiftValue n v 1=nativeNormalRotation (deckRoot n) v := by
  simp only [nativePositiveLiftValue,mul_one,nativeAnglePhase_root]

def nativePositiveMeridianLift (n : ℕ) (v : E2) : Path v (nativeNormalRotation (deckRoot n) v) where
  toFun t := nativePositiveLiftValue n v t.val
  continuous_toFun := (nativePositiveLiftValue_continuous n v).comp continuous_subtype_val
  source' := nativePositiveLiftValue_zero n v
  target' := nativePositiveLiftValue_one n v

def nativePositiveNormalLoop (v : E2) : Path v v where
  toFun t := nativeNormalRotation (nativeAnglePhase (2*Real.pi*t.val)) v
  continuous_toFun := by
    have ht : Continuous (fun t : unitInterval => nativeAnglePhase (2*Real.pi*t.val)) :=
      nativeAnglePhase_continuous.comp
      (continuous_const.mul (continuous_subtype_val : Continuous (Subtype.val : unitInterval → ℝ)))
    exact Complex.orthonormalBasisOneI.repr.continuous.comp (ht.mul continuous_const)
  source' := by
    change nativeNormalRotation (nativeAnglePhase (2*Real.pi*0)) v=v
    rw [mul_zero,nativeAnglePhase_zero,nativeNormalRotation_one]
  target' := by
    change nativeNormalRotation (nativeAnglePhase (2*Real.pi*1)) v=v
    rw [mul_one,nativeAnglePhase_two_pi,nativeNormalRotation_one]

theorem nativePositiveMeridianLift_projection (n : ℕ) (hn : 0<n) (v : E2) (t : unitInterval) :
    coverMap n (nativePositiveMeridianLift n v t)=nativePositiveNormalLoop (coverMap n v) t := by
  change coverMap n (nativeNormalRotation (nativeAnglePhase (2*Real.pi*t.val/(n : ℝ))) v)=
    nativeNormalRotation (nativeAnglePhase (2*Real.pi*t.val)) (coverMap n v)
  rw [actualAngleCover_native_rotation n _ (nativeAnglePhase_norm _),nativeAnglePhase_pow]
  have hn0 : (n : ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (n : ℝ)*(2*Real.pi*t.val/(n : ℝ))=2*Real.pi*t.val := by
    field_simp
  rw [he]

theorem nativePositiveMeridianLift_nonzero (n : ℕ) (v : E2) (hv : v≠0) (t : unitInterval) :
    nativePositiveMeridianLift n v t≠0 := by
  intro he
  have hn := nativePositiveLiftValue_norm n v t.val
  change ‖nativePositiveMeridianLift n v t‖=‖v‖ at hn
  rw [he,norm_zero] at hn
  exact (norm_ne_zero_iff.mpr hv) hn.symm

theorem nativePositiveNormalLoop_nonzero (v : E2) (hv : v≠0) (t : unitInterval) :
    nativePositiveNormalLoop v t≠0 := by
  intro he
  have hn := nativeNormalRotation_norm _ (nativeAnglePhase_norm (2*Real.pi*t.val)) v
  change ‖nativePositiveNormalLoop v t‖=‖v‖ at hn
  rw [he,norm_zero] at hn
  exact (norm_ne_zero_iff.mpr hv) hn.symm

#print axioms nativePositiveMeridianLift
#print axioms nativePositiveMeridianLift_projection
#print axioms nativePositiveMeridianLift_nonzero
end KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift
