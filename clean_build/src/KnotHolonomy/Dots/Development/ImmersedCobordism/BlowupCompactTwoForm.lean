import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupRadialCutoff
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseAreaForm
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge

/-! # Actual compactly supported two-covectors and exceptional pullback

Smoothness and closedness of this explicitly defined field are separate chart
proofs. This file proves its support and actual exceptional restriction.
-/
noncomputable section
open Set Function Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupCompactTwoForm (b : ℝ) (x : LocalBlowup) :
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (V := TangentSpace 𝓘(ℝ, ℂ × ℂ) x) (localBlowupCutoffDifferential b x) (localBlowupAngularForm x) +
    localBlowupCutoff b x • localBlowupBaseAreaForm x

theorem localBlowupCompactTwoForm_near_exceptional (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x < b / 2) :
    localBlowupCompactTwoForm b x = -localBlowupBaseAreaForm x := by
  rw [localBlowupCompactTwoForm, localBlowupCutoffDifferential_near_zero b hb x hx,
    realCovectorWedge_zero_left, localBlowupCutoff, blowupRadialCutoff_near_zero b _ hb hx.le]
  rw [zero_add]
  apply ContinuousAlternatingMap.ext
  intro v
  change (-1 : ℝ) * localBlowupBaseAreaForm x v = -(localBlowupBaseAreaForm x v)
  ring

theorem localBlowupCompactTwoForm_outside (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : b < blowupPhysicalRadiusSq x) : localBlowupCompactTwoForm b x = 0 := by
  rw [localBlowupCompactTwoForm, localBlowupCutoffDifferential_outside b hb x hx,
    realCovectorWedge_zero_left, localBlowupCutoff, blowupRadialCutoff_outside b _ hb hx.le]
  simp

/-- The closure of the actual nonzero locus is in the compact physical radius cut. -/
theorem localBlowupCompactTwoForm_support_subset (b : ℝ) (hb : 0 < b) :
    closure {x : LocalBlowup | localBlowupCompactTwoForm b x ≠ 0} ⊆ localBlowupClosedBall (Real.sqrt b) := by
  apply closure_minimal
  · intro x hx
    change dist (realBlowdown x) 0 ≤ Real.sqrt b
    rw [dist_zero_right]
    by_contra hn
    have hs := Real.sq_sqrt hb.le
    have hr : b < blowupPhysicalRadiusSq x := by
      rw [blowupPhysicalRadiusSq_eq]
      have hn' := lt_of_not_ge hn
      have hp := Real.sqrt_nonneg b
      nlinarith
    exact hx (localBlowupCompactTwoForm_outside b hb x hr)
  · exact Metric.isClosed_closedBall.preimage realBlowdown_smooth.continuous

theorem localBlowupCompactTwoForm_compact_support (b : ℝ) (hb : 0 < b) :
    IsCompact (closure {x : LocalBlowup | localBlowupCompactTwoForm b x ≠ 0}) :=
  (localBlowupClosedBall_isCompact (Real.sqrt b)).of_isClosed_subset isClosed_closure
    (localBlowupCompactTwoForm_support_subset b hb)

theorem blowupPhysicalRadiusSq_exceptional (s : BlowupSphere) :
    blowupPhysicalRadiusSq (exceptionalPoint s) = 0 := by
  simp [blowupPhysicalRadiusSq]

/-- Literal pullback along the unchanged actual exceptional embedding. -/
theorem localBlowupCompactTwoForm_exceptional_pullback (b : ℝ) (hb : 0 < b) (s : BlowupSphere) :
    localBlowupFormExceptionalPullback (localBlowupCompactTwoForm b) s = -exceptionalSphereAreaForm s := by
  have hx : blowupPhysicalRadiusSq (exceptionalPoint s) < b / 2 := by
    rw [blowupPhysicalRadiusSq_exceptional]
    linarith
  unfold localBlowupFormExceptionalPullback
  rw [localBlowupCompactTwoForm_near_exceptional b hb _ hx]
  have he := localBlowupBaseAreaForm_exceptional s
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun A => A v) he
  change -((localBlowupBaseAreaForm (exceptionalPoint s)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) exceptionalPoint s) v) = -(exceptionalSphereAreaForm s v)
  exact congrArg Neg.neg hv

/-- A genuine intrinsic sphere pullback integral, with no Euler/PD identification. -/
theorem localBlowupCompactTwoForm_exceptional_integral (b : ℝ) (hb : 0 < b) :
    exceptionalSphereIntrinsicIntegral (localBlowupFormExceptionalPullback (localBlowupCompactTwoForm b)) = -1 := by
  have he : localBlowupFormExceptionalPullback (localBlowupCompactTwoForm b) =
      fun s => (-1 : ℝ) • exceptionalSphereAreaForm s := by
    funext s
    rw [localBlowupCompactTwoForm_exceptional_pullback b hb s]
    apply ContinuousAlternatingMap.ext
    intro v
    change -(exceptionalSphereAreaForm s v) = (-1 : ℝ) * exceptionalSphereAreaForm s v
    ring
  rw [he]
  exact exceptionalSphereIntrinsicIntegral_neg_area

end KnotHolonomy.Dots.Development.ImmersedCobordism
