import P026TrivialityPunctureFill
import P026TrivialityCompactTransport
import Mathlib.Analysis.Convex.Basic

/-! Nonzero projection sections on the actual full closed Euclidean ball,
constructed by the explicit straight-line homotopy and finite transport. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.Dots.SharedGeometry

def fullBallSegment (base : OriginalFullBall) (t : I) (q : OriginalFullBall) :
    OriginalFullBall :=
  ⟨(1 - (t : ℝ)) • base.val + (t : ℝ) • q.val,
    (convex_closedBall (0 : E4) 1) base.property q.property
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

theorem fullBallSegment_continuous (base : OriginalFullBall) :
    Continuous (fun p : I × OriginalFullBall => fullBallSegment base p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))

@[simp] theorem fullBallSegment_zero (base q : OriginalFullBall) :
    fullBallSegment base 0 q = base := by
  apply Subtype.ext
  simp [fullBallSegment]

@[simp] theorem fullBallSegment_one (base q : OriginalFullBall) :
    fullBallSegment base 1 q = q := by
  apply Subtype.ext
  simp [fullBallSegment]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A continuous idempotent family over the full closed ball admits a
continuous nonzero section from any actual nonzero vector in one fiber. -/
theorem fullBallProjection_nonzero (P : C(OriginalFullBall,W →L[𝕜] W))
    (hP : ∀ q w, P q (P q w) = P q w)
    (base : OriginalFullBall) (v : W) (hfixed : P base v = v) (hv : v ≠ 0) :
    ∃ w : C(OriginalFullBall,W), ∀ q, P q (w q) = w q ∧ w q ≠ 0 := by
  let H : C(I × OriginalFullBall,W →L[𝕜] W) :=
    ⟨fun p => P (fullBallSegment base p.1 p.2),
      P.continuous.comp (fullBallSegment_continuous base)⟩
  have hi : ∀ t q w, H (t,q) (H (t,q) w) = H (t,q) w :=
    fun t q w => hP (fullBallSegment base t q) w
  have hs : ∀ q, H (0,q) v = v ∧ v ≠ 0 := by
    intro q
    change P (fullBallSegment base 0 q) v = v ∧ v ≠ 0
    simpa only [fullBallSegment_zero] using And.intro hfixed hv
  obtain ⟨w,hw⟩ := compactProjectionTransport H hi (ContinuousMap.const _ v) hs
  refine ⟨w,fun q => ?_⟩
  have h := hw q
  change P (fullBallSegment base 1 q) (w q) = w q ∧ w q ≠ 0 at h
  simpa only [fullBallSegment_one] using h

#print axioms fullBallProjection_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
