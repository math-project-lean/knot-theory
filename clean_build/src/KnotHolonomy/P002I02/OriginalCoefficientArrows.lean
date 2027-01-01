import KnotHolonomy.P002I02.OriginalLocalLiftSmooth

/-! Pointwise transformation of the original cover coefficients. The law
is derived by differentiating the actual section readout and then using
proved realization of arbitrary values by original global smooth sections. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalSection_transport (T : ASDAdjoint.Section S.bundle)
    {x y : ASDGeometry.Complement S.completion} (h : x = y) :
    (show ASDAdjoint.Fiber S.bundle y from h ▸ T x) = T y := by
  cases h
  rfl

theorem originalLocalLift_transition
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    F.linear z.val (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val) =
      ASDAdjoint.localLift S.bundle (S.atlas.charts q) T (F.change z.val) := by
  let w := originalTransitionPoint S p q F z hz
  change F.linear z.val (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val) =
    ASDAdjoint.localLift S.bundle (S.atlas.charts q) T w.val
  have h := F.actual_transition z w hz rfl (originalTransitionPoint_base S p q F z hz)
    (T (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z))
  simpa only [ASDAdjoint.localLift, dite_eq_left z.property, dite_eq_left w.property,
    originalSection_transport] using h

/-- The ordinary derivative of the actual smooth lift obeys the product
and chain rule for the original color transition and base change. -/
theorem originalLocalLift_transition_derivative
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    fderiv ℝ (ASDAdjoint.localLift S.bundle (S.atlas.charts q) T) (F.change z.val)
        (fderiv ℝ F.change z.val v) =
      F.linear z.val (fderiv ℝ (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T) z.val v) +
        (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap)
          z.val v) (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val) := by
  have hp := ((originalLocalLift_smooth S p T hT).contDiffAt
    ((S.atlas.charts p).offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  have hw : F.change z.val ∈
      ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts q).chart :=
    (originalTransitionPoint S p q F z hz).property
  have hq := ((originalLocalLift_smooth S q T hT).contDiffAt
    ((S.atlas.charts q).offAxis_open.mem_nhds hw)).differentiableAt (by simp)
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hu := (F.linear_smooth.contDiffAt
    (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have he : (ASDAdjoint.localLift S.bundle (S.atlas.charts q) T ∘ F.change) =ᶠ[𝓝 z.val]
      (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap
        (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T y)) := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property,
      F.change.open_source.mem_nhds hz] with y hy hFy
    exact (originalLocalLift_transition S p q F T ⟨y, hy⟩ hFy).symm
  have hcomp : HasFDerivAt (ASDAdjoint.localLift S.bundle (S.atlas.charts q) T ∘ F.change)
      ((fderiv ℝ (ASDAdjoint.localLift S.bundle (S.atlas.charts q) T) (F.change z.val)).comp
        (fderiv ℝ F.change z.val)) z.val := hq.hasFDerivAt.comp z.val hf.hasFDerivAt
  have hd := hcomp.unique ((hu.hasFDerivAt.clm_apply hp.hasFDerivAt).congr_of_eventuallyEq he)
  exact congrArg (fun L : Model 4 →L[ℝ] ASDAdjoint.AdjointModel => L v) hd

variable (hS : S.GeometryConditions)

/-- The primitive color law on each genuine smooth section value. -/
theorem originalCoverCoefficient_transition_on_section
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) z.val v)
        (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val) +
      originalCoverCoefficient S hS q (F.change z.val) (fderiv ℝ F.change z.val v)
        (F.linear z.val (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val)) =
      F.linear z.val (originalCoverCoefficient S hS p z.val v
        (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val)) := by
  have hn := originalCoverDerivativeReadout_transition S hS p q F T hT z hz v
  have hw : F.change z.val ∈
      ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts q).chart :=
    (originalTransitionPoint S p q F z hz).property
  dsimp only [originalCoverDerivativeReadout] at hn
  rw [fderivWithin_of_isOpen (S.atlas.charts p).offAxis_open z.property,
    fderivWithin_of_isOpen (S.atlas.charts q).offAxis_open hw,
    map_add, originalLocalLift_transition_derivative S p q F T hT z hz v,
    ← originalLocalLift_transition S p q F T z hz, add_assoc] at hn
  exact (add_left_cancel hn).symm

/-- Pointwise coefficient transformation for arbitrary adjoint values.
The value-realizing smooth section is constructed from the original bundle. -/
theorem originalCoverCoefficient_transition_offAxis
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) (a : ASDAdjoint.AdjointModel) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) z.val v) a +
      originalCoverCoefficient S hS q (F.change z.val) (fderiv ℝ F.change z.val v)
        (F.linear z.val a) =
      F.linear z.val (originalCoverCoefficient S hS p z.val v a) := by
  obtain ⟨T, hT, hv⟩ := exists_originalSmoothSection_lift_value S p z a
  simpa only [hv] using
    originalCoverCoefficient_transition_on_section S hS p q F T hT z hz v

#print axioms originalSection_transport
#print axioms originalLocalLift_transition
#print axioms originalLocalLift_transition_derivative
#print axioms originalCoverCoefficient_transition_on_section
#print axioms originalCoverCoefficient_transition_offAxis

end KnotHolonomy.P002I02
