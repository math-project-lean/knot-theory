import KnotHolonomy.P002I02.OriginalUnifiedConnectionCoefficients
import KnotHolonomy.P002I02.OriginalCoefficientArrows

/-! Primitive colour naturality for every actual arrow of the same original
combined atlas, including regular, singular, and mixed chart pairs. The
equation is derived from actual physical readback and tangent naturality,
then extended to the retained axis by the original off-axis density. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalUnifiedReadout_transition (F : OriginalNativeArrow S)
    (T : ASDAdjoint.Section S.bundle) (z : OriginalNativeOffAxis S F.sourceChart)
    (hz : z.val ∈ F.change.source) :
    F.linear z.val (originalUnifiedReadout S F.sourceChart T z.val) =
      originalUnifiedReadout S F.targetChart T (F.change z.val) := by
  let w := originalNativeArrowPoint S F z hz
  change F.linear z.val (originalUnifiedReadout S F.sourceChart T z.val) =
    originalUnifiedReadout S F.targetChart T w.val
  rw [originalUnifiedReadout_eq_frame, originalUnifiedReadout_eq_frame]
  have h := F.actual_transition z w hz rfl (originalNativeArrowPoint_base S F z hz)
    (T (originalNativePoint S F.sourceChart z))
  simpa only [originalSection_transport] using h

theorem originalUnifiedReadout_transition_derivative (F : OriginalNativeArrow S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) (v : Model 4) :
    fderiv ℝ (originalUnifiedReadout S F.targetChart T) (F.change z.val)
        (fderiv ℝ F.change z.val v) =
      F.linear z.val (fderiv ℝ (originalUnifiedReadout S F.sourceChart T) z.val v) +
        (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap)
          z.val v) (originalUnifiedReadout S F.sourceChart T z.val) := by
  have hp := ((originalUnifiedReadout_smooth S F.sourceChart T hT).contDiffAt
    ((originalNativeOffAxisSet_open S F.sourceChart).mem_nhds z.property)).differentiableAt
      (by simp)
  have hw : F.change z.val ∈ originalNativeOffAxisSet S F.targetChart :=
    (originalNativeArrowPoint S F z hz).property
  have hq := ((originalUnifiedReadout_smooth S F.targetChart T hT).contDiffAt
    ((originalNativeOffAxisSet_open S F.targetChart).mem_nhds hw)).differentiableAt (by simp)
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hu := (F.linear_smooth.contDiffAt
    (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have he : (originalUnifiedReadout S F.targetChart T ∘ F.change) =ᶠ[𝓝 z.val]
      (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap
        (originalUnifiedReadout S F.sourceChart T y)) := by
    filter_upwards [(originalNativeOffAxisSet_open S F.sourceChart).mem_nhds z.property,
      F.change.open_source.mem_nhds hz] with y hy hFy
    exact (originalUnifiedReadout_transition S F T ⟨y, hy⟩ hFy).symm
  have hcomp : HasFDerivAt (originalUnifiedReadout S F.targetChart T ∘ F.change)
      ((fderiv ℝ (originalUnifiedReadout S F.targetChart T) (F.change z.val)).comp
        (fderiv ℝ F.change z.val)) z.val := hq.hasFDerivAt.comp z.val hf.hasFDerivAt
  have hd := hcomp.unique ((hu.hasFDerivAt.clm_apply hp.hasFDerivAt).congr_of_eventuallyEq he)
  exact congrArg (fun L : Model 4 →L[ℝ] ASDAdjoint.AdjointModel => L v) hd

variable (hS : S.GeometryConditions)

theorem originalUnifiedDerivative_transition (F : OriginalNativeArrow S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) (v : Model 4) :
    F.linear z.val
      (fderiv ℝ (originalUnifiedReadout S F.sourceChart T) z.val v +
        originalUnifiedCoefficient S hS F.sourceChart z.val v
          (originalUnifiedReadout S F.sourceChart T z.val)) =
      fderiv ℝ (originalUnifiedReadout S F.targetChart T) (F.change z.val)
          (fderiv ℝ F.change z.val v) +
        originalUnifiedCoefficient S hS F.targetChart (F.change z.val)
          (fderiv ℝ F.change z.val v)
          (originalUnifiedReadout S F.targetChart T (F.change z.val)) := by
  let w := originalNativeArrowPoint S F z hz
  have h := F.actual_transition z w hz rfl (originalNativeArrowPoint_base S F z hz)
    (S.nativeAdjoint.val T (originalNativePoint S F.sourceChart z)
      (originalNativeTangent S F.sourceChart z v))
  simp only [originalNativeAdjoint_transport] at h
  have ht := originalNativeTangent_arrow S F z hz v
  dsimp only at ht
  rw [ht] at h
  exact (congrArg (F.linear z.val)
    (originalUnifiedCoefficient_readback S hS F.sourceChart T hT z v)).trans
      (h.trans (originalUnifiedCoefficient_readback S hS F.targetChart T hT w
        (fderiv ℝ F.change z.val v)).symm)

theorem originalUnifiedCoefficient_transition_on_section (F : OriginalNativeArrow S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source) (v : Model 4) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) z.val v)
        (originalUnifiedReadout S F.sourceChart T z.val) +
      originalUnifiedCoefficient S hS F.targetChart (F.change z.val) (fderiv ℝ F.change z.val v)
        (F.linear z.val (originalUnifiedReadout S F.sourceChart T z.val)) =
      F.linear z.val (originalUnifiedCoefficient S hS F.sourceChart z.val v
        (originalUnifiedReadout S F.sourceChart T z.val)) := by
  have hn := originalUnifiedDerivative_transition S hS F T hT z hz v
  rw [map_add, originalUnifiedReadout_transition_derivative S F T hT z hz v,
    ← originalUnifiedReadout_transition S F T z hz, add_assoc] at hn
  exact (add_left_cancel hn).symm

theorem originalUnifiedCoefficient_transition_offAxis (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source)
    (v : Model 4) (a : ASDAdjoint.AdjointModel) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) z.val v) a +
      originalUnifiedCoefficient S hS F.targetChart (F.change z.val) (fderiv ℝ F.change z.val v)
        (F.linear z.val a) =
      F.linear z.val (originalUnifiedCoefficient S hS F.sourceChart z.val v a) := by
  obtain ⟨T, hT, hv⟩ := exists_originalUnifiedReadout_value S F.sourceChart z a
  simpa only [hv] using originalUnifiedCoefficient_transition_on_section S hS F T hT z hz v

theorem originalUnifiedCoefficient_transition (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) (v : Model 4) (a : ASDAdjoint.AdjointModel) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) x v) a +
      originalUnifiedCoefficient S hS F.targetChart (F.change x) (fderiv ℝ F.change x v)
        (F.linear x a) =
      F.linear x (originalUnifiedCoefficient S hS F.sourceChart x v a) := by
  have hU := F.linear_smooth.continuousOn
  have hdU := F.linear_smooth.continuousOn_fderiv_of_isOpen F.change.open_source (by simp)
  have hF := F.smooth.continuousOn
  have hdF := F.smooth.continuousOn_fderiv_of_isOpen F.change.open_source (by simp)
  have hCp : ContinuousOn (originalUnifiedCoefficient S hS F.sourceChart) F.change.source :=
    (originalUnifiedCoefficient_smooth S hS F.sourceChart).continuousOn.mono F.source_subset
  have hCq : ContinuousOn (fun y => originalUnifiedCoefficient S hS F.targetChart (F.change y))
      F.change.source :=
    (originalUnifiedCoefficient_smooth S hS F.targetChart).continuousOn.comp hF
      (fun y hy => F.target_subset (F.change.map_source hy))
  have hl : ContinuousOn (fun y =>
      (fderiv ℝ (fun z => (F.linear z).toContinuousLinearEquiv.toContinuousLinearMap) y v) a +
        originalUnifiedCoefficient S hS F.targetChart (F.change y) (fderiv ℝ F.change y v)
          (F.linear y a)) F.change.source :=
    ((hdU.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hCq.clm_apply (hdF.clm_apply continuousOn_const)).clm_apply
        (hU.clm_apply continuousOn_const))
  have hr : ContinuousOn (fun y =>
      F.linear y (originalUnifiedCoefficient S hS F.sourceChart y v a)) F.change.source :=
    hU.clm_apply ((hCp.clm_apply continuousOn_const).clm_apply continuousOn_const)
  exact originalNativeOpenSource_eqOn_of_offAxis S F.sourceChart F.change.open_source
    F.source_subset hl hr (fun y hy => originalUnifiedCoefficient_transition_offAxis S hS F
      ⟨y, hy.2⟩ hy.1 v a) hx

theorem originalUnifiedCoefficient_transition_within (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) (v : Model 4) (a : ASDAdjoint.AdjointModel) :
    (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) x v) a +
      originalUnifiedCoefficient S hS F.targetChart (F.change x)
        (fderivWithin ℝ F.change F.change.source x v) (F.linear x a) =
      F.linear x (originalUnifiedCoefficient S hS F.sourceChart x v a) := by
  rw [fderivWithin_of_isOpen F.change.open_source hx]
  exact originalUnifiedCoefficient_transition S hS F x hx v a

#print axioms originalUnifiedReadout_transition
#print axioms originalUnifiedReadout_transition_derivative
#print axioms originalUnifiedDerivative_transition
#print axioms originalUnifiedCoefficient_transition_on_section
#print axioms originalUnifiedCoefficient_transition_offAxis
#print axioms originalUnifiedCoefficient_transition
#print axioms originalUnifiedCoefficient_transition_within

end KnotHolonomy.P002I02
