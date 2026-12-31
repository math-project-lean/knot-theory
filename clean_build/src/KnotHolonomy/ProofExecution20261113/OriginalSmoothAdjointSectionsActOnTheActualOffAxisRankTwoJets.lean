import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
open Set Filter Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets

universe u

open private cover_local_lift_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
open private smoothOriginalSection_surjective_at adjoint_apply_smoothAt from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

/-- Evaluate a rank-two section in the unitary frame of the given chart.
Only the restriction to the open off-axis source will be differentiated. -/
def rankTwoLift (s : OriginalSection E) (x : Model 4) : SU2Model := by
  classical
  exact if hx : x ∈ OffAxisSource (G := G) ν C.chart then
    C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩)) else 0

private theorem rankTwoLift_value (s : OriginalSection E)
    (z : OffAxisSource (G := G) ν C.chart) :
    rankTwoLift E C s z.val =
      C.unitaryFrame z (s (coverPoint ν C.chart z)) := by
  unfold rankTwoLift
  exact dite_eq_left z.property

private theorem rankTwoLift_smooth (s : OriginalSection E)
    (hs : SmoothOriginalSection E s) :
    ContDiffOn ℝ ∞ (rankTwoLift E C s) (OffAxisSource (G := G) ν C.chart) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  have h : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model) ∞
      (fun z : U => rankTwoLift E C s z.val) := by
    have hf : (fun z : U => rankTwoLift E C s z.val) =
        (fun z : U => C.unitaryFrame z (s (coverPoint ν C.chart z))) := by
      funext z
      exact rankTwoLift_value E C s z
    rw [hf]
    exact C.frame_evaluation_smooth s hs
  intro x hx
  let z : U := ⟨x,hx⟩
  exact (contMDiffAt_subtype_iff.mp (h z)).contDiffAt.contDiffWithinAt

/-- Prescribe the coordinate value at a single point.  No constant section
in the moving frame is required on any neighbourhood of that point. -/
private theorem rankTwoLift_surjective
    (z : OffAxisSource (G := G) ν C.chart) (w : SU2Model) :
    ∃ s : OriginalSection E, SmoothOriginalSection E s ∧
      rankTwoLift E C s z.val = w := by
  let q := coverPoint ν C.chart z
  obtain ⟨s,hs,hq⟩ :=
    smoothOriginalSection_surjective_at E q ((C.unitaryFrame z).symm w)
  refine ⟨s,hs,?_⟩
  rw [rankTwoLift_value]
  change C.unitaryFrame z (s q) = w
  rw [hq]
  exact (C.unitaryFrame z).apply_symm_apply w

private theorem smooth_applied_section (J : Geometry E)
    (T : Section E) (hT : SmoothSection E J T)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s) :
    SmoothOriginalSection E (fun q => AdjointFiber.toEnd _ (T q) (s q)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro q
  exact adjoint_apply_smoothAt E J q T s ∞ le_rfl (hT q) (hs q)

/-- The input to the frame and its adjoint output are evaluated over
the same physical point, even when the input is a derivative value. -/
private theorem conjugated_action
    (z : OffAxisSource (G := G) ν C.chart)
    (t : Fiber E (coverPoint ν C.chart z))
    (w : E.Fiber (coverPoint ν C.chart z)) :
    AdjointFiber.toEnd SU2Model (C.fiberIsometry z t) (C.unitaryFrame z w) =
      C.unitaryFrame z (AdjointFiber.toEnd _ t w) := by
  rw [C.frame_conjugation]
  change C.unitaryFrame z (AdjointFiber.toEnd _ t
    ((C.unitaryFrame z).symm (C.unitaryFrame z w))) = _
  rw [(C.unitaryFrame z).symm_apply_apply]

private theorem localLift_action (T : Section E)
    (z : OffAxisSource (G := G) ν C.chart)
    (w : E.Fiber (coverPoint ν C.chart z)) :
    AdjointFiber.toEnd SU2Model (localLift E C T z.val) (C.unitaryFrame z w) =
      C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z)) w) := by
  have h : localLift E C T z.val =
      C.fiberIsometry z (T (coverPoint ν C.chart z)) := by
    unfold localLift
    exact dite_eq_left z.property
  rw [h]
  exact conjugated_action E C z _ w

private theorem applied_lift_germ (T : Section E) (s : OriginalSection E)
    (z : OffAxisSource (G := G) ν C.chart) :
    rankTwoLift E C (fun q => AdjointFiber.toEnd _ (T q) (s q)) =ᶠ[𝓝 z.val]
      (fun x => AdjointFiber.toEnd SU2Model (localLift E C T x)
        (rankTwoLift E C s x)) := by
  filter_upwards [C.offAxis_open.mem_nhds z.property] with x hx
  let y : OffAxisSource (G := G) ν C.chart := ⟨x,hx⟩
  change rankTwoLift E C (fun q => AdjointFiber.toEnd _ (T q) (s q)) y.val =
    AdjointFiber.toEnd SU2Model (localLift E C T y.val) (rankTwoLift E C s y.val)
  rw [rankTwoLift_value E C (fun q => AdjointFiber.toEnd _ (T q) (s q)) y,
    rankTwoLift_value E C s y]
  exact (localLift_action E C T y (s (coverPoint ν C.chart y))).symm

/-- Differentiate the operator in the trace norm before evaluating its
real restriction.  The continuous inclusion accounts for the two norms. -/
private theorem model_action_derivative
    (t : Model 4 → AdjointModel) (s : Model 4 → SU2Model)
    (x v : Model 4) (ht : DifferentiableAt ℝ t x) (hs : DifferentiableAt ℝ s x) :
    fderiv ℝ (fun y => AdjointFiber.toEnd SU2Model (t y) (s y)) x v =
      AdjointFiber.toEnd SU2Model (fderiv ℝ t x v) (s x) +
      AdjointFiber.toEnd SU2Model (t x) (fderiv ℝ s x v) := by
  let R : AdjointModel →L[ℝ] (SU2Model →L[ℝ] SU2Model) :=
    AdjointFiber.realEndInclusion SU2Model
  have hR : HasFDerivAt (fun y => R (t y)) (R.comp (fderiv ℝ t x)) x :=
    R.hasFDerivAt.comp x ht.hasFDerivAt
  have hp := (hR.clm_apply hs.hasFDerivAt).fderiv
  have hv := congrArg (fun L : Model 4 →L[ℝ] SU2Model => L v) hp
  change fderiv ℝ (fun y => R (t y) (s y)) x v =
    R (fderiv ℝ t x v) (s x) + R (t x) (fderiv ℝ s x v)
  calc
    _ = R (t x) (fderiv ℝ s x v) + R (fderiv ℝ t x v) (s x) := hv
    _ = _ := add_comm _ _

private theorem applied_lift_derivative
    (T : Section E) (s : OriginalSection E)
    (ht : ContDiffOn ℝ ∞ (localLift E C T) (OffAxisSource (G := G) ν C.chart))
    (hs : ContDiffOn ℝ ∞ (rankTwoLift E C s) (OffAxisSource (G := G) ν C.chart))
    (z : OffAxisSource (G := G) ν C.chart) (v : Model 4) :
    fderiv ℝ (rankTwoLift E C (fun q => AdjointFiber.toEnd _ (T q) (s q))) z.val v =
      AdjointFiber.toEnd SU2Model
        (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
        (rankTwoLift E C s z.val) +
      AdjointFiber.toEnd SU2Model (localLift E C T z.val)
        (fderiv ℝ (rankTwoLift E C s) z.val v) := by
  have hU := C.offAxis_open.mem_nhds z.property
  have dt : DifferentiableAt ℝ (localLift E C T) z.val :=
    ((ht z.val z.property).contDiffAt hU).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ (rankTwoLift E C s) z.val :=
    ((hs z.val z.property).contDiffAt hU).differentiableAt (by simp)
  rw [(applied_lift_germ E C T s z).fderiv_eq,
    fderivWithin_of_isOpen C.offAxis_open z.property]
  exact model_action_derivative _ _ z.val v dt ds

/-- When differentiating a phase correction one obtains a local formula
for the lifted section, generally with a different extension away from
the chart.  An equality on the intersection with any neighbourhood of
the point fixes both its value and its ordinary derivative there. -/
private theorem smooth_test_representative
    (s : OriginalSection E) (hs : SmoothOriginalSection E s)
    (z : OffAxisSource (G := G) ν C.chart)
    (σ : Model 4 → SU2Model)
    (hσ : ∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
      σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) :
    ContDiffAt ℝ ∞ σ z.val ∧
    σ z.val = rankTwoLift E C s z.val ∧
    fderiv ℝ σ z.val = fderiv ℝ (rankTwoLift E C s) z.val := by
  have hU := C.offAxis_open.mem_nhds z.property
  have he : σ =ᶠ[𝓝 z.val] rankTwoLift E C s := by
    filter_upwards [hσ,hU] with x hx hxU
    exact (hx hxU).trans (rankTwoLift_value E C s ⟨x,hxU⟩).symm
  have hsmooth : ContDiffAt ℝ ∞ (rankTwoLift E C s) z.val :=
    (rankTwoLift_smooth E C s hs).contDiffAt hU
  have hd : fderiv ℝ σ z.val = fderiv ℝ (rankTwoLift E C s) z.val :=
    he.fderiv_eq
  exact ⟨hsmooth.congr_of_eventuallyEq he,he.self_of_nhds,hd⟩

/-- The adjoint action can be differentiated directly in such a local
formula. This version also covers nonzero extensions of both sections
on the branch locus, without differentiating there. -/
private theorem first_jet_in_representatives
    (T : Section E) (s : OriginalSection E)
    (ht : ContDiffOn ℝ ∞ (localLift E C T) (OffAxisSource (G := G) ν C.chart))
    (hs : SmoothOriginalSection E s)
    (hτ : SmoothOriginalSection E (fun q => AdjointFiber.toEnd _ (T q) (s q)))
    (z : OffAxisSource (G := G) ν C.chart)
    (σ τ : Model 4 → SU2Model)
    (hσ : ∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
      σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩)))
    (hρ : ∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
      τ x = C.unitaryFrame ⟨x,hx⟩
        (AdjointFiber.toEnd _ (T (coverPoint ν C.chart ⟨x,hx⟩))
          (s (coverPoint ν C.chart ⟨x,hx⟩)))) :
    ContDiffAt ℝ ∞ σ z.val ∧ ContDiffAt ℝ ∞ τ z.val ∧
    σ z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)) ∧
    τ z.val = AdjointFiber.toEnd SU2Model (localLift E C T z.val) (σ z.val) ∧
    ∀ v : Model 4,
      fderiv ℝ τ z.val v =
        AdjointFiber.toEnd SU2Model
          (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
          (σ z.val) +
        AdjointFiber.toEnd SU2Model (localLift E C T z.val) (fderiv ℝ σ z.val v) := by
  obtain ⟨hσs,hσv,hσd⟩ := smooth_test_representative E C s hs z σ hσ
  obtain ⟨hτs,hτv,hτd⟩ := smooth_test_representative E C _ hτ z τ hρ
  refine ⟨hσs,hτs,hσv.trans (rankTwoLift_value E C s z),?_,?_⟩
  · rw [hτv,hσv]
    exact (applied_lift_germ E C T s z).self_of_nhds
  · intro v
    rw [hτd,hσv,hσd]
    exact applied_lift_derivative E C T s ht (rankTwoLift_smooth E C s hs) z v

/-- Equality on lifted smooth tests determines the actual adjoint value. -/
private theorem determined_by_smooth_tests
    (z : OffAxisSource (G := G) ν C.chart)
    (a b : AdjointModel)
    (h : ∀ s : OriginalSection E, SmoothOriginalSection E s →
      AdjointFiber.toEnd SU2Model a (rankTwoLift E C s z.val) =
      AdjointFiber.toEnd SU2Model b (rankTwoLift E C s z.val)) :
    a = b := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model a = AdjointFiber.toEnd SU2Model b
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hw⟩ := rankTwoLift_surjective E C z w
  rw [← hw]
  exact h s hs

/-- Smooth native adjoint sections act on the true first jets of the
rank-two tests. Both factors vary in the frame. -/
theorem smooth_adjoint_sections_act_on_the_actual_off_axis_rank_two_jets :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (T : Section E), SmoothSection E J T →
    let liftTest := fun (s : OriginalSection E) (x : Model 4) =>
      letI : Decidable (x ∈ OffAxisSource (G := G) ν C.chart) := Classical.propDecidable _
      if hx : x ∈ OffAxisSource (G := G) ν C.chart then
        C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩)) else 0
    ContDiffOn ℝ ∞ (localLift E C T) (OffAxisSource (G := G) ν C.chart) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      SmoothOriginalSection E (fun q => AdjointFiber.toEnd _ (T q) (s q)) ∧
      ContDiffOn ℝ ∞ (liftTest s) (OffAxisSource (G := G) ν C.chart) ∧
      ∀ z : OffAxisSource (G := G) ν C.chart,
        ∀ σ τ : Model 4 → SU2Model,
        (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
          σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) →
        (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
          τ x = C.unitaryFrame ⟨x,hx⟩
            (AdjointFiber.toEnd _ (T (coverPoint ν C.chart ⟨x,hx⟩))
              (s (coverPoint ν C.chart ⟨x,hx⟩)))) →
        ContDiffAt ℝ ∞ σ z.val ∧ ContDiffAt ℝ ∞ τ z.val ∧
        σ z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)) ∧
        τ z.val = AdjointFiber.toEnd SU2Model (localLift E C T z.val) (σ z.val) ∧
        ∀ v : Model 4,
          fderiv ℝ τ z.val v =
            AdjointFiber.toEnd SU2Model
              (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
              (σ z.val) +
            AdjointFiber.toEnd SU2Model (localLift E C T z.val) (fderiv ℝ σ z.val v)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        liftTest s z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)) ∧
        liftTest (fun q => AdjointFiber.toEnd _ (T q) (s q)) z.val =
          AdjointFiber.toEnd SU2Model (localLift E C T z.val) (liftTest s z.val) ∧
        ∀ v : Model 4,
          fderiv ℝ (liftTest (fun q => AdjointFiber.toEnd _ (T q) (s q))) z.val v =
            AdjointFiber.toEnd SU2Model
              (fderivWithin ℝ (localLift E C T)
                (OffAxisSource (G := G) ν C.chart) z.val v)
              (liftTest s z.val) +
            AdjointFiber.toEnd SU2Model (localLift E C T z.val)
              (fderiv ℝ (liftTest s) z.val v)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : E.Fiber (coverPoint ν C.chart z)),
      AdjointFiber.toEnd SU2Model (localLift E C T z.val) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z)) w)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (t : Fiber E (coverPoint ν C.chart z))
        (w : E.Fiber (coverPoint ν C.chart z)),
      AdjointFiber.toEnd SU2Model (C.fiberIsometry z t) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ t w)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart) (a b : AdjointModel),
      (∀ s : OriginalSection E, SmoothOriginalSection E s →
        AdjointFiber.toEnd SU2Model a (liftTest s z.val) =
        AdjointFiber.toEnd SU2Model b (liftTest s z.val)) → a = b) := by
  intro K d G E J ν omega C T hT
  have ht : ContDiffOn ℝ ∞ (localLift E C T)
      (OffAxisSource (G := G) ν C.chart) :=
    cover_local_lift_smooth E J C T hT
  refine ⟨ht, ?_, ?_, localLift_action E C T, conjugated_action E C,
    determined_by_smooth_tests E C⟩
  · intro s hs
    have hτ := smooth_applied_section E J T hT s hs
    exact ⟨hτ,rankTwoLift_smooth E C s hs,
      first_jet_in_representatives E C T s ht hs hτ⟩
  · intro s hs z
    have hσ := rankTwoLift_smooth E C s hs
    exact ⟨rankTwoLift_value E C s z,
      (applied_lift_germ E C T s z).self_of_nhds,
      applied_lift_derivative E C T s ht hσ z⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (T : Section E), SmoothSection E J T →
    let liftTest := fun (s : OriginalSection E) (x : Model 4) =>
      letI : Decidable (x ∈ OffAxisSource (G := G) ν C.chart) := Classical.propDecidable _
      if hx : x ∈ OffAxisSource (G := G) ν C.chart then
        C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩)) else 0
    ContDiffOn ℝ ∞ (localLift E C T) (OffAxisSource (G := G) ν C.chart) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      SmoothOriginalSection E (fun q => AdjointFiber.toEnd _ (T q) (s q)) ∧
      ContDiffOn ℝ ∞ (liftTest s) (OffAxisSource (G := G) ν C.chart) ∧
      ∀ z : OffAxisSource (G := G) ν C.chart,
        ∀ σ τ : Model 4 → SU2Model,
        (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
          σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) →
        (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
          τ x = C.unitaryFrame ⟨x,hx⟩
            (AdjointFiber.toEnd _ (T (coverPoint ν C.chart ⟨x,hx⟩))
              (s (coverPoint ν C.chart ⟨x,hx⟩)))) →
        ContDiffAt ℝ ∞ σ z.val ∧ ContDiffAt ℝ ∞ τ z.val ∧
        σ z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)) ∧
        τ z.val = AdjointFiber.toEnd SU2Model (localLift E C T z.val) (σ z.val) ∧
        ∀ v : Model 4,
          fderiv ℝ τ z.val v =
            AdjointFiber.toEnd SU2Model
              (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
              (σ z.val) +
            AdjointFiber.toEnd SU2Model (localLift E C T z.val) (fderiv ℝ σ z.val v)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        liftTest s z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)) ∧
        liftTest (fun q => AdjointFiber.toEnd _ (T q) (s q)) z.val =
          AdjointFiber.toEnd SU2Model (localLift E C T z.val) (liftTest s z.val) ∧
        ∀ v : Model 4,
          fderiv ℝ (liftTest (fun q => AdjointFiber.toEnd _ (T q) (s q))) z.val v =
            AdjointFiber.toEnd SU2Model
              (fderivWithin ℝ (localLift E C T)
                (OffAxisSource (G := G) ν C.chart) z.val v)
              (liftTest s z.val) +
            AdjointFiber.toEnd SU2Model (localLift E C T z.val)
              (fderiv ℝ (liftTest s) z.val v)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : E.Fiber (coverPoint ν C.chart z)),
      AdjointFiber.toEnd SU2Model (localLift E C T z.val) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z)) w)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (t : Fiber E (coverPoint ν C.chart z))
        (w : E.Fiber (coverPoint ν C.chart z)),
      AdjointFiber.toEnd SU2Model (C.fiberIsometry z t) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ t w)) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart) (a b : AdjointModel),
      (∀ s : OriginalSection E, SmoothOriginalSection E s →
        AdjointFiber.toEnd SU2Model a (liftTest s z.val) =
        AdjointFiber.toEnd SU2Model b (liftTest s z.val)) → a = b) := smooth_adjoint_sections_act_on_the_actual_off_axis_rank_two_jets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets
