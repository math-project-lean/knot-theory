import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftReconstruction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan

/-- A genuine finite-dimensional left inverse recovers smooth adjoint values
from their original real endomorphisms, without changing the metric. -/
theorem adjoint_smoothAt_of_realEnd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → AdjointModel) (x : P)
    (hf : ContDiffAt ℝ ∞ (fun y => AdjointFiber.realEndInclusion SU2Model (f y)) x) :
    ContDiffAt ℝ ∞ f x := by
  let L := AdjointFiber.realEndInclusion SU2Model
  have hi : Function.Injective L := by
    intro a b h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun A : SU2Model →L[ℝ] SU2Model => A v) h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  have h := g.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have he : (fun y => g.toContinuousLinearMap (L (f y))) = f := by
    funext y
    exact congrArg (fun A : AdjointModel →ₗ[ℝ] AdjointModel => A (f y)) hg
  change ContDiffAt ℝ ∞ (fun y => g.toContinuousLinearMap (L (f y))) x at h
  rw [he] at h
  exact h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Smoothness of the literal original off-axis localLift is constructed from
actual smooth global original sections, their unitary frame evaluations, and
finite-dimensional inversion. No localLift regularity is an input. -/
theorem actual_localLift_smoothAt (p : Completion.Surface d)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    ContDiffAt ℝ ∞ (localLift S.bundle (S.atlas.charts p) T) z.val := by
  obtain ⟨ss,hss,hval⟩ := exists_actualFrameBasisSections S p z
  let c : Model 4 → FrameIndex → SU2Model := fun y i => actualFrameCoefficient S p (ss i) y
  let r : Model 4 → FrameIndex → SU2Model := fun y i => actualFrameCoefficient S p
    (fun q => AdjointFiber.toEnd _ (T q) (ss i q)) y
  let C : Model 4 → SU2Model →L[ℝ] SU2Model := fun y => frameColumns (c y)
  let R : Model 4 → SU2Model →L[ℝ] SU2Model := fun y => frameColumns (r y)
  let A : Model 4 → SU2Model →L[ℝ] SU2Model := fun y =>
    AdjointFiber.realEndInclusion SU2Model (localLift S.bundle (S.atlas.charts p) T y)
  have hc : ContDiffAt ℝ ∞ C z.val := frameColumns_smoothAt c z.val
    (fun i => actualFrameCoefficient_smoothAt S p (ss i) (hss i) z)
  have hr : ContDiffAt ℝ ∞ R z.val := frameColumns_smoothAt r z.val
    (fun i => actualFrameCoefficient_smoothAt S p _
      (actualAdjoint_action_smooth S T hT (ss i) (hss i)) z)
  have hC : C z.val = ContinuousLinearMap.id ℝ SU2Model := by
    change frameColumns (c z.val) = _
    have he : c z.val = fun i => frameBasis i := funext hval
    rw [he,frameColumns_basis]
  have hi : (C z.val).IsInvertible := by
    rw [hC]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.id ℝ SU2Model)
    · rfl
    · rfl
  have hnear : ∀ᶠ y in 𝓝 z.val, (C y).IsInvertible :=
    hc.continuousAt (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hinv : ContDiffAt ℝ ∞ (fun y => (C y).inverse) z.val :=
    hi.contDiffAt_map_inverse.comp z.val hc
  have hprod : ContDiffAt ℝ ∞ (fun y => (R y).comp (C y).inverse) z.val :=
    hr.clm_comp hinv
  have heq : A =ᶠ[𝓝 z.val] fun y => (R y).comp (C y).inverse := by
    filter_upwards [hnear,(S.atlas.charts p).offAxis_open.mem_nhds z.property] with y hy hdom
    have hm : (A y).comp (C y) = R y := by
      change (A y).comp (frameColumns (c y)) = frameColumns (r y)
      rw [frameColumns_map]
      congr 1
      funext i
      exact actualFrameCoefficient_action S p T (ss i) ⟨y,hdom⟩
    apply ContinuousLinearMap.ext
    intro v
    have hh := congrArg (fun L : SU2Model →L[ℝ] SU2Model => L ((C y).inverse v)) hm
    simpa only [ContinuousLinearMap.comp_apply,hy.self_apply_inverse] using hh
  apply adjoint_smoothAt_of_realEnd
  exact hprod.congr_of_eventuallyEq heq

theorem actual_localLift_contDiffOn (p : Completion.Surface d)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (localLift S.bundle (S.atlas.charts p) T)
      (OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) := by
  intro x hx
  exact (actual_localLift_smoothAt S p T hT ⟨x,hx⟩).contDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.adjoint_smoothAt_of_realEnd
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actual_localLift_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actual_localLift_contDiffOn
