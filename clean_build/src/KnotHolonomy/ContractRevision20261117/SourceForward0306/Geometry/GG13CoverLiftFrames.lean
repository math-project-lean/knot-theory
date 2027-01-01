import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualFrameCoefficient (p : Completion.Surface d) (s : OriginalSection S.bundle)
    (x : Model 4) : SU2Model := by
  classical
  exact if hx : x ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart then
    (S.atlas.charts p).unitaryFrame ⟨x,hx⟩ (s (coverPoint nu (S.atlas.charts p).chart ⟨x,hx⟩)) else 0

theorem actualFrameCoefficient_readback (p : Completion.Surface d) (s : OriginalSection S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    actualFrameCoefficient S p s z.val =
      (S.atlas.charts p).unitaryFrame z (s (coverPoint nu (S.atlas.charts p).chart z)) := by
  simp only [actualFrameCoefficient,dif_pos z.property]

theorem actualFrameCoefficient_smoothAt (p : Completion.Surface d) (s : OriginalSection S.bundle)
    (hs : SmoothOriginalSection S.bundle s)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    ContDiffAt ℝ ∞ (actualFrameCoefficient S p s) z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.atlas.charts p
  let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  have hsub : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model) ∞
      (fun w : U => actualFrameCoefficient S p s w.val) (z : U) := by
    apply (C.frame_evaluation_smooth s hs (z : U)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (actualFrameCoefficient_readback S p s)
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hsub)

/-- Actual globally smooth original sections with a complete real basis of
unitary-frame values at the chosen point. No local smooth frame is supplied. -/
theorem exists_actualFrameBasisSections (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    ∃ ss : Fin (Module.finrank ℝ SU2Model) → OriginalSection S.bundle,
      (∀ i, SmoothOriginalSection S.bundle (ss i)) ∧
      ∀ i, actualFrameCoefficient S p (ss i) z.val = (stdOrthonormalBasis ℝ SU2Model) i := by
  have h (i : Fin (Module.finrank ℝ SU2Model)) := smoothOriginalSection_value_exists S.bundle
    (coverPoint nu (S.atlas.charts p).chart z)
    (((S.atlas.charts p).unitaryFrame z).symm ((stdOrthonormalBasis ℝ SU2Model) i))
  choose ss hs hv using h
  refine ⟨ss,hs,?_⟩
  intro i
  rw [actualFrameCoefficient_readback, hv i]
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem actualFrameCoefficient_action (p : Completion.Surface d) (T : Section S.bundle)
    (s : OriginalSection S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    AdjointFiber.toEnd _ (localLift S.bundle (S.atlas.charts p) T z.val)
      (actualFrameCoefficient S p s z.val) =
    actualFrameCoefficient S p (fun q => AdjointFiber.toEnd _ (T q) (s q)) z.val := by
  rw [actualFrameCoefficient_readback,actualFrameCoefficient_readback]
  exact actual_cover_action_readback S p T s z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actualFrameCoefficient_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.exists_actualFrameBasisSections
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actualFrameCoefficient_action
