import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The original chart's inverse frame supplies the original base projection. -/
theorem actual_coverPoint_smooth (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.atlas.charts p
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ (fun z : U => coverPoint nu C.chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalSmoothBundle S.bundle
  let C := S.atlas.charts p
  let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
  have hframe := C.frame_inverse_smooth.comp
    (contMDiff_id.prodMk (contMDiff_const : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model)
      ∞ (fun _ : U => (0 : SU2Model))))
  exact (Bundle.contMDiff_proj S.bundle.Fiber).comp hframe

/-- The actual unitary frame sends T(s) to a smooth rank-two coefficient. -/
theorem actual_cover_action_evaluation_smooth (p : Completion.Surface d)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.atlas.charts p
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart,C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model) ∞
      (fun z : U => C.unitaryFrame z (AdjointFiber.toEnd _
        (T (coverPoint nu C.chart z)) (s (coverPoint nu C.chart z)))) := by
  exact (S.atlas.charts p).frame_evaluation_smooth _ (actualAdjoint_action_smooth S T hT s hs)

/-- Literal evaluation readback, with no replacement of the original frame. -/
theorem actual_cover_action_readback (p : Completion.Surface d) (T : Section S.bundle)
    (s : OriginalSection S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    AdjointFiber.toEnd _ (localLift S.bundle (S.atlas.charts p) T z.val)
      ((S.atlas.charts p).unitaryFrame z (s (coverPoint nu (S.atlas.charts p).chart z))) =
    (S.atlas.charts p).unitaryFrame z (AdjointFiber.toEnd _
      (T (coverPoint nu (S.atlas.charts p).chart z)) (s (coverPoint nu (S.atlas.charts p).chart z))) := by
  rw [localLift, dif_pos z.property, (S.atlas.charts p).frame_conjugation]
  simp [conjugateInFrame]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actual_coverPoint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actual_cover_action_evaluation_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift.actual_cover_action_readback
