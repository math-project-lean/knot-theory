import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalEndTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ClosedCurveCalibration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG21PhysicalCoefficient GG21GlobalEndTransport GG21OriginalParallel GG21EndBoundaryCurve
open GG21DiagonalAdjoint GG21AdjointForward GG21ActualBoundaryForward
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem originalAdjointEndFrame_cast (side : Bool) {q r : ASDGeometry.Complement S.completion}
    (h : q=r) (hq : q.val ∈ actualEndOpen S.completion side)
    (hr : r.val ∈ actualEndOpen S.completion side) (A : Fiber S.bundle q) :
    originalAdjointEndFrame S.bundle side r hr (h ▸ A) =
      originalAdjointEndFrame S.bundle side q hq A := by
  cases h
  rfl

def closedOriginalPhysicalReturn (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (length : ℝ) (hclose : gamma length=gamma 0) (A : Fiber S.bundle (gamma 0)) :
    Fiber S.bundle (gamma 0) :=
  hclose ▸ originalPhysicalTransport S side anchor gamma hdom 0 A length

theorem originalEndLoopTransport_actual_return (hAb : AbelianBoundary S)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hdom : ∀t,(gamma t).val ∈ actualEndOpen S.completion side)
    (length : ℝ) (hlength : 0<length) (hclose : gamma length=gamma 0)
    (p : Path (endBoundary S.completion side anchor (gamma 0))
      (endBoundary S.completion side anchor (gamma 0)))
    (hread : ∀t : unitInterval,p t=originalBoundaryCurve S side anchor gamma (length*(t:ℝ)))
    (A : Fiber S.bundle (gamma 0)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma →
    originalEndLoopTransportHom S hAb side anchor (gamma 0) (hdom 0)
      (FundamentalGroup.fromPath ⟦p⟧) A =
      closedOriginalPhysicalReturn S side anchor gamma hdom length hclose A := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hg
  have hb := originalBoundaryCurve_smooth S side anchor gamma hdom hg
  have hp := originalFundamentalCircleCharacter_curve S hAb side _ p
    (originalBoundaryCurve S side anchor gamma) hb length hlength hread
  apply (originalAdjointEndFrame S.bundle side (gamma 0) (hdom 0)).injective
  have hc := originalAdjointEndFrame_cast S side hclose (hdom length) (hdom 0)
    (originalPhysicalTransport S side anchor gamma hdom 0 A length)
  change _ = originalAdjointEndFrame S.bundle side (gamma 0) (hdom 0)
    (hclose ▸ originalPhysicalTransport S side anchor gamma hdom 0 A length)
  rw [hc,originalPhysicalTransport_coefficient]
  simp only [originalEndLoopTransportHom,MonoidHom.comp_apply,originalEndCircleAction,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [hp]
  let F := originalAdjointEndFrame S.bundle side (gamma 0) (hdom 0)
  let c := givenPhase
    (KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit.actualBoundaryCurveScalarIntegrand
      S side (originalBoundaryCurve S side anchor gamma)) 0 length
  change F (F.symm (cartanAdjoint c (F A))) = cartanAdjoint c (F A)
  exact F.apply_symm_apply _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ClosedCurveCalibration
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ClosedCurveCalibration.originalEndLoopTransport_actual_return
