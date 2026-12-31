import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
universe u

/-- A smaller inverse-Gram window retains the identical original atlas
cell, normalization, cutoff lifts and physical support. Only its numerical
bound is passed to the larger admitted threshold. This permits one common
minimum before the actual finite partition is selected. -/
theorem same_retained_axis_cutoff_obeys_every_larger_inverse_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (small large : ℝ)
    (hWindow : small ≤ large) (chi : ASDGeometry.Complement S.completion → ℝ)
    (hAxis : ActualAxisCutoffOnRetainedCell S small chi) :
    ActualAxisCutoffOnRetainedCell S large chi := by
  rcases hAxis with ⟨s,g,L,V,r,R,chi0,eta,ci,h⟩
  rcases h with ⟨hx0,hAxis0,hFx0,hPhysical,hGramSmooth,hGramPos,hUhatOpen,h0Uhat,
    hG0,hGhatSmooth,hGhatPos,hDet,hMap,hVOpen,h0V,hVCompact,hVUbox,hSmall,hr,hrR,
    hQCompact,hQU,hBackQ,hDeckQ,hChiSmooth,hEtaSmooth,h01,hPlateau,hChiEta,hEtaQ,
    hChiQ,hDeckChiEta,hCiSmooth,hDeckCi,hCiPhysical,hCiSupport,hCiCompact,
    hPhysicalSupport,hBackQCompact,hNormalizedSupport⟩
  refine ⟨s,g,L,V,r,R,chi0,eta,ci,hx0,hAxis0,hFx0,hPhysical,hGramSmooth,hGramPos,
    hUhatOpen,h0Uhat,hG0,hGhatSmooth,hGhatPos,hDet,hMap,hVOpen,h0V,hVCompact,
    hVUbox,?_,hr,hrR,hQCompact,hQU,hBackQ,hDeckQ,hChiSmooth,hEtaSmooth,h01,
    hPlateau,hChiEta,hEtaQ,hChiQ,hDeckChiEta,hCiSmooth,hDeckCi,hCiPhysical,hCiSupport,
    hCiCompact,hPhysicalSupport,hBackQCompact,hNormalizedSupport⟩
  intro i j z hz
  exact (hSmall i j z hz).trans hWindow

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
