import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24FrameGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PhaseSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open GG20 GG22 GG21ConjugationFunctor GG21DiagonalAdjoint
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
include hS hPositive anchor D20

theorem actualChosenCoverModelFrame_continuous (A : AdjointModel) :
    Continuous (fun a : ActualBoundaryCover x d n=>actualChosenCoverModelFrame x d S hAb a A) := by
  rw [continuous_iff_continuousAt]
  intro a
  let P := actualSmoothScalarPhaseFamily S hAb true (actualBoundaryCoverProjection x d n a)
  have hp := P.phase_smooth.continuousOn.continuousAt (P.domain_isOpen.mem_nhds P.center_mem)
  have hb := hp.comp (actualBoundaryCoverProjection x d n).continuous.continuousAt
  have hc := (actualCartan_exp_smooth A).continuous.continuousAt.comp hb
  have hr := (actualChosenCoverModelFrame x d S hAb a).continuous.continuousAt.comp hc
  have he := (actualChosenCoverModelFrame_germ x d S hS hAb hPositive anchor D20 a).mono
    (fun b h=>congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel=>E A) h)
  change (fun b=>actualChosenCoverModelFrame x d S hAb b A) =ᶠ[𝓝 a]
    (fun b=>actualChosenCoverModelFrame x d S hAb a
      (cartanAdjoint (Circle.exp (P.phase (actualBoundaryCoverProjection x d n b))) A)) at he
  exact hr.congr_of_eventuallyEq he

/-- Smoothness in any ACTUAL lifted smooth base parametrization. The actual
native chart lift is a separate producer, not silently an extra SOURCE input. -/
theorem actualChosenCoverModelFrame_comp_smoothAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E→ActualBoundaryCover x d n) (z : E) (hL : ContinuousAt L z)
    (hbase : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞
      (fun y=>actualBoundaryCoverProjection x d n (L y)) z) (A : AdjointModel) :
    ContDiffAt ℝ ∞ (fun y=>actualChosenCoverModelFrame x d S hAb (L y) A) z := by
  let a := L z
  let P := actualSmoothScalarPhaseFamily S hAb true (actualBoundaryCoverProjection x d n a)
  have hp := P.phase_smooth.contMDiffAt (P.domain_isOpen.mem_nhds P.center_mem)
  have hb := hp.comp z hbase
  have hc := (actualCartan_exp_smooth A).contDiffAt.contMDiffAt.comp z hb
  have hr := (actualChosenCoverModelFrame x d S hAb a).toContinuousLinearEquiv.contDiff.contDiffAt.contMDiffAt.comp z hc
  have hs := contMDiffAt_iff_contDiffAt.mp hr
  have he := ((actualChosenCoverModelFrame_germ x d S hS hAb hPositive anchor D20 a).comp_tendsto hL).mono
    (fun b h=>congrArg (fun Q : AdjointModel ≃ₗᵢ[ℝ] AdjointModel=>Q A) h)
  change (fun b=>actualChosenCoverModelFrame x d S hAb (L b) A) =ᶠ[𝓝 z]
    (fun b=>actualChosenCoverModelFrame x d S hAb a
      (cartanAdjoint (Circle.exp (P.phase (actualBoundaryCoverProjection x d n (L b)))) A)) at he
  exact hs.congr_of_eventuallyEq he
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame_comp_smoothAt
