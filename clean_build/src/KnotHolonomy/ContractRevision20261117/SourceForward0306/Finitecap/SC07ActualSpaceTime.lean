import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07InteriorFactorizationV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option quotPrecheck false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)


local notation "IT" => 𝓘(ℝ,ℝ)
variable (G : ActualPushGeometryV2 x d n hn)

def filledSpaceTime (p : Fc × ℝ) : Fc := G.push (p.2,p.1)
def interiorSpaceTime (p : Mc × ℝ) : Mc := interiorPush x d n hn G (p.2,p.1)

theorem filledSpaceTime_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff ((IF).prod IT) IF ∞ (filledSpaceTime x d n hn G) := by
  letI := capFilledChartedSpace x d n hn
  exact G.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)

theorem interiorSpaceTime_smooth :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff ((IM).prod IT) IM ∞ (interiorSpaceTime x d n hn G) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (interiorPush_smooth x d n hn G).comp (contMDiff_snd.prodMk contMDiff_fst)

theorem filledSpaceTime_start (p : Fc) : filledSpaceTime x d n hn G (p,0) = p := G.start p 0 le_rfl
theorem filledSpaceTime_end (p : Fc) :
    filledSpaceTime x d n hn G (p,1) = (endpointR x d n hn G p).val := rfl
theorem interiorSpaceTime_start (p : Mc) : interiorSpaceTime x d n hn G (p,0) = p :=
  interiorPush_start x d n hn G p
theorem interiorSpaceTime_end (p : Mc) :
    interiorSpaceTime x d n hn G (p,1) = endpointR x d n hn G p.val := rfl

#print axioms filledSpaceTime_smooth
#print axioms interiorSpaceTime_smooth
#print axioms filledSpaceTime_end
#print axioms interiorSpaceTime_end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
