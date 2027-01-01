import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OriginalDeckChain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CohomologyFunctor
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


local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local notation "VO" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc07FGroup : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance sc07FModule : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module
local instance sc07OGroup : ∀ k, AddCommGroup (VO k) := fun k => (OmegaO x d n hn k).addCommGroup
local instance sc07OModule : ∀ k, Module ℂ (VO k) := fun k => (OmegaO x d n hn k).module
local notation "dF" => dFilled x d n hn
local notation "dO" => dOrdinary x d n hn
local notation "hF" => dFilled_sq x d n hn
local notation "hO" => ordinary_D_squared x d n hn
local notation "A" => restrictionA x d n hn
local notation "HA" => filledInteriorRestriction_chain x d n hn
local notation "uF" => filledDeckPullback x d n hn
local notation "uO" => ordinaryDeckPullback x d n hn
local notation "huF" => filledDeck_chain x d n hn
local notation "huO" => ordinaryDeck_chain x d n hn

def filledDeckH (k : ℕ) : HF x d n hn k →ₗ[ℂ] HF x d n hn k :=
  inducedCohomologyMap (V := VF) (W := VF) dF dF hF hF uF huF k

def ordinaryDeckH (k : ℕ) : HOrd x d n hn k →ₗ[ℂ] HOrd x d n hn k :=
  inducedCohomologyMap (V := VO) (W := VO) dO dO hO hO uO huO k

theorem originalDeck_commutes_filledRestrictionH (k : ℕ) :
    (filledRestrictionH x d n hn k).comp (filledDeckH x d n hn k) =
      (ordinaryDeckH x d n hn k).comp (filledRestrictionH x d n hn k) := by
  apply LinearMap.ext
  intro c
  refine Submodule.Quotient.induction_on (Boundaries (V := VF) dF hF k) c ?_
  intro z
  apply congrArg ((Boundaries (V := VO) dO hO k).mkQ)
  apply Subtype.ext
  exact LinearMap.congr_fun (originalDeck_commutes_restriction x d n hn k) z.val

#print axioms originalDeck_commutes_filledRestrictionH
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
