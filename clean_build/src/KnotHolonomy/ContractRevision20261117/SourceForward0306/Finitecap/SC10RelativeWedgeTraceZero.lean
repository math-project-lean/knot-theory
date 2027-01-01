import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeWedgeNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeWedgeZeros
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC09 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

def firstRelativeProductThree (i : Fin 4) (a : Erel x d n hn i.val)
    (b : OmegaF x d n hn (3-i.val)) : OmegaF x d n hn 3 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact filledWedgeThree IF i (smoothFirstConj IF i.val a.val) b

/-- Tangential restriction of the actual wedge is zero for all four splits
of total degree three. It is the restriction of the relative input, not
its unrestricted full tangent form, that vanishes. -/
theorem firstRelativeProductThree_trace_zero (i : Fin 4)
    (a : Erel x d n hn i.val) (b : OmegaF x d n hn (3-i.val)) :
    tangentialTrace x d n hn 3 (firstRelativeProductThree x d n hn i a b) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let h := actualBoundary_inclusion_smooth x d n hn
  let L := nativeSmoothPullback IF IB h
  have hz : L i.val a.val = 0 := LinearMap.mem_ker.mp a.property
  change L 3 (filledWedgeThree IF i (smoothFirstConj IF i.val a.val) b) = 0
  rw [nativePullback_filledWedgeThree IF IB h i, nativePullback_smoothFirstConj IF IB h i.val a.val, hz]
  apply Subtype.ext
  funext p
  exact filledWedgeThree_zero_left IB i _ _ p
    (smoothFirstConj_zero_at IB i.val (0 : OmegaB x d n hn i.val) p rfl)

theorem firstRelativeProductThree_cancellation (i : Fin 4)
    (a : Erel x d n hn i.val) (b : OmegaF x d n hn (3-i.val)) :
    (actualSC09 x d n hn).TF (dFilled x d n hn 3 (firstRelativeProductThree x d n hn i a b)) = 0 := by
  have h := (actualSC09 x d n hn).stokes (firstRelativeProductThree x d n hn i a b)
  rw [firstRelativeProductThree_trace_zero x d n hn i a b] at h
  exact h.trans (map_zero ((actualSC09 x d n hn).TB))

#print axioms firstRelativeProductThree_trace_zero
#print axioms firstRelativeProductThree_cancellation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
