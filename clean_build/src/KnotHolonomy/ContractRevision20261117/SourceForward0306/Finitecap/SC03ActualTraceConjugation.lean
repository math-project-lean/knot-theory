import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ConjugationExactDCommutes

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "Ksupport" => actualTopFormSupport x d n hn
local notation "C" => sc02Chart x d n hn
local notation "J" => Complex.conjCLE.toContinuousLinearMap

def retainedCompactConj (a : Top) : Top := by
  refine ⟨retainedConj x d n hn 4 a.val, ?_⟩
  change IsCompact (retainedSupport x d n hn 4 (retainedConj x d n hn 4 a.val))
  rw [retainedConj_support]
  exact a.property

theorem retainedCompactConj_support (a : Top) :
    Ksupport (retainedCompactConj x d n hn a).val = Ksupport a.val :=
  retainedConj_support x d n hn 4 a.val

theorem actualTplus_conj (a : Top) :
    (actualSC02 x d n hn).Tplus (retainedCompactConj x d n hn a) =
      J ((actualSC02 x d n hn).Tplus a) := by
  let P := (selectNativeTracePartition x d n hn (Ksupport a.val) a.property isClosed_closure).2
  change actualTrace x d n hn (retainedCompactConj x d n hn a) = J (actualTrace x d n hn a)
  rw [actualTrace_eval x d n hn P _ ((retainedCompactConj_support x d n hn a).subset),
    actualTrace_eval x d n hn P a Subset.rfl]
  unfold actualPartitionTrace
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let p := P.center i
  let w := P.weights i
  have hw := P.continuous i
  have hs := P.subordinate i
  have hInt := weightedSignedTop_integrable x d n hn a p w hw hs
  unfold chartTrace
  rw [← ContinuousLinearMap.integral_comp_comm J hInt]
  apply congrArg (fun f : E4 → ℂ => ∫ z, f z ∂volume)
  funext z
  unfold chartSupportedCoefficient
  change ((C p).target.indicator _) z = J (((C p).target.indicator _) z)
  by_cases hz : z ∈ (C p).target
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    unfold signedTopCoefficient
    rw [map_smul, map_smul]
    rfl
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, map_zero]

#print axioms retainedCompactConj_support
#print axioms actualTplus_conj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
