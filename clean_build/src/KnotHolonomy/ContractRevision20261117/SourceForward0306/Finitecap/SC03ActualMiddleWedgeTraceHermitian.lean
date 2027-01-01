import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualSmoothMiddleWedge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualTraceConjugation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "J" => Complex.conjCLE.toContinuousLinearMap

def compactMiddleMixedWedge (a b : Forms 2)
    (ha : IsCompact (retainedSupport x d n hn 2 a)) : Top := by
  refine ⟨retainedWedge₂₂ x d n hn a (retainedConj x d n hn 2 b), ?_⟩
  change IsCompact (retainedSupport x d n hn 4 (retainedWedge₂₂ x d n hn a (retainedConj x d n hn 2 b)))
  apply ha.of_isClosed_subset (retainedSupport_isClosed x d n hn 4 _)
  exact (retainedWedge₂₂_support x d n hn a _).trans inter_subset_left

theorem actualMiddleTrace_hermitian (a b : Forms 2)
    (ha : IsCompact (retainedSupport x d n hn 2 a)) (hb : IsCompact (retainedSupport x d n hn 2 b)) :
    (actualSC02 x d n hn).Tplus (compactMiddleMixedWedge x d n hn b a hb) =
      J ((actualSC02 x d n hn).Tplus (compactMiddleMixedWedge x d n hn a b ha)) := by
  rw [←actualTplus_conj x d n hn]
  congr 1
  apply Subtype.ext
  exact (retainedWedge₂₂_hermitian x d n hn a b).symm

#print axioms compactMiddleMixedWedge
#print axioms actualMiddleTrace_hermitian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
