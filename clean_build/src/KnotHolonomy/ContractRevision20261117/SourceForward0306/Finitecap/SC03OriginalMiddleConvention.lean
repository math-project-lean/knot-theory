import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualMiddleWedgeTraceHermitian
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

/-- The original FIRST slot is conjugated; no scale or character
has yet been inserted. The second form need not be compact. -/
def actualCompactFirstMiddleWedge (c a : Forms 2)
    (hc : IsCompact (retainedSupport x d n hn 2 c)) : Top := by
  refine ⟨retainedWedge₂₂ x d n hn (retainedConj x d n hn 2 c) a, ?_⟩
  have H := retainedWedge₂₂_support x d n hn (retainedConj x d n hn 2 c) a
  rw [retainedConj_support] at H
  change IsCompact (retainedSupport x d n hn 4 (retainedWedge₂₂ x d n hn (retainedConj x d n hn 2 c) a))
  exact hc.of_isClosed_subset (retainedSupport_isClosed x d n hn 4 _) (H.trans inter_subset_left)

theorem actualCompactFirstMiddleWedge_conjugate (c a : Forms 2)
    (hc : IsCompact (retainedSupport x d n hn 2 c)) :
    actualCompactFirstMiddleWedge x d n hn c a hc =
      retainedCompactConj x d n hn (compactMiddleMixedWedge x d n hn c a hc) := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have h := retainedWedge₂₂_hermitian x d n hn c a
  change complexWedge₂₂ ((retainedConj x d n hn 2 c).val p) (a.val p) =
    (retainedConj x d n hn 4 (retainedWedge₂₂ x d n hn c (retainedConj x d n hn 2 a))).val p
  rw [h]
  exact complexWedge₂₂_comm _ _

theorem actualCompactFirstMiddleTrace_hermitian (a b : Forms 2)
    (ha : IsCompact (retainedSupport x d n hn 2 a))
    (hb : IsCompact (retainedSupport x d n hn 2 b)) :
    (actualSC02 x d n hn).Tplus (actualCompactFirstMiddleWedge x d n hn b a hb) =
      J ((actualSC02 x d n hn).Tplus (actualCompactFirstMiddleWedge x d n hn a b ha)) := by
  rw [actualCompactFirstMiddleWedge_conjugate, actualCompactFirstMiddleWedge_conjugate,
    actualTplus_conj,actualTplus_conj,actualMiddleTrace_hermitian]

#print axioms actualCompactFirstMiddleTrace_hermitian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
