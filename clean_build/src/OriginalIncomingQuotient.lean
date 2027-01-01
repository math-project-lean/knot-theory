import OriginalIncomingFiniteFibres
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingBallCover001
theorem actualIncomingBall_isProper (n:ℕ) : IsProperMap (incomingNativeBallMap n) :=
  isProperMap_iff_isCompact_preimage.mpr ⟨(incomingNativeBallMap n).continuous,fun K h=>incomingNativeBallMap_preimage_isCompact n K h⟩
theorem actualIncomingBall_quotient (n:ℕ) (hn:0<n) : Topology.IsQuotientMap (incomingNativeBallMap n) :=
  (actualIncomingBall_isProper n).isClosedMap.isQuotientMap (incomingNativeBallMap n).continuous (incomingNativeBallMap_surjective n hn)
#print axioms actualIncomingBall_quotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
