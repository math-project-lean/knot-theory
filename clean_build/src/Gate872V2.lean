import Source867FiniteCostSet
import Incoming863SmoothReadback
noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC03 GC06 Geometry.GG02
#check source867_all_unit_competitors
#check incoming863_inverse_chart_smooth
#check ambientSpeed
#check ambientPathLength
#check mfderiv_comp
#check mfderiv_eq_fderiv
#check ContMDiffAt.comp
#check OpenPartialHomeomorph.eventually_right_inverse
#check OpenPartialHomeomorph.eventually_left_inverse
#check ContMDiffOn.contMDiffAt
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry
theorem gate872_original_incoming_smooth (center : incomingCapBall) :
    let j := incoming863InverseChart center
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ j j.source ∧
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ j.symm j.target :=
  incoming863_inverse_chart_smooth center
#print axioms gate872_original_incoming_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306
