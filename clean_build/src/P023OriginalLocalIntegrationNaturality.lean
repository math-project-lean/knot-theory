import P023OriginalLocalIntegration
import P023LocalIntegrationOriginalMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
open SC20Actual SC22 P023LocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U)

abbrev restrictionPair := originalRestriction x d n hn U V h
abbrev ordinaryRestrictionPair := originalRestrictionOrdinary x d n hn U V h
abbrev admissibleInclusion := originalAdmissibleInclusion x d n hn U
abbrev intoCapPair := originalIntoCap x d n hn U
abbrev intoCapOrdinaryPair := originalIntoCapOrdinary x d n hn U

/-- Pullback of the actual local SC22 cochain equals integration of restriction
on every rational smooth-singular chain, with the original face signs. -/
theorem absolute_natural (k : ℕ) (a : DR01.localForms x d n hn U k) :
    cochainPullback (restrictionPair x d n hn U V h).right k (absolute x d n hn U k a) =
      absolute x d n hn V k (P023Forms.restriction x d n hn U V h k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  unfold absolute originalAbsolute
  erw [cochainOfValues_natural]
  apply cochainOfValues_congr
  intro s
  exact (simplexIntegral_natural_of_pointwise V U
    (P023Forms.inclusion x d n U V h) (P023Forms.inclusion_smooth x d n hn U V h)
    k s.val ((restrictionPair x d n hn U V h).right.app _ s).val
    (originalSmoothWitness x d n hn V k s)
    (originalSmoothWitness x d n hn U k ((restrictionPair x d n hn U V h).right.app _ s))
    (fun _ _ => rfl) a).symm

/-- The relative naturality square descends through precisely the original
P013/SC20 quotient π. -/
theorem relative_natural (k : ℕ) (a : DR01.localRelative x d n hn U k) :
    (SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff).f k ≫
      relative x d n hn U k a =
      relative x d n hn V k (P023Forms.relativeRestriction x d n hn U V h k a) := by
  exact (relativeDesc_natural (restrictionPair x d n hn U V h) k
    (absolute x d n hn V k (P023Forms.restriction x d n hn U V h k a.val))
    (absolute x d n hn U k a.val)
    (originalAbsolute_boundary_zero x d n hn V k
      (P023Forms.relativeRestriction x d n hn U V h k a))
    (originalAbsolute_boundary_zero x d n hn U k a)
    (absolute_natural x d n hn U V h k a.val).symm).symm

abbrev restriction_quotient := originalRestriction_quotient x d n hn U V h
abbrev restriction_comparison := originalRestriction_comparison x d n hn U V h
abbrev intoCap_quotient := originalIntoCap_quotient x d n hn U
abbrev intoCap_comparison := originalIntoCap_comparison x d n hn U
abbrev comparison_quotient := originalComparison_quotient x d n hn U

#print axioms absolute_natural
#print axioms relative_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
