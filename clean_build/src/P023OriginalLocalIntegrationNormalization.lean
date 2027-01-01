import P023OriginalLocalIntegrationGlobal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
open SC20Actual SC22 P023LocalIntegration P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U)

/-- Inclusion carries the unchanged rational unit at p to the unchanged unit
at the same actual cap point in the larger intersection. -/
theorem restriction_unit0 (p : V) :
    ((SSet.chainComplexMap (restrictionPair x d n hn U V h).right rationalCoeff).f 0).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) p) =
      admissibleUnit0 x d n hn (inclusion x d n U) (P023Forms.inclusion x d n U V h p) := by
  unfold admissibleUnit0
  erw [DR03.unit0_push]
  congr 1

/-- The evaluation square keeps the point, the rational unit, and the complex
coefficient unchanged under the actual intersection inclusion. -/
theorem restriction_zero_value (f : DR01.localForms x d n hn U 0) (p : V) :
    (absolute x d n hn V 0 (P023Forms.restriction x d n hn U V h 0 f)).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) p) =
      f.val (P023Forms.inclusion x d n U V h p) (fun i => Fin.elim0 i) := by
  rw [absolute_zero_value]
  exact P023Forms.restriction_zero_value x d n hn U V h f p

/-- The relative projection and the restriction chain map preserve this same
original degree-zero representative. -/
theorem restriction_relative_unit0 (p : V) :
    ((SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff).f 0).hom
      (((pair x d n hn V).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n V) p)) =
      (((pair x d n hn U).chainComplexπ rationalCoeff).f 0 |>.hom
        (admissibleUnit0 x d n hn (inclusion x d n U) (P023Forms.inclusion x d n U V h p))) := by
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 0) (restriction_quotient x d n hn U V h))
    (admissibleUnit0 x d n hn (inclusion x d n V) p)
  have he' :
      ((SSetPair.chainComplexMap (restrictionPair x d n hn U V h) rationalCoeff).f 0).hom
        (((pair x d n hn V).chainComplexπ rationalCoeff).f 0 |>.hom
          (admissibleUnit0 x d n hn (inclusion x d n V) p)) =
      (((pair x d n hn U).chainComplexπ rationalCoeff).f 0 |>.hom
        (((SSet.chainComplexMap (restrictionPair x d n hn U V h).right rationalCoeff).f 0).hom
          (admissibleUnit0 x d n hn (inclusion x d n V) p))) := he.symm
  exact he'.trans (congrArg (((pair x d n hn U).chainComplexπ rationalCoeff).f 0).hom
    (restriction_unit0 x d n hn U V h p))

/-- A local form primitive becomes a primitive for the original cochain
complex without changing the simplex species or representative. -/
theorem absolute_primitive (k : ℕ) (a : DR01.localForms x d n hn U (k+1))
    (eta : DR01.localForms x d n hn U k) (he : DR01.localD x d n hn U k eta = a) :
    cochainD (species x d n hn U) k (absolute x d n hn U k eta) =
      absolute x d n hn U (k+1) a := by
  rw [absolute_stokes,he]

theorem relative_primitive (k : ℕ) (a : DR01.localRelative x d n hn U (k+1))
    (eta : DR01.localRelative x d n hn U k) (he : DR01.localRelativeD x d n hn U k eta = a) :
    relativeCochainD (pair x d n hn U) k (relative x d n hn U k eta) =
      relative x d n hn U (k+1) a := by
  rw [relative_stokes,he]

#print axioms restriction_unit0
#print axioms restriction_zero_value
#print axioms restriction_relative_unit0
#print axioms absolute_primitive
#print axioms relative_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
