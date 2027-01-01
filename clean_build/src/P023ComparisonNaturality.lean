import P023LocalComparison
import P023SelectedPairTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
open SC20Actual SC22 P023LocalCochains P023OriginalLocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (U V : TopologicalSpace.Opens (SC01.Filled x d n)) (h : V ≤ U)

/-- The ordinary generator is carried to the same underlying point, with
the original rational coefficient exactly one. -/
theorem ordinary_restriction_unit0 (p : V) :
    ((SSet.chainComplexMap (ordinaryRestrictionPair x d n hn U V h).right rationalCoeff).f 0).hom
      (ordinaryUnit0 p) = ordinaryUnit0 (P023Forms.inclusion x d n U V h p) := by
  unfold ordinaryUnit0
  erw [DR03.unit0_push]
  congr 1

variable (bU : U) (bV : V) (E : Set U)
  (H : (ContinuousMap.id U).Homotopy (ContinuousMap.const U bU))
  (hE : ∀ (t : unitInterval) (y : U), y ∈ E → H (t,y) ∈ E)

include E H hE in
/-- Restriction preserves the H⁰ coefficient even when its two contraction
points differ. Closedness, rather than an equality of chosen points, is used. -/
theorem ordinary_coefficient_restriction (a : Cochain (ordinarySimplicial U) 0)
    (ha : cochainD (ordinarySimplicial U) 0 a = 0) :
    (cochainPullback (ordinaryRestrictionPair x d n hn U V h).right 0 a).hom
      (ordinaryUnit0 bV) = a.hom (ordinaryUnit0 bU) := by
  have he := ordinary_closed_zero_constant E bU H hE a ha
  calc
    _ = (cochainPullback (ordinaryRestrictionPair x d n hn U V h).right 0
        (P023Cochain.constantCochain (ordinarySimplicial U) 0
          (a.hom (ordinaryUnit0 bU)))).hom (ordinaryUnit0 bV) :=
      congrArg (fun t => (cochainPullback
        (ordinaryRestrictionPair x d n hn U V h).right 0 t).hom (ordinaryUnit0 bV)) he
    _ = _ := by
      erw [constant_pullback]
      exact ordinary_constant_unit0 bV _

variable (cert : P013Local.Certificate x d n hn E (inclusion x d n U) bU H hE)

include cert in
theorem admissible_coefficient_restriction (a : Cochain (species x d n hn U) 0)
    (ha : cochainD (species x d n hn U) 0 a = 0) :
    (cochainPullback (restrictionPair x d n hn U V h).right 0 a).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) bV) =
      a.hom (admissibleUnit0 x d n hn (inclusion x d n U) bU) := by
  have he := admissible_closed_zero_constant x d n hn (inclusion x d n U) E bU H hE cert a ha
  calc
    _ = (cochainPullback (restrictionPair x d n hn U V h).right 0
        (P023Cochain.constantCochain (species x d n hn U) 0
          (a.hom (admissibleUnit0 x d n hn (inclusion x d n U) bU)))).hom
            (admissibleUnit0 x d n hn (inclusion x d n V) bV) :=
      congrArg (fun t => (cochainPullback (restrictionPair x d n hn U V h).right 0 t).hom
        (admissibleUnit0 x d n hn (inclusion x d n V) bV)) he
    _ = _ := by
      erw [constant_pullback]
      exact admissible_constant_unit0 x d n hn (inclusion x d n V) bV _

/-- The form coefficient, the integrated admissible coefficient, and the
larger-intersection coefficient agree under the actual inclusion. -/
theorem integration_coefficient_restriction (P : ℝ × U → U)
    (A : P023Forms.AbsoluteData x d n hn U bU P)
    (f : DR01.localForms x d n hn U 0) (hf : DR01.localD x d n hn U 0 f = 0) :
    (absolute x d n hn V 0 (P023Forms.restriction x d n hn U V h 0 f)).hom
      (admissibleUnit0 x d n hn (inclusion x d n V) bV) =
      (absolute x d n hn U 0 f).hom (admissibleUnit0 x d n hn (inclusion x d n U) bU) := by
  rw [absolute_zero_value, absolute_zero_value]
  exact P023Forms.closed_coefficient_restriction x d n hn U V h bU P A bV f hf

#print axioms ordinary_restriction_unit0
#print axioms ordinary_coefficient_restriction
#print axioms admissible_coefficient_restriction
#print axioms integration_coefficient_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Comparison
