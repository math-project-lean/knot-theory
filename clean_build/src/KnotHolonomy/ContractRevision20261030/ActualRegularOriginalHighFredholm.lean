import KnotHolonomy.ContractRevision20261030.ActualReferencePairGenuineHighLift
import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetHighCompletion
import KnotHolonomy.ContractRevision20261030.ActualReferencePairHighIndex
import KnotHolonomy.ContractRevision20261030.ActualReferencePairFredholm
import KnotHolonomy.ContractRevision20261030.ActualReferenceIndexReduction
import KnotHolonomy.ContractRevision20261030.ActualReferencePairOutputWeightTransport

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until exact complete kernel-on validation of this module and
all newly used actual physical-energy suppliers. Prior low Fredholm,
genuine completion, high-index transfer and same-Raw index reduction are
reused with their existing kernel receipts; no unchanged proof is rebuilt.

The first theorem applies actual genuine forcing estimates to the SAME
original high completion, then preserves its exact low-pair index. The
second retains epsilon before delta and EVERY approved positive-axis
Regular profile. Its epsilon is precisely the already supplied low-pair
window; high regularity introduces no new smallness restriction.

The third yields the original completed IndexRelation for every original
Configuration and every physical representative, through the existing
same-Raw compact-perturbation equivalence. It neither assumes a zero ASD
Solution nor assigns an expected integer. The actual numerical relation
of this Fredholm index to the same physical bulk remains a separate OPEN
obligation; these theorems do not assert the full 03.06 conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualReferencePairGenuineHighLift
open ActualGenuineTargetHighCompletion ActualReferencePairHighIndex
open ActualReferencePairFredholm ActualReferenceIndexReduction
open ActualReferencePairOutputWeightTransport
open ActualRegularUniformPhysicalTailEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- Actual physical high regularity supplies the two exact lifts needed
by the already proved index transport. No lift is an input here. -/
theorem actualReference_originalHigh_fredholm_index_eq
    {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta S.weight)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (hpair : (actualReferencePairOutput S D0).IsFredholm) :
    D0.IsFredholm ∧ D0.index = (actualReferencePairOutput S D0).index := by
  obtain ⟨C,hgenuine⟩ := actualReferencePair_genuine_high_lifts S hS hphi D0 hD0
  have hfull := actualGenuineTarget_highCompletion_of_uniform_lifts
    S hS D0 hpair.isClosed_range hpair.finite_coker C hgenuine
  apply actualReference_fredholm_index_eq_of_pair_lifts S hS D0 hpair
  · intro y hy
    obtain ⟨x,hx⟩ := hy
    obtain ⟨v,_hv,hvD⟩ := hfull y x hx
    exact ⟨v,hvD⟩
  · intro x hx
    have hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S 0 := by
      simpa only [map_zero] using hx
    obtain ⟨v,hv,_hvD⟩ := hfull 0 x hout
    exact ⟨v,hv⟩

include hS in
/-- The original high operator is Fredholm for the full approved positive
Regular family, with epsilon chosen before delta, profile, and realization.
The common index is literal; no numerical calibration is assumed. -/
theorem exists_actualRegularUniformOriginalHighFredholm :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
          (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
            S.bundle S.atlas (fun _ => True) delta phi)
          (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
          actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            D0.IsFredholm ∧ D0.index = (actualReferencePairOutput S D0).index := by
  trace "original high uniform proof entered"
  have hlowResult := exists_actualRegularUniformReferencePairFredholm S hS
  trace "original high low Fredholm supplier applied"
  rcases hlowResult with ⟨epsilon,hepsilon,hlow⟩
  trace "original high original epsilon selected"
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta phi hphi D0 hD0
  trace "original high actual weighted data introduced"
  have hSphi := actualGeometryConditions_withWeight S hS delta phi
  have hpair : (actualReferencePairOutput S D0).IsFredholm :=
    hlow delta hdelta phi hphi D0 hD0
  trace "original high actual low pair Fredholm instantiated"
  have hweightedPair :=
    actualReferencePairOutput_withWeight_fredholm_index S delta phi D0 hpair
  trace "original high weighted pair supplied through actual isometries"
  have hhighResult :=
    actualReference_originalHigh_fredholm_index_eq
      (withWeight S delta phi) hSphi hphi D0 hD0 hweightedPair.1
  trace "original high weighted helper inferred with literal weighted pair"
  exact ⟨hhighResult.1,hhighResult.2.trans hweightedPair.2⟩

include hS in
/-- One actual integer is selected before every original Configuration.
The conclusion is the unchanged completed relation, including every
physical representative. No nonlinear zero Solution is constructed. -/
theorem exists_actualRegularUniformCompletedIndexRelation :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
          (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
            S.bundle S.atlas (fun _ => True) delta phi),
          ∃ i : ℤ, ∀ u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration
            (withWeight S delta phi),
            KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation
              (withWeight S delta phi) u i := by
  trace "original completed index proof entered"
  have hhighResult := exists_actualRegularUniformOriginalHighFredholm S hS
  trace "original completed high Fredholm supplier applied"
  rcases hhighResult with ⟨epsilon,hepsilon,hhigh⟩
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta phi hphi
  have hSphi := actualGeometryConditions_withWeight S hS delta phi
  obtain ⟨D0,hD0,hiff⟩ := actualRegular_exists_reference_index_reduction
    (withWeight S delta phi) hSphi hphi
  have hD := hhigh delta hdelta phi hphi D0 hD0
  refine ⟨D0.index,?_⟩
  intro u
  exact (hiff u D0.index).mpr ⟨hD.1,rfl⟩

#print axioms actualReference_originalHigh_fredholm_index_eq
#print axioms exists_actualRegularUniformOriginalHighFredholm
#print axioms exists_actualRegularUniformCompletedIndexRelation
end KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
end
