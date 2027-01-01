import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
import KnotHolonomy.ContractRevision20261030.ActualOriginalTargetTimeL2Bound

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Every actual high target readout has exactly the SAME scalar and
self-dual physical tensors after the original zero-jet normalization.
This supplies the smooth-core values of the bounded lower-target local
readouts used in the pair-limit weak equation. No arbitrary pair limit
is assumed to have a first derivative before that equation is proved.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTargetLowerH0PhysicalReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualAuxiliaryTargetH0Linear ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualTargetReadout_lowerH0_physical
    (y : actualGraphTarget S) (T : CovariantTensor S.bundle 2)
    (hy : actualTargetReadout S y T) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))
      (nativeTensorTraceLast S.metricData.metric T) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) := by
  obtain ⟨u0,u2,hdec,hu0,hu2⟩ := hy
  have h0 : (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)).val 0 = u0.val 0 := by
    rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).1]
    change y.val.ofLp.1 0 = u0.val 0
    rw [hdec]
  have h2 : (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)).val 0 = u2.val 0 := by
    rw [(actualLowerTargetH0Map_zeroJets S (actualHighToBaseTarget S y)).2]
    change y.val.ofLp.2 0 = u2.val 0
    rw [hdec]
  exact ⟨actualPhysicalH0_of_zeroJet_eq S 0 (S.order-1) _ u0 _ h0 hu0,
    actualPhysicalH0_of_zeroJet_eq S 2 (S.order-1) _ u2 _ h2 hu2⟩

theorem actualTargetReadout_lowerH0_canonical_ae (hS : S.GeometryConditions)
    (y : actualGraphTarget S) (T : CovariantTensor S.bundle 2)
    (hy : actualTargetReadout S y T) :
    (∀ᵐ q ∂S.measure,
      actualCanonicalTensor S hS 0 0 0
        (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)) q =
          nativeTensorTraceLast S.metricData.metric T q) ∧
    (∀ᵐ q ∂S.measure,
      actualCanonicalTensor S hS 2 0 0
        (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)) q =
          nativeTensorSelfDualOutput S.bundle S.metricData.metric T q) := by
  have h := actualTargetReadout_lowerH0_physical S y T hy
  exact ⟨actualCanonicalH0_eq_physical_ae S hS 0 _ _ h.1,
    actualCanonicalH0_eq_physical_ae S hS 2 _ _ h.2⟩

#print axioms actualTargetReadout_lowerH0_physical
#print axioms actualTargetReadout_lowerH0_canonical_ae
end KnotHolonomy.ContractRevision20261030.ActualTargetLowerH0PhysicalReadout
end
