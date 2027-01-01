import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
import Mathlib.Analysis.Normed.Operator.Extend

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Auxiliary lower-order carriers for the SAME original Raw and order-m
graph. The source is the H1 closure of that original m-core. The target
is the L2 closure of the SAME genuine scalar/self-dual target core.
These are auxiliary closures, not replacements of the final contract's
source, target, metric, weight, or axis extension conditions.

In particular no density of unrestricted smooth H1 sections, no maximal
weak-domain identification, and no closedness of the high-target image
in L2 is assumed. The literal zero-jet map is faithful, but is not called
an isometry for the high norm.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

private theorem denseRange_into_range_closure {A B : Type*}
    [TopologicalSpace B] (f : A → B) :
    DenseRange (fun a : A =>
      (⟨f a, subset_closure (mem_range_self a)⟩ : closure (range f))) := by
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange
    (continuous_inclusion subset_closure)

private theorem closure_range_comp_of_dense {A B C : Type*}
    [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B) (hf : DenseRange f) (g : B → C) (hg : Continuous g) :
    closure (range g) = closure (range (fun a => g (f a))) := by
  apply subset_antisymm
  · apply closure_minimal
    · have hr : g '' range f = range (fun a => g (f a)) := by
        ext c
        constructor
        · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, rfl⟩
        · rintro ⟨a, rfl⟩
          exact ⟨f a, ⟨a, rfl⟩, rfl⟩
      simpa only [hr] using hg.range_subset_closure_image_dense hf
    · exact isClosed_closure
  · apply closure_mono
    rintro _ ⟨a, rfl⟩
    exact mem_range_self (f a)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

local instance (p k : ℕ) : NormedAddCommGroup (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : NormedSpace ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance

/-- Restrict the original order-m source, without altering the Raw order. -/
def actualSourceH1Readout :
    actualGraphSource S →L[ℝ] OriginalTensorSobolevModule S 1 1 :=
  sobolevOrderRestrictionLinearMap S 1 1 S.order
    (by have hm := hS.order_admissible; omega)

theorem actualSourceH1Readout_injective :
    Function.Injective (actualSourceH1Readout S hS) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro x y hxy
  apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 S.order
  exact congrArg (fun z : OriginalTensorSobolevModule S 1 1 => z.val 0) hxy

abbrev actualTargetZeroJetAmbient := WithLp 2
  (Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
      (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      0 0) 2 S.measure ×
   Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
      (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      2 0) 2 S.measure)

private theorem pair_norm_le_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖ + ‖b‖ := by
  have h : WithLp.toLp 2 (a,b) =
      WithLp.toLp 2 (a,(0 : B)) + WithLp.toLp 2 ((0 : A),b) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h]
  exact (norm_add_le _ _).trans_eq
    (by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd])

/-- These are the literal two zero Lp classes of the genuine target. -/
def actualTargetZeroJetReadout :
    actualGraphTarget S →L[ℝ] actualTargetZeroJetAmbient S :=
  LinearMap.mkContinuous
    { toFun := fun y => WithLp.toLp 2 (y.val.ofLp.1 0, y.val.ofLp.2 0)
      map_add' := by
        intro y z
        apply WithLp.ofLp_injective 2
        rfl
      map_smul' := by
        intro c y
        apply WithLp.ofLp_injective 2
        rfl }
    2 (fun y => by
      calc
        _ ≤ ‖y.val.ofLp.1 0‖ + ‖y.val.ofLp.2 0‖ := pair_norm_le_sum _ _
        _ ≤ ‖y.val.ofLp.1‖ + ‖y.val.ofLp.2‖ :=
          add_le_add (PiLp.norm_apply_le _ 0) (PiLp.norm_apply_le _ 0)
        _ ≤ ‖y.val‖ + ‖y.val‖ :=
          add_le_add (WithLp.norm_fst_le _ y.val) (WithLp.norm_snd_le _ y.val)
        _ = 2 * ‖y‖ := by change _ = 2 * ‖y.val‖; ring)

/-- The scalar component belongs to its original Sobolev closure. -/
def actualTargetScalarPart (y : actualGraphTarget S) :
    OriginalTensorSobolevModule S 0 (S.order-1) := by
  refine ⟨y.val.ofLp.1, ?_⟩
  have hc : IsClosed {z : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace
      S.measure S.order | z.ofLp.1 ∈
        revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 (S.order-1)} :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 (S.order-1)).preimage (by fun_prop)
  apply closure_minimal ?_ hc y.property
  rintro z ⟨b0,b2,F,rfl,hF⟩
  exact (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
    0 (S.order-1) b0).property

/-- The full rank-two component also stays in its original closure;
the separate genuine target already retains its self-duality. -/
def actualTargetTwoPart (y : actualGraphTarget S) :
    OriginalTensorSobolevModule S 2 (S.order-1) := by
  refine ⟨y.val.ofLp.2, ?_⟩
  have hc : IsClosed {z : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace
      S.measure S.order | z.ofLp.2 ∈
        revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1)} :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-1)).preimage (by fun_prop)
  apply closure_minimal ?_ hc y.property
  rintro z ⟨b0,b2,F,rfl,hF⟩
  exact (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
    2 (S.order-1) b2).property

include hS in
theorem actualTargetZeroJetReadout_injective :
    Function.Injective (actualTargetZeroJetReadout S) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro y z hyz
  have h0 : actualTargetScalarPart S y = actualTargetScalarPart S z := by
    apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 0 (S.order-1)
    exact congrArg (fun w : actualTargetZeroJetAmbient S => w.ofLp.1) hyz
  have h2 : actualTargetTwoPart S y = actualTargetTwoPart S z := by
    apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 2 (S.order-1)
    exact congrArg (fun w : actualTargetZeroJetAmbient S => w.ofLp.2) hyz
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (congrArg Subtype.val h0) (congrArg Subtype.val h2)

/-- Same original order-m core, seen inside the lower H1 completion. -/
abbrev actualAuxiliarySource :=
  (actualSourceH1Readout S hS).range.topologicalClosure

/-- The genuine high target's zero jets are completed only in L2. -/
abbrev actualAuxiliaryTarget :=
  (actualTargetZeroJetReadout S).range.topologicalClosure

def actualHighToBaseSource : actualGraphSource S →L[ℝ] actualAuxiliarySource S hS :=
  (actualSourceH1Readout S hS).codRestrict _
    (fun x => subset_closure (LinearMap.mem_range_self _ x))

def actualHighToBaseTarget : actualGraphTarget S →L[ℝ] actualAuxiliaryTarget S :=
  (actualTargetZeroJetReadout S).codRestrict _
    (fun y => subset_closure (LinearMap.mem_range_self _ y))

theorem actualHighToBaseSource_dense : DenseRange (actualHighToBaseSource S hS) :=
  denseRange_into_range_closure (actualSourceH1Readout S hS)

theorem actualHighToBaseTarget_dense : DenseRange (actualHighToBaseTarget S) :=
  denseRange_into_range_closure (actualTargetZeroJetReadout S)

theorem actualHighToBaseSource_injective : Function.Injective (actualHighToBaseSource S hS) := by
  intro x y h
  exact actualSourceH1Readout_injective S hS (congrArg Subtype.val h)

include hS in
theorem actualHighToBaseTarget_injective : Function.Injective (actualHighToBaseTarget S) := by
  intro y z h
  exact actualTargetZeroJetReadout_injective S hS (congrArg Subtype.val h)

theorem actualOriginalCore_dense : DenseRange
    (fun b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order =>
      (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order b : actualGraphSource S)) :=
  denseRange_into_range_closure
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order)

/-- This proves the precise core-closure description instead of assuming
that every H1 section can be approximated by the high-order core. -/
theorem actualAuxiliarySource_eq_originalCore_closure :
    (actualAuxiliarySource S hS : Set (OriginalTensorSobolevModule S 1 1)) =
      closure (range (fun b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order =>
          actualSourceH1Readout S hS
            (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
              S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 S.order b))) :=
  closure_range_comp_of_dense _ (actualOriginalCore_dense S)
    (actualSourceH1Readout S hS) (actualSourceH1Readout S hS).continuous

theorem actualGenuineTargetCore_dense : DenseRange
    (fun y : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order =>
        (⟨y.val, subset_closure y.property⟩ : actualGraphTarget S)) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

theorem actualAuxiliaryTarget_eq_genuineCore_closure :
    (actualAuxiliaryTarget S : Set (actualTargetZeroJetAmbient S)) =
      closure (range (fun y : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order =>
          actualTargetZeroJetReadout S (⟨y.val, subset_closure y.property⟩ : actualGraphTarget S))) :=
  closure_range_comp_of_dense _ (actualGenuineTargetCore_dense S)
    (actualTargetZeroJetReadout S) (actualTargetZeroJetReadout S).continuous

#print axioms actualTargetZeroJetReadout_injective
#print axioms actualSourceH1Readout_injective
#print axioms actualHighToBaseSource_dense
#print axioms actualHighToBaseTarget_dense
#print axioms actualHighToBaseSource_injective
#print axioms actualHighToBaseTarget_injective
#print axioms actualAuxiliarySource_eq_originalCore_closure
#print axioms actualAuxiliaryTarget_eq_genuineCore_closure
end KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
end
