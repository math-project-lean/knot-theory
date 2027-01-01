import KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketSmallRemainder
import KnotHolonomy.ContractRevision20261030.CompactFromSmallRemainders

set_option maxHeartbeats 8000000

/-!
SOURCE ONLY, not kernel checked in this session.

Only the actual original lower-order background bracket is addressed.
The original fixed-core estimate, the existing compact lower-jet
restriction, and operator-norm continuity in the unweighted background
give the proposed compactness proof on the SAME original completions.
No compact support for the original core is asserted.

The exact full graph difference D_u-D_0 still requires its trace,
exterior and self-dual output identification. First reference Fredholm,
finite actual cokernel, numerical index and the original uniform
large-nu/small-delta conclusion are not supplied by this module.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketCompact
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketContinuity
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketSmallRemainder
open KnotHolonomy.ContractRevision20261030.CompactFromSmallRemainders

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p k : ℕ) : NormedAddCommGroup (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : Module ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : MulAction ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : NormedSpace ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance

include hS in
theorem actualBackgroundCoreBracket_isCompact
    (k : ℕ) (hk : 2 ≤ k) (a : backgroundCore S k)
    (L : OriginalTensorSobolevModule S 1 (k+1) →L[ℝ]
      OriginalTensorSobolevModule S 2 k)
    (hL : ∀ b : backgroundCore S (k+1),
      backgroundBracketPhysical S 2 k (L (actualBracketCoreElement S 1 (k+1) b))
        (nativeTensorCommutator S.bundle a.val.val b.val.val)) :
    IsCompactOperator L := by
  letI : CompleteSpace (OriginalTensorSobolevModule S 2 k) :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k).completeSpace_coe
  let Z (N : ℕ) := JetL2 (n := 4)
    (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (S.measure.restrict (actualBracketInterior S N)) 1 k
  exact isCompactOperator_of_small_compact_remainders Z L
    (fun N => actualLowerJetRestrict S 1 k (actualBracketInterior S N))
    (fun N => actualBracketInterior_lowerJet_isCompact S hS k N)
    (actualBackgroundCoreBracket_small_remainder S hS k hk a L hL)

include hS in
/-- The SAME original bilinear bracket has compact right operators for
every completed unweighted background. No rate or support condition on
that background is an input. -/
theorem actualBackgroundBracket_exists_compactContinuousLinear (k : ℕ) (hk : 2 ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 k →L[ℝ]
        (OriginalTensorSobolevModule S 1 (k+1) →L[ℝ]
          OriginalTensorSobolevModule S 2 k),
      (∀ u, IsCompactOperator (B u)) ∧
      ∀ (u : OriginalTensorSobolevModule S 1 k)
        (v : OriginalTensorSobolevModule S 1 (k+1))
        (a b : ASDAdjoint.CovariantTensor S.bundle 1),
        backgroundBracketPhysical S 1 k u a →
        backgroundBracketPhysical S 1 (k+1) v b →
        backgroundBracketPhysical S 2 k (B u v)
          (nativeTensorCommutator S.bundle a b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : CompleteSpace (OriginalTensorSobolevModule S 2 k) :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k).completeSpace_coe
  obtain ⟨B,hB⟩ := actualBackgroundBracket_exists_continuousLinear S hS k hk
  refine ⟨B,?_,hB⟩
  have hcore (a : backgroundCore S k) :
      IsCompactOperator (B (actualBracketCoreElement S 1 k a)) := by
    apply actualBackgroundCoreBracket_isCompact S hS k hk a
    intro b
    exact hB _ _ _ _ (originalCore_physical_self S 1 k a)
      (originalCore_physical_self S 1 (k+1) b)
  intro u
  obtain ⟨a,ha⟩ := sobolev_core_sequence S 1 k u
  have hu : Tendsto (fun n => actualBracketCoreElement S 1 k (a n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr ha
  exact isCompactOperator_of_tendsto ((B.continuous.tendsto u).comp hu)
    (Eventually.of_forall fun n => hcore (a n))

include hS in
private theorem actualBackgroundBracket_exists_compactContinuousLinear_order
    (k m : ℕ) (hk : 2 ≤ k) (hm : k+1=m) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 k →L[ℝ]
        (OriginalTensorSobolevModule S 1 m →L[ℝ]
          OriginalTensorSobolevModule S 2 k),
      (∀ u, IsCompactOperator (B u)) ∧
      ∀ (u : OriginalTensorSobolevModule S 1 k)
        (v : OriginalTensorSobolevModule S 1 m)
        (a b : ASDAdjoint.CovariantTensor S.bundle 1),
        backgroundBracketPhysical S 1 k u a →
        backgroundBracketPhysical S 1 m v b →
        backgroundBracketPhysical S 2 k (B u v)
          (nativeTensorCommutator S.bundle a b) := by
  subst m
  exact actualBackgroundBracket_exists_compactContinuousLinear S hS k hk

include hS in
/-- The exact original m-to-(m-1) direction, with the literal mixed
commutator appearing in the unchanged full graph construction. -/
theorem actualOriginalBackgroundBracket_exists_compactContinuousLinear :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 (S.order-1) →L[ℝ]
        (OriginalTensorSobolevModule S 1 S.order →L[ℝ]
          OriginalTensorSobolevModule S 2 (S.order-1)),
      (∀ u, IsCompactOperator (B u)) ∧
      ∀ (u : OriginalTensorSobolevModule S 1 (S.order-1))
        (v : OriginalTensorSobolevModule S 1 S.order)
        (a b : ASDAdjoint.CovariantTensor S.bundle 1),
        backgroundBracketPhysical S 1 (S.order-1) u a →
        backgroundBracketPhysical S 1 S.order v b →
        backgroundBracketPhysical S 2 (S.order-1) (B u v)
          (nativeMixedCommutatorTensor S.bundle a b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hm : (S.order-1)+1 = S.order := Nat.sub_add_cancel (by have := hS.order_admissible; omega)
  have h := actualBackgroundBracket_exists_compactContinuousLinear_order S hS (S.order-1)
    S.order (by have := hS.order_admissible; omega) hm
  obtain ⟨B,hcompact,hphysical⟩ := h
  refine ⟨B,hcompact,?_⟩
  intro u v a b ha hb
  rw [←originalTensorCommutator_one_eq_mixed]
  exact hphysical u v a b ha hb

include hS in
/-- This identifies any old native-term choice on its prescribed dense
core with the SAME compact operator; no alternative weak domain is used. -/
theorem actualOriginalBackgroundBracket_isCompact_of_core_physical
    (u : OriginalTensorSobolevModule S 1 (S.order-1))
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : backgroundBracketPhysical S 1 (S.order-1) u a)
    (L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
      OriginalTensorSobolevModule S 2 (S.order-1))
    (hL : ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order,
      backgroundBracketPhysical S 2 (S.order-1)
        (L (actualBracketCoreElement S 1 S.order b))
        (nativeMixedCommutatorTensor S.bundle a b.val.val)) :
    IsCompactOperator L := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨B,hcompact,hphysical⟩ := actualOriginalBackgroundBracket_exists_compactContinuousLinear S hS
  have heq := actualOriginalBackgroundBracket_eq_of_core_physical S hS u a ha
    (B u) L (fun v b hb => hphysical u v a b ha hb) hL
  rw [heq]
  exact hcompact u

#print axioms actualBackgroundCoreBracket_isCompact
#print axioms actualBackgroundBracket_exists_compactContinuousLinear
#print axioms actualOriginalBackgroundBracket_exists_compactContinuousLinear
#print axioms actualOriginalBackgroundBracket_isCompact_of_core_physical
end KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketCompact
end
