import KnotHolonomy.ContractRevision20261021.BracketGraphTerm

set_option maxHeartbeats 8000000

/-!
SOURCE ONLY, not kernel checked in this session.

The original rank-one background bracket is continuous in the background
in OPERATOR NORM on the same original whole-jet completions. The construction
uses the existing completed bracket, its original uniform product bound,
and physical zero-jet faithfulness. The background is unweighted; the source
and target orders are exactly m and m-1 at the original caller.

This is the common first step for either compact-coefficient approximation
or ambient output-jet truncation. The original smooth core is NOT asserted
to have compact support. No compactness, first Fredholm theorem, numerical
index formula, or large-nu/small-delta uniform conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketContinuity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

-- Cache only the existing submodule instances for the nested operator space.
-- The carrier, scalar action and whole-jet norm are unchanged.
local instance (p k : ℕ) : NormedAddCommGroup (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : Module ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : MulAction ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance
local instance (p k : ℕ) : NormedSpace ℝ (OriginalTensorSobolevModule S p k) :=
  inferInstance

abbrev backgroundBracketPhysical (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k)
    (a : ASDAdjoint.CovariantTensor S.bundle p) : Prop :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v a

private theorem actualTensorBracket_add_left
    (a a' b : ASDAdjoint.CovariantTensor S.bundle 1) :
    nativeTensorCommutator S.bundle (fun q => a q+a' q) b =
      fun q => nativeTensorCommutator S.bundle a b q +
        nativeTensorCommutator S.bundle a' b q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [nativeTensorCommutator, actualBilinearTensorProduct_apply, ContinuousMultilinearMap.add_apply,
    map_add, ContinuousLinearMap.add_apply]

private theorem actualTensorBracket_smul_left
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (c : ℝ) :
    nativeTensorCommutator S.bundle (fun q => c • a q) b =
      fun q => c • nativeTensorCommutator S.bundle a b q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [nativeTensorCommutator, actualBilinearTensorProduct_apply, ContinuousMultilinearMap.smul_apply,
    map_smul, ContinuousLinearMap.smul_apply]

include hS in
/-- The one necessary rank-one product direction. The operator and its
operator-norm continuity precede both inputs and EVERY physical representative. -/
theorem actualBackgroundBracket_exists_continuousLinear (k : ℕ) (hk : 2 ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 k →L[ℝ]
        (OriginalTensorSobolevModule S 1 (k+1) →L[ℝ]
          OriginalTensorSobolevModule S 2 k),
      ∀ (u : OriginalTensorSobolevModule S 1 k)
        (v : OriginalTensorSobolevModule S 1 (k+1))
        (a b : ASDAdjoint.CovariantTensor S.bundle 1),
        backgroundBracketPhysical S 1 k u a →
        backgroundBracketPhysical S 1 (k+1) v b →
        backgroundBracketPhysical S 2 k (B u v)
          (nativeTensorCommutator S.bundle a b) := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hprod⟩ :=
    KnotHolonomy.ContractRevision20261021.BracketLinearMap.originalCompletedBracket_boundedLinear_right
      S hS 1 1 k hk
  let rep (l : ℕ) (v : OriginalTensorSobolevModule S 1 l) :=
    (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 l v).val 0
  have hrep (l : ℕ) (v : OriginalTensorSobolevModule S 1 l) :
      backgroundBracketPhysical S 1 l v (rep l v) :=
    originalSobolev_canonicalWeakWitness_physical S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 l v
  choose L hLphysical hLbound using
    fun v : OriginalTensorSobolevModule S 1 k => hprod v (rep k v) (hrep k v)
  have hphysical (u : OriginalTensorSobolevModule S 1 k)
      (v : OriginalTensorSobolevModule S 1 (k+1))
      (a b : ASDAdjoint.CovariantTensor S.bundle 1)
      (ha : backgroundBracketPhysical S 1 k u a)
      (hb : backgroundBracketPhysical S 1 (k+1) v b) :
      backgroundBracketPhysical S 2 k (L u v)
        (nativeTensorCommutator S.bundle a b) := by
    apply originalPhysical_congr S 2 k (fun _ => 1) (L u v)
      (nativeTensorCommutator S.bundle (rep k u) b)
      (nativeTensorCommutator S.bundle a b) (hLphysical u v b hb)
    have hae := originalPhysical_tensor_ae_canonicalZero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 k u a ha
    filter_upwards [hae] with q hq
    change actualBilinearTensorProduct _ (rep k u q) (b q) =
      actualBilinearTensorProduct _ (a q) (b q)
    change a q = rep k u q at hq
    rw [hq]
  have hadd (u w : OriginalTensorSobolevModule S 1 k) : L (u+w) = L u+L w := by
    apply ContinuousLinearMap.ext
    intro v
    have hi := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1)
      u w (rep k u) (rep k w) (hrep k u) (hrep k w)
    have ho := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1)
      (L u v) (L w v)
      (nativeTensorCommutator S.bundle (rep k u) (rep (k+1) v))
      (nativeTensorCommutator S.bundle (rep k w) (rep (k+1) v))
      (hphysical u v _ _ (hrep k u) (hrep (k+1) v))
      (hphysical w v _ _ (hrep k w) (hrep (k+1) v))
    apply originalUnweightedPhysical_injective S hS 2 k
      (L (u+w) v) ((L u+L w) v)
      (nativeTensorCommutator S.bundle (fun q => rep k u q+rep k w q) (rep (k+1) v))
      (hphysical (u+w) v _ _ hi (hrep (k+1) v))
    rw [actualTensorBracket_add_left]
    exact ho
  have hsmul (c : ℝ) (u : OriginalTensorSobolevModule S 1 k) :
      L (c • u) = c • L u := by
    apply ContinuousLinearMap.ext
    intro v
    have hi := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) c u (rep k u) (hrep k u)
    have ho := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) c (L u v)
      (nativeTensorCommutator S.bundle (rep k u) (rep (k+1) v))
      (hphysical u v _ _ (hrep k u) (hrep (k+1) v))
    apply originalUnweightedPhysical_injective S hS 2 k
      (L (c • u) v) ((c • L u) v)
      (nativeTensorCommutator S.bundle (fun q => c • rep k u q) (rep (k+1) v))
      (hphysical (c • u) v _ _ hi (hrep (k+1) v))
    rw [actualTensorBracket_smul_left]
    exact ho
  let B : OriginalTensorSobolevModule S 1 k →ₗ[ℝ]
      (OriginalTensorSobolevModule S 1 (k+1) →L[ℝ] OriginalTensorSobolevModule S 2 k) :=
    { toFun := L
      map_add' := hadd
      map_smul' := hsmul }
  have hnorm (u : OriginalTensorSobolevModule S 1 k) : ‖B u‖ ≤ C*‖u‖ :=
    ContinuousLinearMap.opNorm_le_bound (L u) (mul_nonneg hC (norm_nonneg _)) (hLbound u)
  exact ⟨B.mkContinuous C hnorm,hphysical⟩

include hS in
private theorem actualBackgroundBracket_exists_continuousLinear_order
    (k m : ℕ) (hk : 2 ≤ k) (hm : k+1=m) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 k →L[ℝ]
        (OriginalTensorSobolevModule S 1 m →L[ℝ]
          OriginalTensorSobolevModule S 2 k),
      ∀ (u : OriginalTensorSobolevModule S 1 k)
        (v : OriginalTensorSobolevModule S 1 m)
        (a b : ASDAdjoint.CovariantTensor S.bundle 1),
        backgroundBracketPhysical S 1 k u a →
        backgroundBracketPhysical S 1 m v b →
        backgroundBracketPhysical S 2 k (B u v)
          (nativeTensorCommutator S.bundle a b) := by
  subst m
  exact actualBackgroundBracket_exists_continuousLinear S hS k hk

include hS in
/-- Exact original orders and the SAME literal mixed commutator used in
nativeConjugatedFirstTensor. No weight is applied to the background. -/
theorem actualOriginalBackgroundBracket_exists_continuousLinear :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : OriginalTensorSobolevModule S 1 (S.order-1) →L[ℝ]
        (OriginalTensorSobolevModule S 1 S.order →L[ℝ]
          OriginalTensorSobolevModule S 2 (S.order-1)),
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
  have h := actualBackgroundBracket_exists_continuousLinear_order S hS (S.order-1)
    S.order (by have := hS.order_admissible; omega) hm
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro u v a b ha hb
  rw [← originalTensorCommutator_one_eq_mixed]
  exact hB u v a b ha hb

/-- The actual original core sequence gives operator-norm approximation
for the map just constructed. It gives NO compact-support assertion. -/
theorem actualOriginalBackgroundBracket_core_norm_approximation
    (B : OriginalTensorSobolevModule S 1 (S.order-1) →L[ℝ]
      (OriginalTensorSobolevModule S 1 S.order →L[ℝ]
        OriginalTensorSobolevModule S 2 (S.order-1)))
    (u : OriginalTensorSobolevModule S 1 (S.order-1)) :
    ∃ a : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1),
      Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1) (a n)) atTop (𝓝 u.val) ∧
      Tendsto (fun n => B (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1) (a n))) atTop (𝓝 (B u)) := by
  obtain ⟨a,ha⟩ := sobolev_core_sequence S 1 (S.order-1) u
  refine ⟨a,ha,?_⟩
  exact (B.continuous.tendsto u).comp (tendsto_subtype_rng.mpr ha)

include hS in
/-- A map supplied by the old core-only bracket theorem is the SAME map.
Equality is extended from the actual prescribed dense core, not from an
assumed maximal weak domain or a newly chosen background representative. -/
theorem actualOriginalBackgroundBracket_eq_of_core_physical
    (u : OriginalTensorSobolevModule S 1 (S.order-1))
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : backgroundBracketPhysical S 1 (S.order-1) u a)
    (B L : OriginalTensorSobolevModule S 1 S.order →L[ℝ]
      OriginalTensorSobolevModule S 2 (S.order-1))
    (hB : ∀ (v : OriginalTensorSobolevModule S 1 S.order)
      (b : ASDAdjoint.CovariantTensor S.bundle 1),
      backgroundBracketPhysical S 1 S.order v b →
      backgroundBracketPhysical S 2 (S.order-1) (B v)
        (nativeMixedCommutatorTensor S.bundle a b))
    (hL : ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order,
      backgroundBracketPhysical S 2 (S.order-1)
        (L (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 S.order b))
        (nativeMixedCommutatorTensor S.bundle a b.val.val)) : L = B := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨b,hb⟩ := sobolev_core_sequence S 1 S.order v
  let x (n : ℕ) : OriginalTensorSobolevModule S 1 S.order :=
    KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order (b n)
  have hx : Tendsto x atTop (𝓝 v) := tendsto_subtype_rng.mpr hb
  have heq (n : ℕ) : L (x n) = B (x n) :=
    originalUnweightedPhysical_injective S hS 2 (S.order-1)
      (L (x n)) (B (x n)) (nativeMixedCommutatorTensor S.bundle a (b n).val.val)
      (hL (b n)) (hB (x n) (b n).val.val (originalCore_physical_self S 1 S.order (b n)))
  have hlimL := (L.continuous.tendsto v).comp hx
  have hlimB := (B.continuous.tendsto v).comp hx
  have hseq : (fun n => L (x n)) = fun n => B (x n) := funext heq
  change Tendsto (fun n => L (x n)) atTop (𝓝 (L v)) at hlimL
  rw [hseq] at hlimL
  exact tendsto_nhds_unique hlimL hlimB

#print axioms actualBackgroundBracket_exists_continuousLinear
#print axioms actualOriginalBackgroundBracket_exists_continuousLinear
#print axioms actualOriginalBackgroundBracket_core_norm_approximation
#print axioms actualOriginalBackgroundBracket_eq_of_core_physical
end KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketContinuity
end
