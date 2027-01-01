import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261021.CompletedDerivative
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-! A genuine bounded linear principal derivative on the original
completed jet submodules. Linearity follows from the exact input-first /
output-zero class identity and already proved original zero faithfulness.
Its restriction to every original core is the actual native derivative. -/
/-!
E21 UNVERIFIED SOURCE. These maps have the exact revised core-closure
carriers, actual physical operators, original whole-jet norms, and one
output for each input. Linearity uses proved zero-jet faithfulness, not
an independent witness for each algebra law. The scalar injection uses
one genuine scalar core sequence and the actual zero self-dual tensor.
All statements require exact-source native checking and a fresh audit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.DerivativeLinearMap
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreDerivative KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalDerivativeLinearMapMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalSobolevDerivative_boundedLinear (p k : ℕ) :
    ∃ L : OriginalTensorSobolevModule S p (k+1) →L[ℝ]
        OriginalTensorSobolevModule S (p+1) k,
      (∀ u, (L u).val 0 = u.val (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ : Fin (k+1+1))) ∧
      ∀ u, ‖L u‖ ≤ (k+1 : ℝ)*‖u‖ := by
  classical
  have hex (u : OriginalTensorSobolevModule S p (k+1)) :
      ∃ w : OriginalTensorSobolevModule S (p+1) k,
        w.val 0 = u.val (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ : Fin (k+1+1)) ∧
        ‖w.val‖ₑ ≤ (k+1 : ℝ≥0∞) * ‖u.val‖ₑ :=
    originalSobolevDerivative_exists_zero_bound S hS p k u
  choose W hzero hnorm using hex
  have hadd (u v : OriginalTensorSobolevModule S p (k+1)) : W (u+v) = W u+W v := by
    apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume (p+1) k
    change (W (u+v)).val 0 = (W u).val 0+(W v).val 0
    rw [hzero,hzero,hzero]
    rfl
  have hsmul (c : ℝ) (u : OriginalTensorSobolevModule S p (k+1)) : W (c • u) = c • W u := by
    apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume (p+1) k
    change (W (c • u)).val 0 = c • (W u).val 0
    rw [hzero,hzero]
    rfl
  let f : OriginalTensorSobolevModule S p (k+1) →ₗ[ℝ]
      OriginalTensorSobolevModule S (p+1) k :=
    { toFun := W
      map_add' := hadd
      map_smul' := hsmul }
  have hreal (u : OriginalTensorSobolevModule S p (k+1)) :
      ‖f u‖ ≤ (k+1 : ℝ)*‖u‖ := by
    change ‖(W u).val‖ ≤ (k+1 : ℝ)*‖u.val‖
    have hC : (k+1 : ℝ≥0∞) ≠ ⊤ := by simp
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) (hnorm u)
    have hCr : (k+1 : ℝ≥0∞).toReal = (k+1 : ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using ENNReal.toReal_natCast (k+1)
    simpa only [ENNReal.toReal_mul,hCr,toReal_enorm] using hr
  exact ⟨f.mkContinuous (k+1 : ℝ) hreal,hzero,hreal⟩

def originalSobolevDerivativeMap (p k : ℕ) :
    OriginalTensorSobolevModule S p (k+1) →L[ℝ] OriginalTensorSobolevModule S (p+1) k :=
  (originalSobolevDerivative_boundedLinear S hS p k).choose

theorem originalSobolevDerivativeMap_zero_class (p k : ℕ)
    (u : OriginalTensorSobolevModule S p (k+1)) :
    (originalSobolevDerivativeMap S hS p k u).val 0 = u.val (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ : Fin (k+1+1)) :=
  (originalSobolevDerivative_boundedLinear S hS p k).choose_spec.1 u

theorem originalSobolevDerivativeMap_norm_bound (p k : ℕ)
    (u : OriginalTensorSobolevModule S p (k+1)) :
    ‖originalSobolevDerivativeMap S hS p k u‖ ≤ (k+1 : ℝ)*‖u‖ :=
  (originalSobolevDerivative_boundedLinear S hS p k).choose_spec.2 u

/-- This map physically realizes the first tensor of the same canonical
weak family, including for any original representative of the input. -/
theorem originalSobolevDerivativeMap_physical_canonicalFirst (p k : ℕ)
    (u : OriginalTensorSobolevModule S p (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+1) k (fun _ => 1)
      (originalSobolevDerivativeMap S hS p k u)
      ((originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint hS.volume p (k+1) u).val (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ : Fin (k+1+1))) :=
  originalDerivative_physical_canonicalFirst_of_zero_class S hS p k u
    (originalSobolevDerivativeMap S hS p k u) (originalSobolevDerivativeMap_zero_class S hS p k u)

/-- Exact agreement with the actual native first derivative on EVERY
original orbifold core; this is equality of whole completed jet arrays. -/
theorem originalSobolevDerivativeMap_ofCore (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (k+1)) :
    originalSobolevDerivativeMap S hS p k
        (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p (k+1) b) =
      KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+1) k
        (originalCoreCovariantDerivative S hS p k b) := by
  apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume (p+1) k
  change (originalSobolevDerivativeMap S hS p k
      (KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p (k+1) b)).val 0 = _
  exact (originalSobolevDerivativeMap_zero_class S hS p k _).trans
    (originalCoreCovariantDerivative_zero_jetMap S hS p k b).symm

#print axioms originalSobolevDerivative_boundedLinear
#print axioms originalSobolevDerivativeMap
#print axioms originalSobolevDerivativeMap_ofCore

end KnotHolonomy.ContractRevision20261021.DerivativeLinearMap
