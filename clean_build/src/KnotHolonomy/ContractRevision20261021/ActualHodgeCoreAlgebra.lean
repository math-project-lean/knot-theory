import KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
import KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAdmission
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeZero
import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

/-!
SOURCE ONLY. The literal original Hodge image acts on the SAME genuine
alternating NEW core, with the original reference, metric and full-source
orbifold conditions. Its finite-jet difference estimate follows from the
separately measurable NEW jet functions in ActualHodgeCoreAdmission.

Only carrier-independent finite-product norm algebra is reused. The
bound (k+1) is sufficient for completion; no old vector MemLp or arbitrary
rank-two core extension is used. All new Hodge prerequisites still need
their own native source and whole-owner audit qualification.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAdmission
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance hodgeCoreMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def hodgeTwoFormCore (k : ℕ) (a : TwoFormCore S k) : TwoFormCore S k :=
  ⟨actualHodgeCore S hS a.form k a.core a.tensor_eq,
    (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q)), rfl⟩

theorem hodgeTwoFormCore_form (k : ℕ) (a : TwoFormCore S k) :
    (hodgeTwoFormCore S hS k a).form =
      fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q) := rfl

theorem hodgeCoreJet_zero (k : ℕ) :
    twoFormCoreJet S k (hodgeTwoFormCore S hS k (twoFormCoreZero S k)) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hc : (hodgeTwoFormCore S hS k (twoFormCoreZero S k)).core =
      (twoFormCoreZero S k).core := by
    apply Subtype.ext
    apply Subtype.ext
    funext q
    change (ASDGeometry.hodgeAt S.completion S.metricData.metric q 0).toContinuousMultilinearMap = 0
    rw [nativeHodgeAt_zero]
    rfl
  change KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k
    (hodgeTwoFormCore S hS k (twoFormCoreZero S k)).core = 0
  rw [hc]
  exact twoFormCoreJet_zero S k

theorem hodgeCoreJet_add (k : ℕ) (a b : TwoFormCore S k) :
    twoFormCoreJet S k (hodgeTwoFormCore S hS k (twoFormCoreAdd S k a b)) =
      twoFormCoreJet S k (hodgeTwoFormCore S hS k a) +
        twoFormCoreJet S k (hodgeTwoFormCore S hS k b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hc : (hodgeTwoFormCore S hS k (twoFormCoreAdd S k a b)).core =
      (twoFormCoreAdd S k (hodgeTwoFormCore S hS k a)
        (hodgeTwoFormCore S hS k b)).core := by
    apply Subtype.ext
    apply Subtype.ext
    funext q
    change (ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (a.form q + b.form q)).toContinuousMultilinearMap =
        (ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q)).toContinuousMultilinearMap +
        (ASDGeometry.hodgeAt S.completion S.metricData.metric q (b.form q)).toContinuousMultilinearMap
    rw [nativeHodgeAt_add, ContinuousAlternatingMap.toContinuousMultilinearMap_add]
  change KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k
    (hodgeTwoFormCore S hS k (twoFormCoreAdd S k a b)).core = _
  rw [hc]
  exact twoFormCoreJet_add S k _ _

theorem hodgeCoreJet_smul (k : ℕ) (c : ℝ) (a : TwoFormCore S k) :
    twoFormCoreJet S k (hodgeTwoFormCore S hS k (twoFormCoreSmul S k c a)) =
      c • twoFormCoreJet S k (hodgeTwoFormCore S hS k a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hc : (hodgeTwoFormCore S hS k (twoFormCoreSmul S k c a)).core =
      (twoFormCoreSmul S k c (hodgeTwoFormCore S hS k a)).core := by
    apply Subtype.ext
    apply Subtype.ext
    funext q
    change (ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (c • a.form q)).toContinuousMultilinearMap =
        c • (ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q)).toContinuousMultilinearMap
    rw [nativeHodgeAt_smul, ContinuousAlternatingMap.toContinuousMultilinearMap_smul]
  change KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k
    (hodgeTwoFormCore S hS k (twoFormCoreSmul S k c a)).core = _
  rw [hc]
  exact twoFormCoreJet_smul S k c _

theorem hodgeCoreJet_sub (k : ℕ) (a b : TwoFormCore S k) :
    twoFormCoreJet S k (hodgeTwoFormCore S hS k (twoFormCoreSub S k a b)) =
      twoFormCoreJet S k (hodgeTwoFormCore S hS k a) -
        twoFormCoreJet S k (hodgeTwoFormCore S hS k b) := by
  rw [twoFormCoreSub, hodgeCoreJet_add, hodgeCoreJet_smul,
    neg_one_smul, sub_eq_add_neg]

/-- This equality is between norms of NEW Lp classes. Both actual
coefficient functions have their own measurability and admission proofs. -/
theorem hodgeCoreJet_component_enorm (k : ℕ) (a : TwoFormCore S k)
    (j : Fin (k + 1)) :
    ‖twoFormCoreJet S k (hodgeTwoFormCore S hS k a) j‖ₑ =
      ‖twoFormCoreJet S k a j‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hF : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (a.form q).toContinuousMultilinearMap) := by
    rw [← a.tensor_eq]
    exact a.core.val.property.1
  calc
    ‖twoFormCoreJet S k (hodgeTwoFormCore S hS k a) j‖ₑ =
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (fun q => (ASDGeometry.hodgeAt S.completion
            S.metricData.metric q (a.form q)).toContinuousMultilinearMap) j.val)
          2 S.measure :=
      Lp.enorm_toLp ((hodgeTwoFormCore S hS k a).core.val.property.2 j)
    _ = eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (fun q => (a.form q).toContinuousMultilinearMap) j.val)
          2 S.measure := actualHodge_unweightedJet_eLpNorm S a.form hF j.val 2
    _ = ‖twoFormCoreJet S k a j‖ₑ := by
      rw [← a.tensor_eq]
      exact (Lp.enorm_toLp (a.core.val.property.2 j)).symm

theorem hodgeCoreJet_norm_bound (k : ℕ) (a : TwoFormCore S k) :
    ‖twoFormCoreJet S k (hodgeTwoFormCore S hS k a)‖ₑ ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ‖twoFormCoreJet S k a‖ₑ := by
  calc
    _ ≤ ∑ j : Fin (k + 1),
        ‖twoFormCoreJet S k (hodgeTwoFormCore S hS k a) j‖ₑ :=
      nativeFiniteJet_enorm_le_sum _
    _ = ∑ j : Fin (k + 1), ‖twoFormCoreJet S k a j‖ₑ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hodgeCoreJet_component_enorm S hS k a j
    _ ≤ ∑ _j : Fin (k + 1), ‖twoFormCoreJet S k a‖ₑ := by
      apply Finset.sum_le_sum
      intro j hj
      exact PiLp.enorm_apply_le _ j
    _ = _ := by simp

/-- The two outputs come from the same two actual core tensors. Their
difference is the literal Hodge image of the actual alternating difference. -/
theorem hodgeCoreJet_difference_norm_bound (k : ℕ) (a b : TwoFormCore S k) :
    ‖twoFormCoreJet S k (hodgeTwoFormCore S hS k a) -
        twoFormCoreJet S k (hodgeTwoFormCore S hS k b)‖ₑ ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ‖twoFormCoreJet S k a - twoFormCoreJet S k b‖ₑ := by
  rw [← hodgeCoreJet_sub]
  have h := hodgeCoreJet_norm_bound S hS k (twoFormCoreSub S k a b)
  rw [twoFormCoreJet_sub] at h
  exact h

#print axioms hodgeTwoFormCore
#print axioms hodgeCoreJet_zero
#print axioms hodgeCoreJet_add
#print axioms hodgeCoreJet_smul
#print axioms hodgeCoreJet_sub
#print axioms hodgeCoreJet_component_enorm
#print axioms hodgeCoreJet_norm_bound
#print axioms hodgeCoreJet_difference_norm_bound
end KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
