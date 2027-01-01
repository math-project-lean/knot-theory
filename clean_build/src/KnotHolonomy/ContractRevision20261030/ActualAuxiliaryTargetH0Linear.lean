import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetZeroOrder

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Bounded projections of the SAME genuine scalar/self-dual lower target to
the original scalar and rank-two H0 closures. These are only continuous
linear wrappers around the existing singleton-jet normalization. The
genuine-target witness remains in actualLowerToGenuineZeroTarget.

The maps supply local L2 continuity for the actual pair-closure weak
equation. No local H1, closability, arbitrary rank-two target, or first
Fredholm assertion is introduced here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualReferencePairClosure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualLowerTargetScalarH0Linear : actualAuxiliaryTarget S →ₗ[ℝ]
    OriginalTensorSobolevModule S 0 0 where
  toFun := actualLowerTargetScalarH0 S
  map_add' y z := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := by omega
    subst j
    change (actualLowerTargetScalarH0 S (y+z)).val 0 =
      (actualLowerTargetScalarH0 S y).val 0 + (actualLowerTargetScalarH0 S z).val 0
    rw [(actualLowerTargetH0_zeroJets S (y+z)).1,
      (actualLowerTargetH0_zeroJets S y).1,(actualLowerTargetH0_zeroJets S z).1]
    rfl
  map_smul' c y := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := by omega
    subst j
    change (actualLowerTargetScalarH0 S (c • y)).val 0 =
      c • (actualLowerTargetScalarH0 S y).val 0
    rw [(actualLowerTargetH0_zeroJets S (c • y)).1,(actualLowerTargetH0_zeroJets S y).1]
    rfl

def actualLowerTargetTwoH0Linear : actualAuxiliaryTarget S →ₗ[ℝ]
    OriginalTensorSobolevModule S 2 0 where
  toFun := actualLowerTargetTwoH0 S
  map_add' y z := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := by omega
    subst j
    change (actualLowerTargetTwoH0 S (y+z)).val 0 =
      (actualLowerTargetTwoH0 S y).val 0 + (actualLowerTargetTwoH0 S z).val 0
    rw [(actualLowerTargetH0_zeroJets S (y+z)).2,
      (actualLowerTargetH0_zeroJets S y).2,(actualLowerTargetH0_zeroJets S z).2]
    rfl
  map_smul' c y := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    have hj : j = (0 : Fin 1) := by omega
    subst j
    change (actualLowerTargetTwoH0 S (c • y)).val 0 =
      c • (actualLowerTargetTwoH0 S y).val 0
    rw [(actualLowerTargetH0_zeroJets S (c • y)).2,(actualLowerTargetH0_zeroJets S y).2]
    rfl

theorem actualLowerTargetScalarH0_norm_le (y : actualAuxiliaryTarget S) :
    ‖actualLowerTargetScalarH0 S y‖ ≤ ‖y‖ := by
  rw [actualOriginalOrderZero_norm S 0,(actualLowerTargetH0_zeroJets S y).1]
  exact WithLp.norm_fst_le _ y.val

theorem actualLowerTargetTwoH0_norm_le (y : actualAuxiliaryTarget S) :
    ‖actualLowerTargetTwoH0 S y‖ ≤ ‖y‖ := by
  rw [actualOriginalOrderZero_norm S 2,(actualLowerTargetH0_zeroJets S y).2]
  exact WithLp.norm_snd_le _ y.val

def actualLowerTargetScalarH0Map : actualAuxiliaryTarget S →L[ℝ]
    OriginalTensorSobolevModule S 0 0 :=
  (actualLowerTargetScalarH0Linear S).mkContinuous 1 (fun y => by
    change ‖actualLowerTargetScalarH0 S y‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using actualLowerTargetScalarH0_norm_le S y)

def actualLowerTargetTwoH0Map : actualAuxiliaryTarget S →L[ℝ]
    OriginalTensorSobolevModule S 2 0 :=
  (actualLowerTargetTwoH0Linear S).mkContinuous 1 (fun y => by
    change ‖actualLowerTargetTwoH0 S y‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using actualLowerTargetTwoH0_norm_le S y)

theorem actualLowerTargetH0Map_zeroJets (y : actualAuxiliaryTarget S) :
    (actualLowerTargetScalarH0Map S y).val 0 = y.val.ofLp.1 ∧
      (actualLowerTargetTwoH0Map S y).val 0 = y.val.ofLp.2 :=
  actualLowerTargetH0_zeroJets S y

#print axioms actualLowerTargetScalarH0_norm_le
#print axioms actualLowerTargetTwoH0_norm_le
#print axioms actualLowerTargetH0Map_zeroJets
end KnotHolonomy.ContractRevision20261030.ActualAuxiliaryTargetH0Linear
end
