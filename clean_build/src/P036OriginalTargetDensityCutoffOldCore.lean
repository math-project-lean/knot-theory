import P053N12RawDensityCompactCore
import P053N12RawDensityTails
import P036OriginalPhysicalFiniteCore
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

abbrev originalTensorJet {p : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle p) (j : ℕ) :=
  KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j

/-- The exact old finite-norm core produced by physical readback of the
constructed compact native candidate; no finite-norm or density input is
assumed for that candidate. -/
def originalCutoffOldCore (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (radius : ℝ) (hR : 2 ≤ radius)
    (a : originalFiniteCore S p m) : originalFiniteCore S p m :=
  physicalCore S hS R m (originalTensorCutoffCore S hS radius hR a.val.val
    a.val.property.1 a.property R)

theorem originalCutoffOldCore_value (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (radius : ℝ) (hR : 2 ≤ radius)
    (a : originalFiniteCore S p m) :
    (originalCutoffOldCore S hS p m R radius hR a).val.val = originalCutoffTensor S radius a.val.val :=
  originalTensorCutoffCore_physical S hS radius hR a.val.val a.val.property.1 a.property R

theorem originalTensorJet_congr_on_open {p : ℕ}
    (a b : ASDAdjoint.CovariantTensor S.bundle p)
    (ha : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (hab : ∀ q ∈ U, a q = b q) (j : ℕ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ U) :
    originalTensorJet S a j q = originalTensorJet S b j q := by
  unfold originalTensorJet KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
  apply congrArg (WithLp.toLp 2)
  funext index
  rw [jetAt_congr_on_open ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 a b ha hb U hU hab j q hq]

/-- Every prescribed ordered jet agrees with the original on the whole
inner time region. This uses locality of the original covariant derivative. -/
theorem originalCutoffOldCore_jet_eq_of_time_lt (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (radius : ℝ) (hR : 2 ≤ radius)
    (a : originalFiniteCore S p m) (j : ℕ)
    (q : ASDGeometry.Complement S.completion) (hq : actualAttachedTime d q.val < radius) :
    originalTensorJet S (originalCutoffOldCore S hS p m R radius hR a).val.val j q =
      originalTensorJet S a.val.val j q := by
  let U : Set (ASDGeometry.Complement S.completion) := {x | actualAttachedTime d x.val < radius}
  have hU : IsOpen U := isOpen_lt
    ((actualAttachedTime_continuous d).comp continuous_subtype_val) continuous_const
  apply originalTensorJet_congr_on_open S _ _
    (originalCutoffOldCore S hS p m R radius hR a).val.property.1 a.val.property.1 U hU _ j q hq
  intro x hx
  rw [originalCutoffOldCore_value]
  change originalTimeCutoff S radius x.val • a.val.val x = a.val.val x
  rw [originalTimeCutoff_one_of_time_le S radius x.val (le_of_lt hx)]
  exact one_smul ℝ (a.val.val x)

theorem originalCutoffOldCore_jet_eventually_eq (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) (j : ℕ)
    (q : ASDGeometry.Complement S.completion) :
    ∀ᶠ n : ℕ in atTop,
      originalTensorJet S (originalCutoffOldCore S hS p m R (2+(n:ℝ))
        (le_add_of_nonneg_right (Nat.cast_nonneg n)) a).val.val j q = originalTensorJet S a.val.val j q := by
  obtain ⟨N,hN⟩ := exists_nat_gt (actualAttachedTime d q.val)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply originalCutoffOldCore_jet_eq_of_time_lt S hS p m R (2+(n:ℝ))
    (le_add_of_nonneg_right (Nat.cast_nonneg n)) a j q
  have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

#print axioms originalCutoffOldCore
#print axioms originalCutoffOldCore_value
#print axioms originalTensorJet_congr_on_open
#print axioms originalCutoffOldCore_jet_eventually_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
