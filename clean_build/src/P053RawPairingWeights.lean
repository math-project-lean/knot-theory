import P053RawGlobalI13

/-! Literal order-zero physical weight transfer on the orientation-free
raw global form, with the original measure and genuine half-SD factor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped ContDiff Topology ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativePositiveWeights
namespace P053.RawPairingWeights
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (L : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (mu : Measure M) [IsFiniteMeasureOnCompacts mu]

section Ordered
variable {q : ℕ} (R : NativeOrderedTensorData A V B q) (r : ℝ≥0∞)
local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local notation "F" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R r 0

theorem ordered_zero_weight_transfer (w : BaseWeight A) (s t : Core) :
    (F).inner (coreEquiv R.toNativeLinearTransport w s) t =
      (F).inner s (coreEquiv R.toNativeLinearTransport w t) := by
  change r.toReal * (∫ p, RawAtlasScalarDescent.globalJetPairingField
    L C g hC hΓ hCov 0 mu (coreEquiv R.toNativeLinearTransport w s) t p ∂mu) =
    r.toReal * (∫ p, RawAtlasScalarDescent.globalJetPairingField
    L C g hC hΓ hCov 0 mu s (coreEquiv R.toNativeLinearTransport w t) p ∂mu)
  apply congrArg (r.toReal * ·)
  apply integral_congr_ae
  filter_upwards [] with p
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  rw [RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov 0 mu _ _ i z hz,
    RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov 0 mu _ _ i z hz]
  exact I13OriginalPhysicalPairing.zero_jet_weight_transfer R C g w s t i z
end Ordered

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (r : ℝ≥0∞)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local notation "F0" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R0 r 0
local notation "F2" => RawStageDistribution.orderedForm L C g hC hΓ hCov mu R2 r 0
local notation "FT" => RawStageDistribution.targetForm L C g hC hΓ hCov mu R0 Ra R2 H r 0

theorem target_zero_weight_transfer (w : BaseWeight A)
    (s t : ActualNativeCores.Target A V B Ra H R0) :
    (FT).inner (targetEquiv R0 Ra H w s) t =
      (FT).inner s (targetEquiv R0 Ra H w t) := by
  change (F0).inner (coreEquiv R0.toNativeLinearTransport w s.1) t.1 + (1/2 : ℝ) *
    (F2).inner (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w s.2).val))
      (alternatingCoreToOrdered Ra R2 t.2.val) =
    (F0).inner s.1 (coreEquiv R0.toNativeLinearTransport w t.1) + (1/2 : ℝ) *
    (F2).inner (alternatingCoreToOrdered Ra R2 s.2.val)
      (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w t.2).val))
  rw [I13OriginalPhysicalPairing.alternating_ordered_weight,
    I13OriginalPhysicalPairing.alternating_ordered_weight,
    ordered_zero_weight_transfer L C g hC hΓ hCov mu R0 r w,
    ordered_zero_weight_transfer L C g hC hΓ hCov mu R2 r w]
end Target
#print axioms ordered_zero_weight_transfer
#print axioms target_zero_weight_transfer
end P053.RawPairingWeights
