import P053RawGlobalI13Signed
import P053RawNegativeDistribution

/-! At every signed order the literal reciprocal-positive dual has the
same original compact-Stage-continuous physical distribution. Positive
orders reuse the existing paired native distribution unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativePositiveWeights NativePhysicalWeakAction
namespace P053.RawSignedDistribution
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
  (mu : Measure M) [IsFiniteMeasureOnCompacts mu] (r : ℝ≥0∞)

section Source
variable (R1 : NativeOrderedTensorData A V B 1) (w : BaseWeight A)
local notation "Carrier" => RawGlobalI13Signed.SourceCarrier L C g hC hΓ hCov mu r R1 w
local notation "U" => RawGlobalI13.sourceTransport L C g hC hΓ hCov mu R1 r

def source : (s : ℤ) → Carrier s → SourceNativeDistributions R1
  | .ofNat _,u => u.val.2
  | .negSucc m,u => sourceDistEquiv R1 w
      (RawNegativeDistribution.source L C g hC hΓ hCov mu r R1 (m+1)
        (u.comp (U (reciprocal w) (m+1)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem source_read (s : ℤ) (u : Carrier s) (a : ActualNativeCores.Source A V B R1) :
    (source L C g hC hΓ hCov mu r R1 w s u).val a =
      RawGlobalI13Signed.sourceDistribution L C g hC hΓ hCov mu r R1 w s u a := by
  cases s <;> rfl

theorem source_unitary_read (s : ℤ)
    (u : PhysicalSigned.Carrier (RawStageDistribution.orderedForm L C g hC hΓ hCov mu R1 r) s)
    (a : ActualNativeCores.Source A V B R1) :
    (source L C g hC hΓ hCov mu r R1 w s
      (RawGlobalI13Signed.sourceUnitary L C g hC hΓ hCov mu r R1 w s u)).val a =
      PhysicalSigned.distribution (RawStageDistribution.orderedForm L C g hC hΓ hCov mu R1 r)
        (fun m => RawGlobalI13.orderedOrderMap L C g hC hΓ hCov mu R1 r 0 m (Nat.zero_le m)) s u
        (coreEquiv R1.toNativeLinearTransport w a) :=
  (source_read L C g hC hΓ hCov mu r R1 w s _ a).trans
    (RawGlobalI13Signed.source_unitary_distribution L C g hC hΓ hCov mu r R1 w s u a)
end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (w : BaseWeight A)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local notation "Carrier" => RawGlobalI13Signed.TargetCarrier L C g hC hΓ hCov mu r R0 Ra R2 H w
local notation "U" => RawGlobalI13.targetTransport L C g hC hΓ hCov mu R0 Ra R2 H r

def target : (s : ℤ) → Carrier s → TargetNativeDistributions R0 Ra R2 H
  | .ofNat _,u => u.val.2
  | .negSucc m,u => targetDistEquiv R0 Ra R2 H w
      (RawNegativeDistribution.target L C g hC hΓ hCov mu r R0 Ra R2 H (m+1)
        (u.comp (U (reciprocal w) (m+1)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem target_read (s : ℤ) (u : Carrier s) (a : ActualNativeCores.Target A V B Ra H R0) :
    (target L C g hC hΓ hCov mu r R0 Ra R2 H w s u).val a =
      RawGlobalI13Signed.targetDistribution L C g hC hΓ hCov mu r R0 Ra R2 H w s u a := by
  cases s <;> rfl

theorem target_unitary_read (s : ℤ)
    (u : PhysicalSigned.Carrier (RawStageDistribution.targetForm L C g hC hΓ hCov mu R0 Ra R2 H r) s)
    (a : ActualNativeCores.Target A V B Ra H R0) :
    (target L C g hC hΓ hCov mu r R0 Ra R2 H w s
      (RawGlobalI13Signed.targetUnitary L C g hC hΓ hCov mu r R0 Ra R2 H w s u)).val a =
      PhysicalSigned.distribution (RawStageDistribution.targetForm L C g hC hΓ hCov mu R0 Ra R2 H r)
        (fun m => RawGlobalI13.targetOrderMap L C g hC hΓ hCov mu R0 Ra R2 H r 0 m (Nat.zero_le m)) s u
        (targetEquiv R0 Ra H w a) :=
  (target_read L C g hC hΓ hCov mu r R0 Ra R2 H w s _ a).trans
    (RawGlobalI13Signed.target_unitary_distribution L C g hC hΓ hCov mu r R0 Ra R2 H w s u a)
end Target
#print axioms source
#print axioms source_unitary_read
#print axioms target
#print axioms target_unitary_read
end P053.RawSignedDistribution
