import I13OriginalGlobalTransport
import I13OriginalWeightedHilbert
import P053E27Family
import P053PhysicalSequenceDual

/-! Signed extension of the literal original whole-global I13 carriers.
The nonnegative branch is the retained I13 paired-distribution carrier.
The negative branch is the strong dual of the reciprocal positive carrier.
All measures and forms are the original global forms, with no finite-cutoff
identification and no bounded-weight hypothesis on unweighted Sobolev space.
This candidate remains unverified until its strict receipt is recorded. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion NativeFiniteJets NativeExteriorJets NativeExteriorCompletion
open NativePositiveWeights NativePhysicalWeakAction

namespace P053.GlobalI13Signed

section Dual
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The exact inverse pullback of a real linear isometry is an isometry on
strong duals. It requires no multiplication estimate. -/
def dualTransport (e : X ≃ₗᵢ[ℝ] Y) : StrongDual ℝ X ≃ₗᵢ[ℝ] StrongDual ℝ Y :=
  { (P053.SequenceMaps.dualPullback e.symm.toContinuousLinearEquiv).toLinearEquiv with
    norm_map' := by
      intro T
      let D := P053.SequenceMaps.dualPullback e.symm.toContinuousLinearEquiv T
      change ‖D‖ = ‖T‖
      apply le_antisymm
      · apply ContinuousLinearMap.opNorm_le_bound D (norm_nonneg T)
        intro y
        change ‖T (e.symm y)‖ ≤ ‖T‖ * ‖y‖
        exact (T.le_opNorm (e.symm y)).trans_eq
          (congrArg (fun t : ℝ => ‖T‖ * t) (e.symm.norm_map y))
      · apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg D)
        intro x
        have h := D.le_opNorm (e x)
        change ‖T (e.symm (e x))‖ ≤ ‖D‖ * ‖e x‖ at h
        simpa only [e.symm_apply_apply, e.norm_map] using h }

@[simp] theorem dualTransport_apply (e : X ≃ₗᵢ[ℝ] Y)
    (T : StrongDual ℝ X) (y : Y) : dualTransport e T y = T (e.symm y) := rfl

@[simp] theorem dualTransport_original_evaluation (e : X ≃ₗᵢ[ℝ] Y)
    (T : StrongDual ℝ X) (x : X) : dualTransport e T (e x) = T x := by
  rw [dualTransport_apply,e.symm_apply_apply]
end Dual

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Source
variable (R1 : NativeOrderedTensorData A V B 1)
local notation "SC" => ActualNativeCores.Source A V B R1
local notation "FS" => fun m => globalFiniteJetPreInner (R := R1) L C g hC hΓ hCov m μ
local notation "downS" => fun m => I13OriginalGlobalPairing.globalOrderMap L C g hC hΓ hCov μ R1 0 m (Nat.zero_le m)
local notation "Positive" => I13OriginalGlobalTransport.SourceWeightedSpace L C g hC hΓ hCov μ R1
local notation "U" => I13OriginalGlobalTransport.sourceTransport L C g hC hΓ hCov μ R1
local notation "W" => coreEquiv R1.toNativeLinearTransport

/-- The original positive global I13 space and its reciprocal positive dual. -/
abbrev SourceCarrier (w : BaseWeight A) : ℤ → Type _
  | .ofNat m => Positive w m
  | .negSucc m => StrongDual ℝ (Positive (reciprocal w) (m+1))

instance sourceCarrierNormedAddCommGroup (w : BaseWeight A) (s : ℤ) :
    NormedAddCommGroup (SourceCarrier L C g hC hΓ hCov μ R1 w s) := by
  cases s <;> dsimp [SourceCarrier] <;> infer_instance

instance sourceCarrierNormedSpace (w : BaseWeight A) (s : ℤ) :
    NormedSpace ℝ (SourceCarrier L C g hC hΓ hCov μ R1 w s) := by
  cases s <;> dsimp [SourceCarrier] <;> infer_instance

instance sourceCarrierComplete (w : BaseWeight A) (s : ℤ) :
    CompleteSpace (SourceCarrier L C g hC hΓ hCov μ R1 w s) := by
  cases s <;> dsimp [SourceCarrier] <;> infer_instance

def sourceUnitary (w : BaseWeight A) (s : ℤ) :
    P053.PhysicalSigned.Carrier FS s ≃ₗᵢ[ℝ] SourceCarrier L C g hC hΓ hCov μ R1 w s := by
  cases s with
  | ofNat m => exact U w m
  | negSucc m => exact dualTransport (U (reciprocal w) (m+1))

/-- A native physical test φ in the reciprocal positive carrier has
coefficient insertion wφ, and hence original physical realization φ. -/
def sourceReciprocalTest (w : BaseWeight A) (m : ℕ) (φ : SC) :
    Positive (reciprocal w) (m+1) :=
  U (reciprocal w) (m+1) (coreInsertion (FS (m+1)) (W w φ))

def sourceDistribution (w : BaseWeight A) :
    (s : ℤ) → SourceCarrier L C g hC hΓ hCov μ R1 w s → SC → ℝ
  | .ofNat _, u, φ => u.val.2.val φ
  | .negSucc m, u, φ => u (sourceReciprocalTest L C g hC hΓ hCov μ R1 w m φ)

theorem source_unitary_distribution (w : BaseWeight A) (s : ℤ)
    (u : P053.PhysicalSigned.Carrier FS s) (φ : SC) :
    sourceDistribution L C g hC hΓ hCov μ R1 w s
      (sourceUnitary L C g hC hΓ hCov μ R1 w s u) φ =
    P053.PhysicalSigned.distribution FS downS s u (W w φ) := by
  cases s with
  | ofNat m => rfl
  | negSucc m =>
      exact dualTransport_original_evaluation (U (reciprocal w) (m+1)) u
        (coreInsertion (FS (m+1)) (W w φ))

theorem source_reciprocal_test_physical (w : BaseWeight A) (m : ℕ) (φ ψ : SC) :
    (sourceReciprocalTest L C g hC hΓ hCov μ R1 w m φ).val.2.val ψ =
      (FS 0).inner φ ψ := by
  change P053.PhysicalSigned.distribution FS downS (m+1 : ℕ)
    (coreInsertion (FS (m+1)) (W w φ)) ((W w).symm ψ) = _
  rw [P053.PhysicalSigned.positive_core_distribution FS downS
    (by intro k a; exact I13OriginalGlobalPairing.globalOrderMap_core L C g hC hΓ hCov μ R1 0 k (Nat.zero_le k) a)]
  rw [I13OriginalGlobalPairing.global_zero_pairing_weight_transfer L C g hC hΓ hCov μ R1 w,
    (W w).apply_symm_apply]

theorem source_positive_is_original (w : BaseWeight A) (m : ℕ)
    (u : completedCore (FS m)) :
    sourceUnitary L C g hC hΓ hCov μ R1 w (m : ℤ) u = U w m u := rfl

theorem source_negative_is_reciprocal_dual (w : BaseWeight A) (m : ℕ)
    (u : StrongDual ℝ (completedCore (FS (m+1))))
    (p : Positive (reciprocal w) (m+1)) :
    sourceUnitary L C g hC hΓ hCov μ R1 w (.negSucc m) u p = u p.val.1 := rfl
end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "TC" => ActualNativeCores.Target A V B Ra H R0
local notation "FT" => fun m => globalExteriorFiniteJetPreInner L C g hC hΓ hCov m μ R0 Ra R2 H
local notation "downT" => fun m => I13OriginalGlobalPairing.globalTargetOrderMap L C g hC hΓ hCov μ R0 Ra R2 H 0 m (Nat.zero_le m)
local notation "Positive" => I13OriginalGlobalTransport.TargetWeightedSpace L C g hC hΓ hCov μ R0 Ra R2 H
local notation "U" => I13OriginalGlobalTransport.targetTransport L C g hC hΓ hCov μ R0 Ra R2 H
local notation "W" => targetEquiv R0 Ra H

/-- The scalar-plus-genuine-exterior target uses the original half-ordered
two-form norm, at every integer order. -/
abbrev TargetCarrier (w : BaseWeight A) : ℤ → Type _
  | .ofNat m => Positive w m
  | .negSucc m => StrongDual ℝ (Positive (reciprocal w) (m+1))

instance targetCarrierNormedAddCommGroup (w : BaseWeight A) (s : ℤ) :
    NormedAddCommGroup (TargetCarrier L C g hC hΓ hCov μ R0 Ra R2 H w s) := by
  cases s <;> dsimp [TargetCarrier] <;> infer_instance

instance targetCarrierNormedSpace (w : BaseWeight A) (s : ℤ) :
    NormedSpace ℝ (TargetCarrier L C g hC hΓ hCov μ R0 Ra R2 H w s) := by
  cases s <;> dsimp [TargetCarrier] <;> infer_instance

instance targetCarrierComplete (w : BaseWeight A) (s : ℤ) :
    CompleteSpace (TargetCarrier L C g hC hΓ hCov μ R0 Ra R2 H w s) := by
  cases s <;> dsimp [TargetCarrier] <;> infer_instance

def targetUnitary (w : BaseWeight A) (s : ℤ) :
    P053.PhysicalSigned.Carrier FT s ≃ₗᵢ[ℝ] TargetCarrier L C g hC hΓ hCov μ R0 Ra R2 H w s := by
  cases s with
  | ofNat m => exact U w m
  | negSucc m => exact dualTransport (U (reciprocal w) (m+1))

def targetReciprocalTest (w : BaseWeight A) (m : ℕ) (φ : TC) :
    Positive (reciprocal w) (m+1) :=
  U (reciprocal w) (m+1) (coreInsertion (FT (m+1)) (W w φ))

def targetDistribution (w : BaseWeight A) :
    (s : ℤ) → TargetCarrier L C g hC hΓ hCov μ R0 Ra R2 H w s → TC → ℝ
  | .ofNat _, u, φ => u.val.2.val φ
  | .negSucc m, u, φ => u (targetReciprocalTest L C g hC hΓ hCov μ R0 Ra R2 H w m φ)

theorem target_unitary_distribution (w : BaseWeight A) (s : ℤ)
    (u : P053.PhysicalSigned.Carrier FT s) (φ : TC) :
    targetDistribution L C g hC hΓ hCov μ R0 Ra R2 H w s
      (targetUnitary L C g hC hΓ hCov μ R0 Ra R2 H w s u) φ =
    P053.PhysicalSigned.distribution FT downT s u (W w φ) := by
  cases s with
  | ofNat m => rfl
  | negSucc m =>
      exact dualTransport_original_evaluation (U (reciprocal w) (m+1)) u
        (coreInsertion (FT (m+1)) (W w φ))

theorem target_reciprocal_test_physical (w : BaseWeight A) (m : ℕ) (φ ψ : TC) :
    (targetReciprocalTest L C g hC hΓ hCov μ R0 Ra R2 H w m φ).val.2.val ψ =
      (FT 0).inner φ ψ := by
  change P053.PhysicalSigned.distribution FT downT (m+1 : ℕ)
    (coreInsertion (FT (m+1)) (W w φ)) ((W w).symm ψ) = _
  rw [P053.PhysicalSigned.positive_core_distribution FT downT
    (by intro k a; exact I13OriginalGlobalPairing.globalTargetOrderMap_core L C g hC hΓ hCov μ R0 Ra R2 H 0 k (Nat.zero_le k) a)]
  rw [I13OriginalGlobalTransport.global_genuine_pairing_weight_transfer L C g hC hΓ hCov μ R0 Ra R2 H w,
    (W w).apply_symm_apply]

theorem target_positive_is_original (w : BaseWeight A) (m : ℕ)
    (u : completedCore (FT m)) :
    targetUnitary L C g hC hΓ hCov μ R0 Ra R2 H w (m : ℤ) u = U w m u := rfl

theorem target_negative_is_reciprocal_dual (w : BaseWeight A) (m : ℕ)
    (u : StrongDual ℝ (completedCore (FT (m+1))))
    (p : Positive (reciprocal w) (m+1)) :
    targetUnitary L C g hC hΓ hCov μ R0 Ra R2 H w (.negSucc m) u p = u p.val.1 := rfl
end Target

section Gain
variable (R1 : NativeOrderedTensorData A V B 1)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "SC" => ActualNativeCores.Source A V B R1
local notation "TC" => ActualNativeCores.Target A V B Ra H R0
local notation "FS" => fun m => globalFiniteJetPreInner (R := R1) L C g hC hΓ hCov m μ
local notation "FT" => fun m => globalExteriorFiniteJetPreInner L C g hC hΓ hCov m μ R0 Ra R2 H
local notation "downS" => fun m => I13OriginalGlobalPairing.globalOrderMap L C g hC hΓ hCov μ R1 0 m (Nat.zero_le m)
local notation "downT" => fun m => I13OriginalGlobalPairing.globalTargetOrderMap L C g hC hΓ hCov μ R0 Ra R2 H 0 m (Nat.zero_le m)
local notation "US" => sourceUnitary L C g hC hΓ hCov μ R1
local notation "UT" => targetUnitary L C g hC hΓ hCov μ R0 Ra R2 H
local notation "DS" => sourceDistribution L C g hC hΓ hCov μ R1
local notation "DT" => targetDistribution L C g hC hΓ hCov μ R0 Ra R2 H
local notation "WS" => coreEquiv R1.toNativeLinearTransport
local notation "WT" => targetEquiv R0 Ra H

/-- Transfer a proved same-distribution gain to the literal original whole
I13 spaces, including negative-to-zero order and its exact weighted norms. -/
theorem original_gain_transport (w : BaseWeight A) (s : ℤ)
    (u : P053.PhysicalSigned.Carrier FS s) (Pu : P053.PhysicalSigned.Carrier FT s)
    (v : P053.PhysicalSigned.Carrier FS (s+1)) (K : ℝ)
    (hvalue : ∀ φ, P053.PhysicalSigned.distribution FS downS (s+1) v φ =
      P053.PhysicalSigned.distribution FS downS s u φ)
    (hbound : ‖v‖ ≤ K * (‖Pu‖ + ‖u‖)) :
    DS w (s+1) (US w (s+1) v) = DS w s (US w s u) ∧
      ‖US w (s+1) v‖ ≤ K * (‖UT w s Pu‖ + ‖US w s u‖) := by
  constructor
  · funext φ
    rw [source_unitary_distribution,source_unitary_distribution]
    exact hvalue (WS w φ)
  · simpa only [(US w (s+1)).norm_map,(UT w s).norm_map,(US w s).norm_map] using hbound

/-- The physical graph uses the unchanged P†. The coefficient adjoint is
exactly w P† w⁻¹, on the same original source and genuine target cores. -/
theorem original_graph_transport_iff (w : BaseWeight A) (Pdag : TC →ₗ[ℝ] SC) (s : ℤ)
    (u : P053.PhysicalSigned.Carrier FS s) (Pu : P053.PhysicalSigned.Carrier FT s) :
    (∀ φ : TC, P053.PhysicalSigned.distribution FS downS s u
      (WS w (Pdag ((WT w).symm φ))) = P053.PhysicalSigned.distribution FT downT s Pu φ) ↔
    (∀ φ : TC, DS w s (US w s u) (Pdag φ) = DT w s (UT w s Pu) φ) := by
  constructor
  · intro h φ
    rw [source_unitary_distribution,target_unitary_distribution]
    simpa only [(WT w).symm_apply_apply] using h (WT w φ)
  · intro h φ
    have hp := h ((WT w).symm φ)
    rw [source_unitary_distribution,target_unitary_distribution,(WT w).apply_symm_apply] at hp
    exact hp
end Gain

#print axioms dualTransport
#print axioms source_unitary_distribution
#print axioms target_unitary_distribution
#print axioms source_reciprocal_test_physical
#print axioms target_reciprocal_test_physical
#print axioms original_gain_transport
#print axioms original_graph_transport_iff
end P053.GlobalI13Signed
