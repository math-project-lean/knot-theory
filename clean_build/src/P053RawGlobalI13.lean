import P053RawStageDistribution
import P053CompletionGraphTransport

/-! The raw original I13 coefficient, order-zero physical distribution
and weighted graph transport are constructed from the same global finite
jet forms. Completeness of overlaps is sufficient; no orientation, norm
bound or realization is supplied as a new assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePhysicalWeakAction NativeCompactTestStages NativePositiveWeights
open NativeSobolevInclusions I13OriginalWeightedTransport

namespace P053.RawGlobalI13
open RawStageDistribution
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (L : P053.RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Ordered
variable {q : ℕ} (R : NativeOrderedTensorData A V B q) (r : ℝ≥0∞)
local notation "Form" => orderedForm L C g hA hΓ hCov μ R r

theorem ordered_order_mono (lo hi : ℕ) (hle : lo ≤ hi)
    (a : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport) :
    (Form lo).inner a a ≤ (Form hi).inner a a := by
  change r.toReal * (∫ p, RawAtlasScalarDescent.globalJetPairingField L C g hA hΓ hCov lo μ a a p ∂μ) ≤
    r.toReal * (∫ p, RawAtlasScalarDescent.globalJetPairingField L C g hA hΓ hCov hi μ a a p ∂μ)
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply integral_mono
    (RawAtlasScalarDescent.globalJetPairingField_spec L C g hA hΓ hCov lo μ a a).2.2.1
    (RawAtlasScalarDescent.globalJetPairingField_spec L C g hA hΓ hCov hi μ a a).2.2.1
  intro p
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  rw [RawAtlasScalarDescent.globalJetPairingField_read L C g hA hΓ hCov lo μ a a i z hz,
    RawAtlasScalarDescent.globalJetPairingField_read L C g hA hΓ hCov hi μ a a i z hz,
    nativeJetPairing_self_eq_energy C g a lo i z hz,nativeJetPairing_self_eq_energy C g a hi i z hz]
  exact nativeJetEnergy_order_mono C g a lo hi hle i z

def orderedOrderMap (lo hi : ℕ) (hle : lo ≤ hi) :
    completedCore (Form hi) →L[ℝ] completedCore (Form lo) :=
  completionOrderMap _ _ (ordered_order_mono L C g hA hΓ hCov μ R r lo hi hle)

theorem orderedOrderMap_core (lo hi : ℕ) (hle : lo ≤ hi)
    (a : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport) :
    orderedOrderMap L C g hA hΓ hCov μ R r lo hi hle (coreInsertion (Form hi) a) =
      coreInsertion (Form lo) a := completionOrderMap_core _ _ _ a

theorem orderedOrderMap_contraction (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (Form hi)) :
    ‖orderedOrderMap L C g hA hΓ hCov μ R r lo hi hle u‖ ≤ ‖u‖ :=
  completionOrderMap_contraction _ _ _ u
end Ordered

section Source
variable (R1 : NativeOrderedTensorData A V B 1) (r : ℝ≥0∞) (w : BaseWeight A)
local notation "Form" => orderedForm L C g hA hΓ hCov μ R1 r

def sourceRealization (m : ℕ) (u : completedCore (Form m)) : SourceNativeDistributions R1 :=
  weightedSourceDistribution L C g hA hΓ hCov μ R1 r w
    (orderedOrderMap L C g hA hΓ hCov μ R1 r 0 m (Nat.zero_le m) u)

theorem sourceRealization_core (m : ℕ) (a t : ActualNativeCores.Source A V B R1) :
    (sourceRealization L C g hA hΓ hCov μ R1 r w m (coreInsertion (Form m) a)).val t =
      (Form 0).inner a (coreEquiv R1.toNativeLinearTransport w t) := by
  change inner ℝ
    (orderedOrderMap L C g hA hΓ hCov μ R1 r 0 m (Nat.zero_le m) (coreInsertion (Form m) a))
    (coreInsertion (Form 0) (coreEquiv R1.toNativeLinearTransport w t)) = _
  rw [orderedOrderMap_core,coreInsertion_inner]

abbrev SourceWeighted (m : ℕ) := PairedGraph (sourceRealization L C g hA hΓ hCov μ R1 r w m)

def sourceTransport (m : ℕ) : completedCore (Form m) ≃ₗᵢ[ℝ]
    SourceWeighted L C g hA hΓ hCov μ R1 r w m :=
  graphTransport (sourceRealization L C g hA hΓ hCov μ R1 r w m)

theorem sourceTransport_norm (m : ℕ) (u : completedCore (Form m)) :
    ‖sourceTransport L C g hA hΓ hCov μ R1 r w m u‖ = ‖u‖ := rfl
end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (r : ℝ≥0∞)
local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance tBase : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance
local notation "Form" => targetForm L C g hA hΓ hCov μ R0 Ra R2 H r

theorem target_order_mono (lo hi : ℕ) (hle : lo ≤ hi)
    (a : ActualNativeCores.Target A V B Ra H R0) :
    (Form lo).inner a a ≤ (Form hi).inner a a := by
  apply genuineProductPreInner_order_mono
  · exact ordered_order_mono L C g hA hΓ hCov μ R0 r lo hi hle
  · intro t
    exact ordered_order_mono L C g hA hΓ hCov μ R2 r lo hi hle _

def targetOrderMap (lo hi : ℕ) (hle : lo ≤ hi) :
    completedCore (Form hi) →L[ℝ] completedCore (Form lo) :=
  completionOrderMap _ _ (target_order_mono L C g hA hΓ hCov μ R0 Ra R2 H r lo hi hle)

theorem targetOrderMap_core (lo hi : ℕ) (hle : lo ≤ hi)
    (a : ActualNativeCores.Target A V B Ra H R0) :
    targetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H r lo hi hle (coreInsertion (Form hi) a) =
      coreInsertion (Form lo) a := completionOrderMap_core _ _ _ a

def targetRealization (w : BaseWeight A) (m : ℕ) (u : completedCore (Form m)) :
    TargetNativeDistributions R0 Ra R2 H :=
  weightedTargetDistribution L C g hA hΓ hCov μ R0 Ra R2 H r w
    (targetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H r 0 m (Nat.zero_le m) u)

theorem targetRealization_core (w : BaseWeight A) (m : ℕ)
    (a t : ActualNativeCores.Target A V B Ra H R0) :
    (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H r w m (coreInsertion (Form m) a)).val t =
      (Form 0).inner a (targetEquiv R0 Ra H w t) := by
  change inner ℝ
    (targetOrderMap L C g hA hΓ hCov μ R0 Ra R2 H r 0 m (Nat.zero_le m) (coreInsertion (Form m) a))
    (coreInsertion (Form 0) (targetEquiv R0 Ra H w t)) = _
  rw [targetOrderMap_core,coreInsertion_inner]

abbrev TargetWeighted (w : BaseWeight A) (m : ℕ) :=
  PairedGraph (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H r w m)

def targetTransport (w : BaseWeight A) (m : ℕ) : completedCore (Form m) ≃ₗᵢ[ℝ]
    TargetWeighted L C g hA hΓ hCov μ R0 Ra R2 H r w m :=
  graphTransport (targetRealization L C g hA hΓ hCov μ R0 Ra R2 H r w m)
end Target

#print axioms orderedOrderMap_core
#print axioms sourceRealization_core
#print axioms sourceTransport
#print axioms targetRealization_core
#print axioms targetTransport
end P053.RawGlobalI13
