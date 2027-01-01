import I13OriginalPhysicalPairing
import Mathlib.Algebra.Module.TransferInstance

/-! Real-linear isometric transport of the literal original I03 coefficient
space onto its graph of global native distributions. The graph norm is the
coefficient norm. Its distribution coordinate is computed by the existing
E02 realization and the existing actual distribution multiplier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalWeightedTransport
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages NativeHigherWeakAction

section GraphStructure
variable {X Y : Type*} (F : X → Y)

instance graphAddCommGroup [AddCommGroup X] : AddCommGroup (PairedGraph F) :=
  (pairedTransport F).symm.addCommGroup

def graphFirstAddEquiv [AddCommGroup X] : PairedGraph F ≃+ X :=
  (pairedTransport F).symm.addEquiv

instance graphModule [AddCommGroup X] [Module ℝ X] : Module ℝ (PairedGraph F) :=
  (graphFirstAddEquiv F).module ℝ

def graphFirstLinearEquiv [AddCommGroup X] [Module ℝ X] : PairedGraph F ≃ₗ[ℝ] X :=
  (graphFirstAddEquiv F).linearEquiv ℝ

instance graphNormedAddCommGroup [NormedAddCommGroup X] : NormedAddCommGroup (PairedGraph F) :=
  NormedAddCommGroup.induced _ _ (graphFirstAddEquiv F) (graphFirstAddEquiv F).injective

instance graphNormedSpace [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (PairedGraph F) :=
  NormedSpace.induced ℝ _ _ (graphFirstLinearEquiv F)

/-- The coefficient is the inverse coordinate. The physical distribution
coordinate is retained verbatim in the graph, and receives no norm of its own. -/
def graphTransport [NormedAddCommGroup X] [NormedSpace ℝ X] : X ≃ₗᵢ[ℝ] PairedGraph F where
  __ := (graphFirstLinearEquiv F).symm
  norm_map' _ := rfl

theorem graphTransport_first [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) :
    (graphTransport F u).val.1 = u := rfl

theorem graphTransport_second [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) :
    (graphTransport F u).val.2 = F u := rfl

theorem graphTransport_inverse [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PairedGraph F) :
    (graphTransport F).symm p = p.val.1 := rfl

theorem graphTransport_left_inverse [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) :
    (graphTransport F).symm (graphTransport F u) = u :=
  (graphTransport F).symm_apply_apply u

theorem graphTransport_right_inverse [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PairedGraph F) :
    graphTransport F ((graphTransport F).symm p) = p :=
  (graphTransport F).apply_symm_apply p

theorem graphTransport_norm [NormedAddCommGroup X] [NormedSpace ℝ X] (u : X) :
    ‖graphTransport F u‖ = ‖u‖ := rfl

end GraphStructure

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀ a, IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a x, 0 ≤ cutoff a x)
  (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
variable (L : NativeAtlasLaws A)

section Source
variable (R1 : NativeOrderedTensorData A V B 1) (w : BaseWeight A) (m : ℕ)
local notation "HM" => nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "F" => conditionalSourcePhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 w m
local notation "J" => sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1
local notation "down" => nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 0 m (Nat.zero_le m)

abbrev SourceWeightedSpace := PairedGraph F

def sourceTransport : HM ≃ₗᵢ[ℝ] SourceWeightedSpace C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R1 w m := graphTransport F

local notation "U" => sourceTransport C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 w m

theorem source_first (u : HM) : (U u).val.1 = u := rfl
theorem source_second (u : HM) : (U u).val.2 = sourceDistEquiv R1 w (J (down u)) := rfl
theorem source_norm (u : HM) : ‖U u‖ = ‖u‖ := rfl
theorem source_inverse (p : SourceWeightedSpace C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R1 w m) : (U).symm p = p.val.1 := rfl
theorem source_reciprocal (u : HM) :
    (sourceDistEquiv R1 w).symm (U u).val.2 = J (down u) :=
  conditionalSourceGraphReadback C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 w m u

theorem source_native_test_readback (u : HM) (i : A.Chart) (K : Set A.Model)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    (U u).val.2.val s.val = sourceHigherWeakStageAction C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden R1 m i K (u)
      (chartWeightMap R1.toNativeLinearTransport w i K s) := rfl

theorem source_stage_continuous (u : HM) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((U u).val.2.val.comp (nativeChartStage R1.toNativeLinearTransport i K).subtype) :=
  ((U u).val.2).property i K hK hU

theorem source_second_add_test (u v : HM) (t : ActualNativeCores.Source A V B R1) :
    (U (u+v)).val.2.val t = (U u).val.2.val t + (U v).val.2.val t := by
  change inner ℝ (down (u+v)) _ = inner ℝ (down u) _ + inner ℝ (down v) _
  rw [map_add, inner_add_left]

theorem source_second_smul_test (c : ℝ) (u : HM) (t : ActualNativeCores.Source A V B R1) :
    (U (c • u)).val.2.val t = c * (U u).val.2.val t := by
  change inner ℝ (down (c • u)) _ = c * inner ℝ (down u) _
  simp only [map_smul, RingHom.id_apply]
  exact real_inner_smul_left _ _ _

/-- Actual original I03 insertion, followed by transport, is the physical
distribution of the same globally compact supported core multiplied by w. -/
theorem source_core_application (s : ActualNativeCores.Source A V B R1) :
    (U (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s)).val.2 =
    J (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (coreEquiv R1.toNativeLinearTransport w s)) :=
  I13OriginalPhysicalPairing.source_distribution_core_weight C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R1 w m s

end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (w : BaseWeight A) (m : ℕ)
local notation "HM" => genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "F" => conditionalTargetPhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m
local notation "J" => targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H
local notation "down" => genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m (Nat.zero_le m)

abbrev TargetWeightedSpace := PairedGraph F

def targetTransport : HM ≃ₗᵢ[ℝ] TargetWeightedSpace C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m := graphTransport F

local notation "U" => targetTransport C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m

theorem target_first (u : HM) : (U u).val.1 = u := rfl
theorem target_second (u : HM) : (U u).val.2 = targetDistEquiv R0 Ra R2 H w (J (down u)) := rfl
theorem target_norm (u : HM) : ‖U u‖ = ‖u‖ := rfl
theorem target_inverse (p : TargetWeightedSpace C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m) : (U).symm p = p.val.1 := rfl
theorem target_reciprocal (u : HM) :
    (targetDistEquiv R0 Ra R2 H w).symm (U u).val.2 = J (down u) :=
  conditionalTargetGraphReadback C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m u

theorem target_stage_continuous (u : HM) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((U u).val.2.val.comp (targetStageInsertion R0 Ra H i K)) :=
  ((U u).val.2).property i K hK hU

theorem target_second_add_test (u v : HM) (t : ActualNativeCores.Target A V B Ra H R0) :
    (U (u+v)).val.2.val t = (U u).val.2.val t + (U v).val.2.val t := by
  change inner ℝ (down (u+v)) _ = inner ℝ (down u) _ + inner ℝ (down v) _
  rw [map_add, inner_add_left]

theorem target_second_smul_test (c : ℝ) (u : HM) (t : ActualNativeCores.Target A V B Ra H R0) :
    (U (c • u)).val.2.val t = c * (U u).val.2.val t := by
  change inner ℝ (down (c • u)) _ = c * inner ℝ (down u) _
  simp only [map_smul, RingHom.id_apply]
  exact real_inner_smul_left _ _ _

theorem target_core_application (s : ActualNativeCores.Target A V B Ra H R0) :
    (U (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s)).val.2 =
    J (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (targetEquiv R0 Ra H w s)) :=
  I13OriginalPhysicalPairing.target_distribution_core_weight C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m s

end Target

end I13OriginalWeightedTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
