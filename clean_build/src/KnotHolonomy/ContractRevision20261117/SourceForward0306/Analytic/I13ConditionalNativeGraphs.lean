import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13PhysicalDistributionEquivalences
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02ContinuousEmbeddingConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02DeckAndLimitReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePositiveWeights
open NativePhysicalWeakAction
open NativeCompactTestStages
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀a,IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀a,Continuous (cutoff a)) (hcompact : ∀a,HasCompactSupport (cutoff a))
  (hsub : ∀a,tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀a,ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀a x,0 ≤ cutoff a x) (hden : ∀a,∀x ∈ A.domain (chart a),0 ≤ density a x)
variable (L : NativeAtlasLaws A) (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
variable (R1 : NativeOrderedTensorData A V B 1) (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

open NativeHigherWeakAction NativeSobolevInclusions
def PairedGraph {X Y : Type*} (F : X → Y) := {p : X × Y // p.2 = F p.1}
def pairedTransport {X Y : Type*} (F : X → Y) : X ≃ PairedGraph F where
  toFun u := ⟨(u,F u),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
instance {X Y : Type*} [Norm X] (F : X → Y) : Norm (PairedGraph F) := ⟨fun p => ‖p.val.1‖⟩

section
variable (w : BaseWeight A) (m : ℕ)
local notation "HM" => nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "embed" => sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1
local notation "down" => nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 0 m (Nat.zero_le m)
local notation "W" => sourceDistEquiv R1 w
def conditionalSourcePhysical (u : HM) := W (embed (down u))
local notation "F" => conditionalSourcePhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R1 w m
theorem conditionalSourceGraphReadback (u : HM) : (W).symm (pairedTransport F u).val.2 = embed (down u) := (W).symm_apply_apply _
theorem conditionalSourceGraphNorm (u : HM) : ‖pairedTransport F u‖ = ‖u‖ := rfl
#print axioms conditionalSourceGraphReadback
end

section
variable (w : BaseWeight A) (m : ℕ)
local notation "HM" => genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "embed" => targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H
local notation "down" => genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m (Nat.zero_le m)
local notation "W" => targetDistEquiv R0 Ra R2 H w
def conditionalTargetPhysical (u : HM) := W (embed (down u))
local notation "F" => conditionalTargetPhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m
theorem conditionalTargetGraphReadback (u : HM) : (W).symm (pairedTransport F u).val.2 = embed (down u) := (W).symm_apply_apply _
theorem conditionalTargetGraphNorm (u : HM) : ‖pairedTransport F u‖ = ‖u‖ := rfl
#print axioms conditionalTargetGraphReadback
end
end NativePositiveWeights
end KnotHolonomy.ContractRevision20261117.SourceForward0306
