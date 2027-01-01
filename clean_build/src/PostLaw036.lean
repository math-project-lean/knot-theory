import ChartVolume036
import ActualRead036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P038NativePacket GG29Construction P053.DeckConnection

def arrowUnique {M : Type*} [TopologicalSpace M] (At : NativeAtlasData M) : Prop :=
  ∀ {i j : At.Chart} (a b : P038NativePacket.Arrow At i j), ∀ x ∈ a.dom,
    x ∈ b.dom → a.map =ᶠ[𝓝 x] b.map → a.val = b.val

theorem arrowUnique.germ {M : Type*} [TopologicalSpace M] {At : NativeAtlasData M}
    (h : arrowUnique At) (F : At.Chart → Type*) [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] (R : NativeLinearTransport At F) : GermLocal At F R := by
  intro i j a b x hx hy he
  have hab := h a b x hx hy he
  have h' : a = b := by
    cases a; cases b
    cases hab; rfl
  rw [h']

def capLaws : Prop :=
  positiveStar D ∧ chartVolume D ∧ DeckLocal D.atlas ∧ arrowUnique D.atlas ∧
  (∀ j, D.ordered j = orderedData D.atlas D.colour D.adjoint j) ∧
  D.alternating2 = alternatingData D.atlas D.colour D.adjoint 2 ∧
  D.connection = actualConnection D.atlas D.colour D.metric (fun _ _ => 0)

variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
open NativeCompactTestStages
local notation "F1" => (fun j => NativeOrdered D.atlas.dimension 1 (D.colour j))
local notation "R1" => (D.ordered 1).toNativeLinearTransport

include B in
theorem cap_post (h : capLaws D) (i : D.atlas.Chart) (K : Set E) (hc : IsCompact K)
    (hu : K ⊆ U i) (hk : ∀ k, D.atlas.deck i k '' K = K)
    (f : E → S₁ i) (hf : ContDiff ℝ ∞ f) (h0 : ∀ z ∉ K, f z = 0) :
    ∃ s : D.SourceCore, s.val i = P038NativePacket.average D.atlas (F1) (R1) i f ∧
      ∀ j z, z ∈ U j → D.atlas.projection j z ∉ D.atlas.projection i '' K → s.val j z = 0 := by
  have ho : ∀ a, ContDiffOn ℝ ∞ ((R1).overlap a) (D.atlas.arrowDomain a) := by
    rw [h.2.2.2.2.1 1]
    exact ordered_overlap_smooth D.atlas D.colour D.adjoint 1
  have hg : GermLocal D.atlas (F1) (R1) := arrowUnique.germ (At := D.atlas) h.2.2.2.1 (F1) (R1)
  have ht : TransportLaws D.atlas D.atlasLaws (F1) (R1) := by
    rw [h.2.2.2.2.1 1]
    exact orderedLaws D.atlas D.atlasLaws D.colour D.adjoint B 1
  obtain ⟨s,hs⟩ := Knot036.Trivial.post_stage D.atlasLaws (F1) (R1) ht hg h.2.2.1 ho
    i K hc hu hk f hf h0
  exact ⟨s.val,hs,s.property.2⟩

#print axioms arrowUnique
#print axioms arrowUnique.germ
#print axioms capLaws
#print axioms cap_post
end Knot036.Tail
end
