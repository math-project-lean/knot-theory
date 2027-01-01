import WatchedCore036
import PostLaw036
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
local notation "m" => D.atlas.dimension
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : BaseWeight D.atlas) (i : D.atlas.Chart)
local notation "wt" z:arg => w.val (D.atlas.projection i z)

open NativeCompactCore P038NativePacket GG29Construction
def matchesOne (a : ∀ j : D.atlas.Chart, E → S₁ j) : Prop :=
  Smooth D.atlas (fun j => S₁ j) a ∧
  Compatible D.atlas (fun j => S₁ j) (D.ordered 1).toNativeLinearTransport a

def scalarForm (b : ∀ j : D.atlas.Chart, E → T₂ j)
    (j : D.atlas.Chart) (z : E) :=
  (continuousMultilinearCurryFin0 ℝ E (D.colour j)).symm (b j z).1

def matchesTwo (b : ∀ j : D.atlas.Chart, E → T₂ j) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (b j) (U j)) ∧
  Compatible D.atlas (fun j => NativeOrdered m 0 (D.colour j)) (D.ordered 0).toNativeLinearTransport
    (scalarForm D b) ∧
  Compatible D.atlas (fun j => NativeAlternating m 2 (D.colour j)) D.alternating2.toNativeLinearTransport
    (fun j z => (b j z).2) ∧
  ∀ j z, z ∈ U j → D.hodge.star j z (b j z).2 = (b j z).2

include B in
theorem coherent_ordered (h : capLaws D) (q : ℕ)
    (s : ℕ → Core D.atlas (fun j => NativeOrdered m q (D.colour j)) (D.ordered q).toNativeLinearTransport)
    (a : ∀ j : D.atlas.Chart, E → NativeOrdered m q (D.colour j))
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) (U j))
    (hw : ∀ j, watched (U j) (fun k => (s k).val j) (a j)) :
    Compatible D.atlas (fun j => NativeOrdered m q (D.colour j)) (D.ordered q).toNativeLinearTransport a := by
  apply watched_compatible D.atlas D.atlasLaws _ _ _ _ s a ha hw
  · rw [h.2.2.2.2.1 q]
    exact orderedLaws D.atlas D.atlasLaws D.colour D.adjoint B q
  · rw [h.2.2.2.2.1 q]
    exact ordered_overlap_smooth D.atlas D.colour D.adjoint q

include B in
theorem coherent_target (h : capLaws D) (s : ℕ → D.TargetCore)
    (b : ∀ j : D.atlas.Chart, E → T₂ j) (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (U j))
    (hw : ∀ j, watched (U j) (fun k z => Knot036.Cutoff.observe D j z (s k)) (b j)) :
    matchesTwo D b := by
  refine ⟨hb,?_,?_,?_⟩
  · apply coherent_ordered D B h 0 (fun k => (s k).1) (scalarForm D b)
    · intro j
      exact (continuousMultilinearCurryFin0 ℝ E (D.colour j)).symm.contDiff.comp_contDiffOn (hb j).fst
    intro j
    apply watch_change (hw j) (D.atlas.domain_open j)
    intro z hz k hk
    have hl := (continuousMultilinearCurryFin0 ℝ E (D.colour j)).symm.continuous.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hk)
    refine hl.congr (fun n => ?_)
    change (continuousMultilinearCurryFin0 ℝ E (D.colour j)).symm
      ((s (k n)).1.val j z Fin.elim0) = (s (k n)).1.val j z
    apply ContinuousMultilinearMap.ext
    intro p
    rw [continuousMultilinearCurryFin0_symm_apply_apply]
    exact congrArg (fun q => (s (k n)).1.val j z q) (Subsingleton.elim _ _)
  · have hl : TransportLaws D.atlas D.atlasLaws
        (fun j => NativeAlternating m 2 (D.colour j)) D.alternating2.toNativeLinearTransport := by
      rw [h.2.2.2.2.2.1]
      exact alternatingLaws D.atlas D.atlasLaws D.colour D.adjoint B 2
    apply watched_compatible D.atlas D.atlasLaws _ _ hl _ (fun k => (s k).2.val)
      (fun j z => (b j z).2) (fun j => (hb j).snd)
    · intro j
      apply watch_change (hw j) (D.atlas.domain_open j)
      exact fun z _ k hk => (continuous_snd.continuousAt.tendsto.comp hk)
    · rw [h.2.2.2.2.2.1]
      exact alternating_two_overlap_smooth D.atlas D.colour D.adjoint
  · intro j z hz
    have hp : watched (U j) (fun k y => (s k).2.val.val j y) (fun y => (b j y).2) :=
      watch_change (hw j) (D.atlas.domain_open j) _ _ (fun _ _ _ hk => (continuous_snd.continuousAt.tendsto.comp hk))
    exact watch_identity hp hp (D.atlas.domain_open j) (fun y => D.hodge.star j y)
      ((D.hodge.smooth j).clm_apply (hb j).snd).continuousOn (hb j).snd.continuousOn
      (fun y _ => (D.hodge.star j y).continuous) (fun k y hy => (s k).2.property j y hy) hz

#print axioms matchesOne
#print axioms scalarForm
#print axioms matchesTwo
#print axioms coherent_ordered
#print axioms coherent_target
end Knot036.Tail
end
