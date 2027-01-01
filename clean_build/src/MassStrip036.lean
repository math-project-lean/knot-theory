import FieldMass036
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

def weightedS (a : OneRaw D) : OneRaw D :=
  fun j z => (w.val (D.atlas.projection j z))⁻¹ • a j z

theorem wS_read (s : ℕ → D.SourceCore) (a : OneRaw D)
    (hw : followsS D (fun k => liftSource D w (s k)) a) : followsS D s (weightedS D w a) := by
  intro j
  apply watch_change (hw j) (D.atlas.domain_open j)
  intro z hz k hk
  apply (tendsto_const_nhds (x := (w.val (D.atlas.projection j z))⁻¹) |>.smul hk).congr
  intro n
  exact inv_smul_smul₀ (w.pos _).ne' ((s (k n)).val j z)

theorem window_read [SigmaCompactSpace D.Base] (hm : chartVolume D)
    (s : ℕ → D.SourceCore) (a : OneRaw D) (ha : matchesOne D a)
    (hw : followsS D s a) (b : D.Base → ℝ) (hb : smoothScalar D b) (hp : ∀ p, 0 ≤ b p)
    (v : D.SourceSpace 0) (hv : Tendsto (fun k => clip D b hb hp (s k)) atTop (𝓝 v)) :
    IntegralValue D (fun j z => (b (D.atlas.projection j z))^2 * oneSq D a j z) (‖v‖ ^ 2) := by
  let a' : OneRaw D := fun j z => b (D.atlas.projection j z) • a j z
  have hf : followsS D (fun k => times D b hb hp (s k)) a' := by
    intro j
    apply watch_change (hw j) (D.atlas.domain_open j)
    intro z _ k hk
    exact (tendsto_const_nhds (x := b (D.atlas.projection j z)) |>.smul hk).congr
      (fun n => (times_val D b hb hp _ j z).symm)
  obtain ⟨f,hfc,he,hi,hint⟩ := one_integral D hm _ _ hv a'
    (fun j => ((hb j).smul (ha.1 j)).continuousOn) hf
  refine ⟨f,hfc,?_,hi,hint⟩
  intro j z hz
  rw [he j z hz]
  dsimp only [oneSq,a']
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

#print axioms weightedS
#print axioms wS_read
#print axioms window_read
end Knot036.Tail
end
