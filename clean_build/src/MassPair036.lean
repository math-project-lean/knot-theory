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
local notation "Dw" => replaceWeight D w
local notation "Ps" => piece Dw B
local notation "wt" z:arg => w.val (D.atlas.projection i z)

theorem target_pairing [SigmaCompactSpace D.Base] (h : capLaws D)
    (s : ℕ → D.TargetCore) (x : D.TargetSpace 0)
    (hx : Tendsto (fun k => D.targetInsertion 0 (s k)) atTop (𝓝 x))
    (b : TwoRaw D) (hb : ∀ j, ContinuousOn (b j) (U j)) (hw : followsT D s b)
    (t : D.TargetCore) :
    IntegralValue D (twoPair D b (targetField D t)) (inner ℝ x (D.targetInsertion 0 t)) := by
  let c := targetField D t
  have hc (j) : ContinuousOn (c j) (U j) := (tObserve_smooth D j t).continuousOn
  have hs : followsT D (fun _ => t) c := by
    intro j k _
    exact ⟨id,strictMono_id,ae_of_all _ fun _ => tendsto_const_nhds⟩
  have hf : followsT D (fun k => s k+t) (fun j z => b j z + c j z) := by
    intro j
    apply watch_change (hw j) (D.atlas.domain_open j)
    intro z _ k hk
    exact (hk.add tendsto_const_nhds).congr (fun n => (map_add (Knot036.Cutoff.observe D j z) (s (k n)) t).symm)
  have hsum : Tendsto (fun n => D.targetInsertion 0 (s n+t)) atTop (𝓝 (x + D.targetInsertion 0 t)) :=
    (hx.add tendsto_const_nhds).congr (fun n => (map_add (targetInsertionLinear D 0) (s n) t).symm)
  have he := two_integral D h _ _ hsum _ (fun j => (hb j).add (hc j)) hf
  have hl := two_integral D h s x hx b hb hw
  have hr := two_integral D h _ (D.targetInsertion 0 t) tendsto_const_nhds c hc hs
  rw [← quad_inner]
  refine pol_integral D he hl hr ?_
  intro j z _
  dsimp only [twoSq,twoPair,c]
  rw [Pi.add_apply,map_add,quad_inner]

def weightedT (b : TwoRaw D) : TwoRaw D := fun j z => w.val (D.atlas.projection j z) • b j z

theorem wT_read (s : ℕ → D.TargetCore) (b : TwoRaw D)
    (hw : followsT D (fun k => (liftTarget D w).symm (s k)) b) :
    followsT D s (weightedT D w b) := by
  intro j
  apply watch_change (hw j) (D.atlas.domain_open j)
  intro z hz k hk
  apply (tendsto_const_nhds (x := w.val (D.atlas.projection j z)) |>.smul hk).congr
  intro n
  exact smul_inv_smul₀ (w.pos _).ne' (Knot036.Cutoff.observe D j z (s (k n)))

theorem dual_read_integral [SigmaCompactSpace D.Base] (h : capLaws D)
    (s : ℕ → D.TargetCore) (y : (Ps).Y)
    (hy : Tendsto (fun n => (Ps).tgt (s n)) atTop (𝓝 y))
    (b : TwoRaw D) (hb : matchesTwo D b)
    (hw : followsT D (fun k => (liftTarget D w).symm (s k)) b) (t : D.TargetCore) :
    IntegralValue D (twoPair D b (targetField D t))
      (inner ℝ y ((Ps).tgt ((liftTarget D w).symm t))) := by
  have hc (j) : ContinuousOn (weightedT D w b j) (U j) :=
    ((w.smooth j).smul (hb.1 j)).continuousOn
  obtain ⟨f,hf,he,hi,hint⟩ := target_pairing Dw h s y hy _ hc (wT_read D w s b hw)
    ((liftTarget D w).symm t)
  refine ⟨f,hf,?_,hi,hint⟩
  intro j z hz
  rw [he j z hz]
  let c := w.val (D.atlas.projection j z)
  change inner ℝ (tFrame D j z (c • b j z))
      (tFrame D j z (c⁻¹ • targetField D t j z)) = _
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    mul_inv_cancel_left₀ (show c ≠ 0 from (w.pos _).ne')]
  rfl

#print axioms target_pairing
#print axioms weightedT
#print axioms wT_read
#print axioms dual_read_integral
end Knot036.Tail
end
