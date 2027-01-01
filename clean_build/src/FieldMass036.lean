import AtlasSquare
import LeftCapTarget
import AtlasDetect
import RetainedEndIntegral
import RetainTargetInverse
import ReverseCapBound
import AddedData
import CapTangentSquare
import OutgoingCentre
import OrdinaryProjected
import FlatSlots
import OutgoingSlots
import OutgoingZone
import GlobalIntegral036
import GlobalFields036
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

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : BaseWeight D.atlas) (i : D.atlas.Chart)
local notation "wt" z:arg => w.val (D.atlas.projection i z)

def oneSq (a : OneRaw D) (j : D.atlas.Chart) (z : E) :=
  ‖sFrame D j z (a j z)‖ ^ 2

def twoSq (b : TwoRaw D) (j : D.atlas.Chart) (z : E) :=
  ‖tFrame D j z (b j z)‖ ^ 2

def twoPair (b c : TwoRaw D) (j : D.atlas.Chart) (z : E) :=
  inner ℝ (tFrame D j z (b j z)) (tFrame D j z (c j z))

def targetField (c : D.TargetCore) : TwoRaw D :=
  fun j z => Knot036.Cutoff.observe D j z c

theorem one_integral [SigmaCompactSpace D.Base] (hm : chartVolume D)
    (s : ℕ → D.SourceCore) (x : D.SourceSpace 0)
    (hx : Tendsto (fun k => D.sourceInsertion 0 (s k)) atTop (𝓝 x))
    (a : OneRaw D) (ha : ∀ j, ContinuousOn (a j) (U j)) (hw : followsS D s a) :
    IntegralValue D (oneSq D a) (‖x‖^2) := by
  refine global_integral D hm (fun k => sourceEnergy D 0 (s k))
    _ _ ?_ ?_ (source_limit D s x hx)
  · intro j
    exact (((smooth_frames D j).1.continuousOn.clm_apply (ha j)).norm.pow 2)
  intro j
  apply watch_change (hw j) (D.atlas.domain_open j)
  intro z hz k ht
  refine (((sFrame D j z).continuous.continuousAt.tendsto.comp ht).norm.pow 2).congr ?_
  exact fun n => source_energy D j _ z hz

theorem two_integral [SigmaCompactSpace D.Base] (h : capLaws D)
    (s : ℕ → D.TargetCore) (x : D.TargetSpace 0)
    (hx : Tendsto (fun k => D.targetInsertion 0 (s k)) atTop (𝓝 x))
    (b : TwoRaw D) (hb : ∀ j, ContinuousOn (b j) (U j)) (hw : followsT D s b) :
    IntegralValue D (twoSq D b) (‖x‖^2) := by
  refine global_integral D h.2.1 (fun k => targetEnergy D 0 (s k))
    _ _ ?_ ?_ (target_limit D h.1 s x hx)
  · intro j
    exact (((smooth_frames D j).2.2.1.continuousOn.clm_apply (hb j)).norm.pow 2)
  intro j
  apply watch_change (hw j) (D.atlas.domain_open j)
  intro z hz k ht
  refine (((tFrame D j z).continuous.continuousAt.tendsto.comp ht).norm.pow 2).congr ?_
  exact fun n => target_energy D h.1 j _ z hz

theorem piece_zero {X : Type*} [NormedAddCommGroup X] {x : X}
    (e : D.atlas.Chart → E → ℝ) (h : IntegralValue D e (‖x‖^2))
    (he : ∀ j z, z ∈ U j → e j z = 0) : x = 0 := by
  have he' : IntegralValue D e 0 :=
    ⟨fun _ => 0,continuous_const,fun j z hz => (he j z hz).symm,integrable_zero _ _ _,integral_zero _ _⟩
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h.unique he'))

theorem quad_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    (‖x+y‖^2 - ‖x‖^2 - ‖y‖^2) / 2 = inner ℝ x y := by
  rw [norm_add_sq_real]
  ring

theorem pol_integral {e f g k : D.atlas.Chart → E → ℝ} {a b c : ℝ}
    (he : IntegralValue D e a) (hf : IntegralValue D f b) (hg : IntegralValue D g c)
    (h : ∀ j z, z ∈ U j → (e j z - f j z - g j z) / 2 = k j z) :
    IntegralValue D k ((a-b-c)/2) := by
  obtain ⟨u,huc,hu,hui,rfl⟩ := he
  obtain ⟨v,hvc,hv,hvi,rfl⟩ := hf
  obtain ⟨t,htc,ht,hti,rfl⟩ := hg
  refine ⟨fun p => (u p-v p-t p)/2, ((huc.sub hvc).sub htc).div_const _,?_,
    ((hui.sub hvi).sub hti).div_const _,?_⟩
  · intro j z hz
    dsimp only
    rw [hu j z hz,hv j z hz,ht j z hz,h j z hz]
  rw [integral_div,integral_sub (show Integrable (fun p => u p - v p) D.measure from hui.sub hvi) hti, integral_sub hui hvi]

#print axioms oneSq
#print axioms twoSq
#print axioms twoPair
#print axioms targetField
#print axioms one_integral
#print axioms two_integral
#print axioms piece_zero
#print axioms quad_inner
#print axioms pol_integral
end Knot036.Tail
end
