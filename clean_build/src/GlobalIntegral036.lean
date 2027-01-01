import DescendContinuous036
import GlobalLimit036
import ChartDescent036
import K036CapSquareReads
import RetainRead
import StarSlots036
import RetainedMass
import CylinderReturnSD
import CapsFromCylinder
import TargetReading036
import CutNaturality
import BothSlices
import ClosedTargetFrame
import OutgoingProjected
import OrdinaryStarRead
import IncomingProjected
import OutgoingWeighted
import IncomingWeighted
import OutgoingField
import FlatBothSlices036
import FlatClosedTargetFrame036
import SlotLift
import RegularPrimal036
import MappedCore036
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

def IntegralValue (e : D.atlas.Chart → E → ℝ) (c : ℝ) : Prop :=
  ∃ f : D.Base → ℝ, Continuous f ∧ (∀ i z, z ∈ U i → f (D.atlas.projection i z) = e i z) ∧
    Integrable f D.measure ∧ (∫ p, f p ∂D.measure) = c

theorem IntegralValue.unique {D : OriginalNativeAnalyticChannel.{u,v}}
    {e : D.atlas.Chart → D.atlas.Model → ℝ} {a b : ℝ} (ha : IntegralValue D e a)
    (hb : IntegralValue D e b) : a = b := by
  obtain ⟨f,_,hf,_,rfl⟩ := ha
  obtain ⟨g,_,hg,_,rfl⟩ := hb
  have he : f = g := by
    funext p
    obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers p
    exact (hf j z hz).trans (hg j z hz).symm
  rw [he]

theorem global_integral [SigmaCompactSpace D.Base] (hm : chartVolume D)
    (u : ℕ → D.Base → ℝ) (e : D.atlas.Chart → E → ℝ) (c : ℝ)
    (hc : ∀ j, ContinuousOn (e j) (U j))
    (hw : ∀ j, watched (U j) (fun k => u k ∘ D.atlas.projection j) (e j))
    (hl : ∃ g : D.Base → ℝ, Integrable g D.measure ∧ (∀ p, 0 ≤ g p) ∧
      (∫ p, g p ∂D.measure) = c ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂D.measure, Tendsto (fun k => u (φ k) p) atTop (𝓝 (g p))) :
    IntegralValue D e c := by
  obtain ⟨f,hf,he⟩ := descend_continuous D.atlas D.atlasLaws u e hc hw
  obtain ⟨g,hg,_,hi,φ,hφ,ht⟩ := hl
  let b := hg.1.mk g
  have hb : g =ᵐ[D.measure] b := hg.1.ae_eq_mk
  have hfb : f =ᵐ[D.measure] b := by
    refine chart_ae_back D hm (fun p => f p = b p)
      (measurableSet_eq_fun hf.measurable hg.1.measurable_mk) ?_
    intro j
    obtain ⟨k,hk,hp⟩ := hw j φ hφ
    filter_upwards [chart_ae D hm j _ ht, chart_ae D hm j _ hb,hp,
      ae_restrict_mem (D.atlas.domain_open j).measurableSet] with z hz hzb hzz hU
    rw [he j z hU,← hzb]
    exact tendsto_nhds_unique hzz (hz.comp hk.tendsto_atTop)
  have hfg := hfb.trans hb.symm
  exact ⟨f,hf,he,hg.congr hfg.symm,(integral_congr_ae hfg).trans hi⟩

theorem source_limit (s : ℕ → D.SourceCore) (x : D.SourceSpace 0)
    (hx : Tendsto (fun k => D.sourceInsertion 0 (s k)) atTop (𝓝 x)) :
    ∃ g : D.Base → ℝ, Integrable g D.measure ∧ (∀ p, 0 ≤ g p) ∧
      (∫ p, g p ∂D.measure) = ‖x‖ ^ 2 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂D.measure, Tendsto (fun k => sourceEnergy D 0 (s (φ k)) p) atTop (𝓝 (g p)) := by
  k036_bind (global_limit D (sourceInsertionLinear D 0) (sRows D) (sourceEnergy D 0)) from_slots
    [sRows_linear D,sourceEnergy_integrable D 0,source_norm_sq_integral D 0,sRows_norm D,s,x,hx]

theorem target_limit (h : positiveStar D) (s : ℕ → D.TargetCore) (x : D.TargetSpace 0)
    (hx : Tendsto (fun k => D.targetInsertion 0 (s k)) atTop (𝓝 x)) :
    ∃ g : D.Base → ℝ, Integrable g D.measure ∧ (∀ p, 0 ≤ g p) ∧
      (∫ p, g p ∂D.measure) = ‖x‖ ^ 2 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂D.measure, Tendsto (fun k => targetEnergy D 0 (s (φ k)) p) atTop (𝓝 (g p)) := by
  k036_bind (global_limit D (targetInsertionLinear D 0) (tRows D) (targetEnergy D 0)) from_slots
    [tRows_linear D,targetEnergy_integrable D 0,target_norm_sq_integral D 0,
      tRows_norm D h,s,x,hx]

#print axioms IntegralValue
#print axioms IntegralValue.unique
#print axioms global_integral
#print axioms source_limit
#print axioms target_limit
end Knot036.Tail
end
