import PhysicalGradient
import GlobalIntegral036
import PrimalSlice036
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

theorem lift_integral {X : Type*} [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (μ : Measure X) (π : X → D.Base) (hc : Measurable π)
    (hm : D.measure = Measure.map π ((n : ENNReal)⁻¹ • μ))
    {e : D.atlas.Chart → E → ℝ} {c : ℝ} (hv : IntegralValue D e c)
    (q : X → ℝ)
    (h : ∀ p, ∃ i z, z ∈ U i ∧ π p = D.atlas.projection i z ∧ q p = e i z) :
    Integrable q μ ∧ (∫ p, q p ∂μ) = (n:ℝ)*c := by
  obtain ⟨f,_,he,hi,hi'⟩ := hv
  have eq : q = f ∘ π := by
    funext p
    obtain ⟨i,z,hz,hp,hq⟩ := h p
    rw [hq,comp_apply,hp,he i z hz]
  rw [hm] at hi hi'
  have ha : AEMeasurable π ((n : ENNReal)⁻¹ • μ) := hc.aemeasurable
  constructor
  · have h₀ := (integrable_map_measure hi.aestronglyMeasurable ha).mp hi
    have ha' := h₀.smul_measure (ENNReal.natCast_ne_top n)
    rw [smul_smul, ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n),
      one_smul] at ha'
    rw [eq]
    exact ha'
  · rw [integral_map ha hi.aestronglyMeasurable,integral_smul_measure,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,smul_eq_mul] at hi'
    rw [eq,← hi',← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hn.ne'),one_mul]
    rfl

#print axioms lift_integral
end Knot036.Tail
end
