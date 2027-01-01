import DualChart036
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

variable (i : D.atlas.Chart)
open P038NativePacket GG29Construction
local notation "mm" => DeckPhysicalMeasure.chartMeasure D.atlas D.metric i
local notation "pair₀" => DeckPhysicalPairing.genuineTargetPairingCLM D.atlas D.colour D.metric i

theorem local_orthogonal (h : capLaws D) (b : TwoRaw D) (hb : matchesTwo D b)
    (hy : ∀ s, pairsZero D b (plain D B s))
    (f : E → S₁ i) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ U i) :
    (∫ z in U i, testProduct D i b f z) = 0 := by
  by_cases hi : IntegrableOn (testProduct D i b f) (U i)
  · obtain ⟨K,hkK,hK,hU,hD,_⟩ := saturated_enlarge D.atlas D.atlasLaws i (tsupport f) hk hs
    obtain ⟨s,he,h0⟩ := cap_post D B h i K hK hU hD f hf
      (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hkK h)))
    have hoff (j : D.atlas.Chart) (z : E) (hz : z ∈ U j)
        (hu : D.atlas.projection j z ∉ D.atlas.projection i '' (U i)) :
        Knot036.Cutoff.observe D j z (plain D B s) = 0 :=
      Knot036.Coh.plain_off D B i K hK hU s h0 j z hz (fun hx => hu (image_mono hU hx))
    have hI := test_integral D i h b hb f
    have hc := collapse_target D.atlas D.atlasLaws D.colour D.adjoint B D.metric i
      (rawDual D i b) (fullOutput D i f) (rawDual_equivariant D i h b hb) (hI.1.mpr hi)
    refine hI.2.symm.trans (hc.symm.trans (Eq.trans (integral_congr_ae ?_)
      (test_chart_zero D B i h b hb hy s hoff)))
    have ha : ∀ᵐ z ∂(mm), z ∈ U i := by
      rw [ae_iff]
      exact (withDensity_absolutelyContinuous _ _) (ae_iff.mp
        (ae_restrict_mem (μ:=volume) (D.atlas.domain_open i).measurableSet))
    filter_upwards [ha] with z hz
    exact congrArg ((pair₀) z (rawDual D i b z)) (full_average D B h i f hf s he z hz).symm
  exact integral_undef hi

#print axioms local_orthogonal
end Knot036.Tail
end
