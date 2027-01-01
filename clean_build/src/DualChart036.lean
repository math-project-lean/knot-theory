import SmoothEnds036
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
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

variable (i : D.atlas.Chart)
open P038NativePacket GG29Construction
local notation "mm" => DeckPhysicalMeasure.chartMeasure D.atlas D.metric i
local notation "pair₀" => DeckPhysicalPairing.genuineTargetPairingCLM D.atlas D.colour D.metric i

def rawDual (b : TwoRaw D) (z : E) : fullTarget D i := (scalarForm D b i z,(b i z).2)
theorem rawDual_equivariant (h : capLaws D) (b : TwoRaw D) (hb : matchesTwo D b)
    (k : ZMod (D.atlas.order i)) (z : E) (hz : z ∈ U i) :
    rawDual D i b (D.atlas.deck i k z) =
      (fullTransport D).deck i k z (rawDual D i b z) := by
  apply Prod.ext
  · change scalarForm D b i (D.atlas.deck i k z) =
      (orderedData D.atlas D.colour D.adjoint 0).toNativeLinearTransport.deck i k z (scalarForm D b i z)
    simpa only [h.2.2.2.2.1 0] using hb.2.1.1 i k z hz
  · change (b i (D.atlas.deck i k z)).2 =
      (alternatingData D.atlas D.colour D.adjoint 2).toNativeLinearTransport.deck i k z (b i z).2
    simpa only [h.2.2.2.2.2.1] using hb.2.2.1.1 i k z hz

def testProduct (b : TwoRaw D) (f : E → S₁ i) (z : E) : ℝ :=
  (rho) i z * inner ℝ (tFrame D i z (b i z)) (tFrame D i z (outputAt D i f z))

theorem test_integral (h : capLaws D) (b : TwoRaw D) (hb : matchesTwo D b)
    (f : E → S₁ i) :
    let r := fun z => (pair₀) z (rawDual D i b z) (fullOutput D i f z)
    (Integrable r (mm) ↔ IntegrableOn (testProduct D i b f) (U i)) ∧
    (∫ z, r z ∂(mm)) = ∫ z in (U i), testProduct D i b f z := by
  intro r
  have hm := (D.atlas.domain_open i).measurableSet
  have ha : AEMeasurable ((rho) i) (nu i) :=
    ((rho_smooth D i).continuousOn.aestronglyMeasurable hm).aemeasurable
  have hp : ∀ᵐ z ∂(nu i), 0 ≤ (rho) i z :=
    (ae_restrict_mem hm).mono fun z hz => (rho_positive D i z hz).le
  apply density_transport (nu i) ((rho) i) r _ ha hp
  filter_upwards [ae_restrict_mem hm] with z hz
  dsimp only [r,testProduct]
  rw [← target_frame_inner D h.1 i z hz _ _ (hb.2.2.2 i z hz) (output_self D i f z hz)]
  rfl

theorem test_chart_zero (h : capLaws D) (b : TwoRaw D) (hb : matchesTwo D b)
    (hy : ∀ s, pairsZero D b (plain D B s))
    (t : D.SourceCore) (ht : ∀ j z, z ∈ U j →
      D.atlas.projection j z ∉ D.atlas.projection i '' (U i) →
      Knot036.Cutoff.observe D j z (plain D B t) = 0) :
    (∫ z, (pair₀) z (rawDual D i b z) (fullValue D i (plain D B t) z) ∂(mm)) = 0 := by
  let T := plain D B t
  obtain ⟨F,hc,hf,hi,h0⟩ := hy t
  have hmap : (∫ z, F (D.atlas.projection i z) ∂(mm)) = 0 := by
    rw [← integral_map (projection_ae D i) hc.aestronglyMeasurable,h.2.1 i]
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) h0
    intro p hp
    obtain ⟨j,z,hz,rfl⟩ := D.atlas.covers p
    rw [hf _ _ hz,twoPair,targetField,ht j z hz hp,map_zero,inner_zero_right]
  refine Eq.trans (integral_congr_ae ?_) hmap
  have ha : ∀ᵐ z ∂(mm), z ∈ U i := by
    rw [ae_iff]
    exact (withDensity_absolutelyContinuous _ _) (ae_iff.mp
      (ae_restrict_mem (μ:=volume) (D.atlas.domain_open i).measurableSet))
  filter_upwards [ha] with z hz
  rw [hf i z hz]
  exact (target_frame_inner D h.1 i z hz (rawDual D i b z) (fullValue D i T z)
    (hb.2.2.2 i z hz) (T.2.property i z hz)).symm

#print axioms rawDual
#print axioms rawDual_equivariant
#print axioms testProduct
#print axioms test_integral
#print axioms test_chart_zero
end Knot036.Tail
end
