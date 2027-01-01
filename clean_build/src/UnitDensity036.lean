import MetricDen036
import EntryCharts036
import TopLocal036
import MetricCover036
import LocalOrthogonal036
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
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram
local notation "bb" => (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

def unit_density (i : D.atlas.Chart) (z : E) := metricDensity (bb) (D.metric.tensor i z)

theorem unit_scale (i : D.atlas.Chart) (z : E) :
    (rho) i z = (D.atlas.order i : ℝ)⁻¹ * unit_density D i z := rfl

theorem unit_smooth (i : D.atlas.Chart) :
    ContDiffOn ℝ ∞ (unit_density D i) (U i) := by
  have hp : (D.atlas.order i : ℝ) ≠ 0 := by exact_mod_cast (D.atlas.order_pos i).ne'
  have h : ContDiffOn ℝ ∞ (fun _ : E => (D.atlas.order i : ℝ)) (U i) := contDiffOn_const
  apply (h.mul (rho_smooth D i)).congr
  intro z _
  rw [unit_scale,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

theorem unit_orthogonal (h : capLaws D) (i : D.atlas.Chart) (b : TwoRaw D)
    (hb : matchesTwo D b) (hy : ∀ s, pairsZero D b (plain D B s))
    (f : E → S₁ i) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ U i) :
    (∫ z in U i, unit_density D i z * inner ℝ (tFrame D i z (b i z))
      (tFrame D i z (outputAt D i f z))) = 0 := by
  have hp : (D.atlas.order i : ℝ) ≠ 0 := by exact_mod_cast (D.atlas.order_pos i).ne'
  apply (mul_eq_zero.mp (show (D.atlas.order i : ℝ)⁻¹ *
    (∫ z in U i, unit_density D i z * inner ℝ (tFrame D i z (b i z))
      (tFrame D i z (outputAt D i f z))) = 0 from ?_)).resolve_left (inv_ne_zero hp)
  rw [← integral_const_mul]
  refine Eq.trans ?_ (local_orthogonal D B i h b hb hy f hf hk hs)
  apply setIntegral_congr_fun (D.atlas.domain_open i).measurableSet
  intro z hz
  exact (mul_assoc _ _ _).symm

#print axioms unit_density
#print axioms unit_scale
#print axioms unit_smooth
#print axioms unit_orthogonal
end Knot036.Tail
end
