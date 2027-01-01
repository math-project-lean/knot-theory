import P053E29OriginalMetricRechart
import RechartVolume036
import WindowVolume036
import FreeCap036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment
open P037NativeAtlas
open P037ActualNative
open P037OriginalFlat
open P037IncomingGeometry
open P037IncomingAuxiliary
open Geometry.GG41Original
open GG40OutgoingAuxiliary
open Geometry.GG40OutgoingAuxiliary
open P053
open SourcePositiveMetricGram
open Manifold
open scoped Manifold

universe u
variable {M ι : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Plane M]
    (C : ι → PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) M Plane ∞)
    (covers : ∀ p, ∃ i, p ∈ (C i).source)
    (g : NativeMetricData (ofDiffeomorphicCover (m := 4) 𝓘(ℝ,Plane) C covers))
    (μ : Measure M)
local notation "At" => ofDiffeomorphicCover (m := 4) 𝓘(ℝ,Plane) C covers

theorem raw_measure (h : ∀ i, Measure.map ((At).projection i)
    (P053.NativeChartMeasure.coordinateMeasure (At) i (fun z =>
      (↑((At).order i) : ℝ)⁻¹ * I06956.metricDensity g i z)) =
    μ.restrict ((At).projection i '' (At).domain i)) :
    ∀ i, Measure.map (C i).symm (metricVolume (g.tensor i) (C i).target) =
      μ.restrict (C i).source := by
  intro i
  have hr := h i
  have he : (At).projection i '' (At).domain i = (C i).source := by
    change (C i).symm '' (C i).target = (C i).source
    exact (C i).symm.toPartialEquiv.image_source_eq_target
  rw [he] at hr
  have hh : (↑((At).order i) : ℝ) = 1 := Nat.cast_one
  simp only [hh,inv_one,one_mul] at hr
  exact hr

theorem radial_measure
    (e : Diffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) M Plane ∞)
    (h : ∀ i, Measure.map ((At).projection i)
      (P053.NativeChartMeasure.coordinateMeasure (At) i (fun z =>
        (↑((At).order i) : ℝ)⁻¹ * I06956.metricDensity g i z)) =
      μ.restrict ((At).projection i '' (At).domain i)) :
    Measure.map e.symm (metricVolume
      (P043MetricRechart.tensor 𝓘(ℝ,Plane) C covers g e) univ) = μ := by
  have hh := metric_cover_reverse C e.toPartialDiffeomorph μ g.tensor
    (P043MetricRechart.tensor 𝓘(ℝ,Plane) C covers g e) (fun p _ => covers p)
    (raw_measure C covers g μ h) (P043MetricRechart.tensor_chart 𝓘(ℝ,Plane) C covers g e)
  exact hh.trans Measure.restrict_univ

theorem fixed_projection_volume {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : M ≃ₜ Plane) (P : M → Y) (hp : Continuous P) (ho : Surjective P)
    (k : ℕ) (hk : 0 < k) (G : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hm : Measure.map e.symm (metricVolume G univ) = μ) :
    Measure.map (fun z => P (e.symm z))
      ((volume.restrict univ).withDensity (fun z => ENNReal.ofReal
        ((↑k : ℝ)⁻¹ * metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (G z)))) =
      (Measure.map P ((↑k : ENNReal)⁻¹ • μ)).restrict ((fun z => P (e.symm z)) '' univ) := by
  apply volume_push e.toOpenPartialHomeomorph P hp μ _ k hk G
  · exact hm.trans Measure.restrict_univ.symm
  · change Measure.map P ((↑k : ENNReal)⁻¹ • μ.restrict univ) =
      (Measure.map P ((↑k : ENNReal)⁻¹ • μ)).restrict (P '' univ)
    rw [Measure.restrict_univ,image_univ,ho.range_eq,Measure.restrict_univ]

#print axioms raw_measure
#print axioms radial_measure
#print axioms fixed_projection_volume
end Knot036.Tail
end
