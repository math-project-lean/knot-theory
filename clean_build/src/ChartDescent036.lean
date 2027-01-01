import Watching036
import ChartVolume036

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
open TopologicalSpace
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry
open P036OriginalTargetDensity
open P043NativeChannelCores
open Geometry.GG37
open P039OriginalChannelDensity
open P053
open P053.DeckPhysicalMeasure

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "A" => D.atlas
local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))
local notation "mu" i:arg => DeckPhysicalMeasure.chartMeasure D.atlas D.metric i

private theorem chart_density_ae_iff (i : D.atlas.Chart) (Q : E → Prop) :
    (∀ᵐ z ∂(mu i), Q z) ↔ ∀ᵐ z ∂(nu i), Q z := by
  have hU : MeasurableSet (U i) := (D.atlas.domain_open i).measurableSet
  have hρ : AEMeasurable (fun z : E => ENNReal.ofReal (rho i z)) (nu i) :=
    ((rho_smooth D i).continuousOn.aemeasurable hU).ennreal_ofReal
  change (∀ᵐ z ∂((nu i).withDensity (fun z => ENNReal.ofReal (rho i z))), Q z) ↔ _
  rw [ae_withDensity_iff' hρ]
  constructor
  · intro h
    filter_upwards [ae_restrict_mem hU, h] with z hz hq
    exact hq (ENNReal.ofReal_pos.mpr (rho_positive D i z hz)).ne'
  · intro h
    exact h.mono (fun _ hz _ => hz)

theorem chart_ae (hm : chartVolume D) (i : D.atlas.Chart) (P : D.Base → Prop)
    (h : ∀ᵐ p ∂D.measure, P p) : ∀ᵐ z ∂(nu i), P (D.atlas.projection i z) := by
  apply (chart_density_ae_iff D i (fun z => P (D.atlas.projection i z))).mp
  apply ae_of_ae_map (projection_ae D i) (p := P)
  rw [hm i]
  exact ae_mono Measure.restrict_le_self h

theorem chart_ae_back [SigmaCompactSpace D.Base] (hm : chartVolume D)
    (P : D.Base → Prop) (hP : MeasurableSet {p | P p})
    (h : ∀ i, ∀ᵐ z ∂(nu i), P (D.atlas.projection i z)) : ∀ᵐ p ∂D.measure, P p := by
  let C (i : D.atlas.Chart) : Set D.Base := D.atlas.projection i '' U i
  have hopen (i : D.atlas.Chart) : IsOpen (C i) :=
    D.atlas.projection_open i (U i) (D.atlas.domain_open i) (Set.Subset.refl _)
  have hcover : (univ : Set D.Base) ⊆ ⋃ i, C i := by
    intro p _
    obtain ⟨i, z, hz, rfl⟩ := D.atlas.covers p
    exact Set.mem_iUnion.mpr ⟨i, ⟨z, hz, rfl⟩⟩
  obtain ⟨J, hJ, hCJ⟩ :=
    (isLindelof_univ : IsLindelof (univ : Set D.Base)).elim_countable_subcover C hopen hcover
  have hEq : (⋃ i ∈ J, C i) = univ := Subset.antisymm (subset_univ _) hCJ
  have hlocal (i : D.atlas.Chart) : ∀ᵐ p ∂(D.measure.restrict (C i)), P p := by
    change ∀ᵐ p ∂(D.measure.restrict (D.atlas.projection i '' U i)), P p
    rw [← hm i]
    exact (ae_map_iff (projection_ae D i) hP).mpr
      ((chart_density_ae_iff D i (fun z => P (D.atlas.projection i z))).mpr (h i))
  have hUnion := (ae_restrict_biUnion_iff (μ := D.measure) C hJ P).mpr (fun i _ => hlocal i)
  simpa only [hEq, Measure.restrict_univ] using hUnion

#print axioms chart_density_ae_iff
#print axioms chart_ae
#print axioms chart_ae_back

end Knot036.Tail
end