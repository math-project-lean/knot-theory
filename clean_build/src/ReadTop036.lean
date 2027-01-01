import PlotsPull036
import TwistedMatrix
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
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

def positive_coords : Prop :=
  (∀ q : M, ∃ i, q ∈ (C i).source) ∧
  (∀ i, ContinuousOn (ρ i) (C i).target) ∧
  (∀ i z, z ∈ (C i).target → 0 < ρ i z) ∧
  ∀ i j, let e := (C i).symm.trans (C j)
    ∀ z ∈ e.source, ρ i z = (fderiv ℝ e z).det * ρ j (e z)

def top_reading (a : NRaw M 4) (p : M) : ℝ := by
  classical
  exact if h : ∃ i, p ∈ (C i).source then
    let i := h.choose
    (coord (C i) a (C i p) unit).re / (ρ i (C i p)) else 0

theorem chart_coord_change (c d : Patch M) (a : NRaw M k) :
    let e := c.symm.trans d
    ∀ z ∈ e.source, coord c a z =
      (coord d a (e z)).compContinuousLinearMap (fderiv ℝ e z) := by
  intro e z hz
  exact coord_pull d c.symm a z (c.symm.contMDiffOn.contMDiffAt
    (c.open_target.mem_nhds hz.1)) hz.2

theorem top_reading_zero (a : NRaw M 4) (p : M) (h : a p = 0) :
    top_reading C ρ a p = 0 := by
  unfold top_reading
  split
  · rename_i hp
    let i := hp.choose
    change (face (C i).symm a (C i p) unit).re / ρ i (C i p) = 0
    have he : (C i).symm (C i p) = p := (C i).toPartialEquiv.left_inv hp.choose_spec
    have hv : a ((C i).symm (C i p)) = 0 := by rwa [he]
    rw [face_at,hv]
    simp
  rfl

theorem top_reading_add (a b : NForm M 4) :
    top_reading C ρ (a+b).val = top_reading C ρ a.val + top_reading C ρ b.val := by
  funext p
  simp only [Pi.add_apply]
  unfold top_reading
  split
  · simp only [coord,face_add,ContinuousAlternatingMap.add_apply,Complex.add_re,add_div]
  rw [zero_add]

theorem cont_on_charts (cover : ∀ p, ∃ i, p ∈ (C i).source) (F : M → ℝ)
    (h : ∀ i, ContinuousOn (F ∘ (C i).symm) (C i).target) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨i,hi⟩ := cover p
  have hx := (C i).toPartialEquiv.map_source hi
  have he := (C i).contMDiffOn.continuousOn.continuousAt ((C i).open_source.mem_nhds hi)
  have hg := (h i).continuousAt ((C i).open_target.mem_nhds hx)
  apply (hg.comp he).congr_of_eventuallyEq
  filter_upwards [(C i).open_source.mem_nhds hi] with q hq
  exact congrArg F ((C i).toPartialEquiv.left_inv hq).symm

variable [MeasurableSpace M] [BorelSpace M]

def volume_charts (μ : Measure M) : Prop :=
  ∀ i, Measure.map (C i).symm
    ((volume.restrict (C i).target).withDensity (fun z => ENNReal.ofReal (ρ i z))) =
    μ.restrict (C i).source

theorem chart_integral (μ : Measure M) (h : volume_charts C ρ μ)
    (i : ι) (hd : ContinuousOn (ρ i) (C i).target) (hp : ∀ z ∈ (C i).target, 0 < ρ i z)
    (F : M → ℝ) (hf : Continuous F) :
    (∫ p in (C i).source, F p ∂μ) = ∫ z in (C i).target, ρ i z * F ((C i).symm z) := by
  have hu := (C i).open_target.measurableSet
  have he := ((C i).symm.contMDiffOn.continuousOn.aemeasurable
    (μ := volume) hu).mono_ac (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (ρ i z)))
  change AEMeasurable (C i).symm ((volume.restrict (C i).target).withDensity
    (fun z => ENNReal.ofReal (ρ i z))) at he
  rw [← h i,integral_map he hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (hd.aemeasurable hu).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hu fun z hz => by
    simp [ENNReal.toReal_ofReal (hp z hz).le]

#print axioms positive_coords
#print axioms top_reading
#print axioms chart_coord_change
#print axioms top_reading_zero
#print axioms top_reading_add
#print axioms cont_on_charts
#print axioms volume_charts
#print axioms chart_integral
end Knot036.Tail
end
