import TopTransform036
import ScaleForms036
import ReadTop036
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

theorem top_read_chart (h : positive_coords C ρ) (a : NRaw M 4)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    top_reading C ρ a ((C i).symm z) =
      (coord (C i) a z unit).re / (ρ i z) := by
  have ho := h.1 ((C i).symm z)
  let j := ho.choose
  let e := (C i).symm.trans (C j)
  have hx : z ∈ e.source := ⟨hz,ho.choose_spec⟩
  have hy : e z ∈ (C j).target := (C j).toPartialEquiv.map_source ho.choose_spec
  have he : coord (C i) a z unit = (fderiv ℝ e z).det • coord (C j) a (e z) unit := by
    rw [chart_coord_change (C i) (C j) _ z hx]
    exact top_transform (coord (C j) a (e z)) (fderiv ℝ e z) unit
  unfold top_reading
  rw [dite_eq_left ho,he,Complex.smul_re,smul_eq_mul]
  change (coord (C j) a (e z) unit).re / ρ j (e z) =
    (fderiv ℝ e z).det * (coord (C j) a (e z) unit).re / ρ i z
  apply (div_eq_div_iff (h.2.2.1 j _ hy).ne' (h.2.2.1 i z hz).ne').mpr
  rw [h.2.2.2 i j z hx]
  change _ * ((fderiv ℝ e z).det * ρ j (e z)) = _
  ring

theorem top_read_cont (h : positive_coords C ρ) (a : NForm M 4) :
    Continuous (top_reading C ρ a.val) := by
  apply cont_on_charts C h.1
  intro i
  have hv := (coord_smooth a (C i)).continuousOn.eval_const unit
  exact ((Complex.continuous_re.comp_continuousOn hv).div (h.2.1 i)
    (fun z hz => (h.2.2.1 i z hz).ne')).congr (top_read_chart C ρ h _ i)

theorem top_read_compact (a : NForm M 4) (h : IsCompact (supportF a)) :
    HasCompactSupport (top_reading C ρ a.val) := by
  apply h.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closure
  exact fun p hp => Classical.byContradiction fun hn =>
    hp (top_reading_zero _ _ _ p (zero_outside a hn))

variable [MeasurableSpace M] [BorelSpace M]

theorem top_chart_integral (h : positive_coords C ρ)
    (μ : Measure M) (hv : volume_charts C ρ μ) (a : NForm M 4) (i : ι) :
    (∫ p in (C i).source, top_reading C ρ a.val p ∂μ) =
      ∫ z in (C i).target, (coord (C i) a.val z unit).re := by
  rw [chart_integral C ρ μ hv i (h.2.1 i) (h.2.2.1 i) _ (top_read_cont C ρ h a)]
  apply setIntegral_congr_fun (C i).open_target.measurableSet
  intro z hz
  dsimp only
  rw [top_read_chart C ρ h _ i z hz,mul_div_cancel₀ _ (h.2.2.1 i _ hz).ne']

#print axioms top_read_chart
#print axioms top_read_cont
#print axioms top_read_compact
#print axioms top_chart_integral
end Knot036.Tail
end
