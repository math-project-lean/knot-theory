import KnotHolonomy.ContractRevision20261114.NormedThreeFormCompactStokes074
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03LocalNativeDConsumesSC02
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261114.NormedThreeFormCompactStokes074
local notation "F" => E4 [⋀^Fin 3]→L[ℝ] ℂ

theorem extDerivWithin_eq_at_open {U : Set E4} (hU : IsOpen U) {x : E4} (hx : x ∈ U)
    (a : E4 → F) : extDerivWithin a U x = extDeriv a x := by
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_mem_nhds (hU.mem_nhds hx)]

/-- The genuine Euclidean integral of a chart-calibrated derivative with
compact support. The locally constant sign is allowed to differ across
components of the original chart. -/
theorem signedCompactChartStokes
    (U K : Set E4) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (a : E4 → F) (ha : ContDiffOn ℝ ∞ a U)
    (hzero : ∀ x ∈ U, x ∉ K → a x = 0)
    (σ : E4 → ℝ) (hσ : ∀ x ∈ U, σ =ᶠ[𝓝 x] fun _ => σ x) :
    (∫ x in U, σ x •
      extDerivWithin a U x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) ∂volume) = 0 := by
  let A : E4 → F := U.indicator (fun x => σ x • a x)
  have hloc (x : E4) (hx : x ∈ U) :
      A =ᶠ[𝓝 x] (σ x • a) := by
    filter_upwards [hU.mem_nhds hx,hσ x hx] with y hy hsy
    change U.indicator (fun q => σ q • a q) y = σ x • a y
    rw [indicator_of_mem hy,hsy]
  have hz (x : E4) (hx : x ∉ K) : A =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases hy' : y ∈ U
    · change U.indicator (fun x => σ x • a x) y = 0
      rw [indicator_of_mem hy',hzero y hy' hy]
      ext v
      change σ y • (0 : ℂ) = 0
      exact smul_zero _
    · simp [A,indicator_of_notMem hy']
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ((ha.contDiffAt (hU.mem_nhds hx)).const_smul (σ x)).congr_of_eventuallyEq (hloc x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x (fun h => hx (hKU h)))
  have hsA : HasCompactSupport A := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hz x hn).eq_of_nhds
  have he : (fun x => extDeriv A x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) =
    U.indicator (fun x => σ x • extDerivWithin a U x
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) := by
    funext x
    by_cases hx : x ∈ U
    · rw [(hloc x hx).extDeriv_eq,extDeriv_smul,indicator_of_mem hx,extDerivWithin_eq_at_open hU hx]
      rfl
    · rw [(hz x (fun h => hx (hKU h))).extDeriv_eq,indicator_of_notMem hx]
      rw [extDeriv_apply (differentiableAt_const (c := (0 : F)))]
      simp
  rw [←integral_indicator hU.measurableSet,←he]
  exact (compactThreeForm_extDeriv_frame_trace A hA hsA).2

#print axioms signedCompactChartStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
