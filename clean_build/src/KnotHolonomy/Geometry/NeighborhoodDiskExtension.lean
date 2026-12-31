import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Actual global extension of a smooth disk neighborhood

The input is C∞ on one actual open neighborhood of the closed standard disk.
An actual compact smooth cutoff equals one on a smaller open disk neighborhood
and vanishes on an open neighborhood of the complement of the smooth domain.
Its product with the input is globally C∞ and preserves every actual derivative
on the smaller open neighborhood. No collar-straightening conclusion is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Geometry.NeighborhoodDiskExtension
open KnotHolonomy.Dots.SharedGeometry

/-- An actual compact C∞ cutoff equals one near the entire closed disk and has
closed support inside the prescribed actual open neighborhood. -/
theorem exists_smooth_cutoff_near_closedD2 (U : Set E2) (hU : IsOpen U)
    (hD : closedD2 ⊆ U) :
    ∃ φ : E2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      (∀ p, φ p ∈ Icc (0 : ℝ) 1) ∧
      ∃ V : Set E2, IsOpen V ∧ closedD2 ⊆ V ∧ V ⊆ U ∧ EqOn φ (fun _ => 1) V := by
  let W : Set E2 := U ∩ Metric.ball 0 2
  have hW : IsOpen W := hU.inter Metric.isOpen_ball
  have hDW : closedD2 ⊆ W := by
    intro p hp
    refine ⟨hD hp, ?_⟩
    have hpN : ‖p‖ ≤ 1 := by
      simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp
    simpa only [Metric.mem_ball, dist_zero_right] using (hpN.trans_lt (by norm_num : (1 : ℝ) < 2))
  obtain ⟨φ, hZero, hOne, hRange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, E2))
      hW.isClosed_compl (Metric.isClosed_closedBall : IsClosed closedD2)
      (by exact disjoint_left.mpr (fun p hpW hpD => hpW (hDW hpD))) (n := (⊤ : ℕ∞))
  have hφ : ContDiff ℝ ∞ (φ : E2 → ℝ) := φ.contMDiff.contDiff
  obtain ⟨Z, hZopen, hWZ, hZzero⟩ := eventually_nhdsSet_iff_exists.mp hZero
  have hSupport : support (φ : E2 → ℝ) ⊆ Zᶜ := by
    intro p hp hpZ
    exact hp (hZzero p hpZ)
  have hTSupportZ : tsupport (φ : E2 → ℝ) ⊆ Zᶜ :=
    closure_minimal hSupport hZopen.isClosed_compl
  have hTSupportW : tsupport (φ : E2 → ℝ) ⊆ W := by
    intro p hp
    by_contra hpW
    exact hTSupportZ hp (hWZ hpW)
  have hCompact : HasCompactSupport (φ : E2 → ℝ) :=
    (isCompact_closedBall (0 : E2) 2).of_isClosed_subset (isClosed_tsupport _) (by
      intro p hp
      exact Metric.ball_subset_closedBall (hTSupportW hp).2)
  obtain ⟨V, hVopen, hDV, hVone⟩ := eventually_nhdsSet_iff_exists.mp hOne
  refine ⟨φ, hφ, hCompact, fun p hp => (hTSupportW hp).1, hRange,
    V ∩ U, hVopen.inter hU, fun p hp => ⟨hDV hp, hD hp⟩, inter_subset_right, ?_⟩
  intro p hp
  exact hVone p hp.1

/-- Multiplying by an actual smooth cutoff with closed support in the smooth
open domain gives genuine global C∞, including at the edge of that domain. -/
private theorem cutoff_smul_contDiff (f : E2 → E4) (U : Set E2)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (φ : E2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hSupport : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun p => φ p • f p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ U
  · exact hφ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hp))
  · have hpSupport : p ∉ tsupport φ := fun h => hp (hSupport h)
    have hZero : (fun q => φ q • f q) =ᶠ[𝓝 p] (fun _ => (0 : E4)) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hpSupport] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hZero

/-- A genuine neighborhood-smooth disk map has an actual compactly supported
global smooth extension equal on a smaller open neighborhood of the whole disk. -/
theorem exists_compactlySupported_global_smooth_extension_eq_near_closedD2
    (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hD : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∃ V : Set E2, IsOpen V ∧ closedD2 ⊆ V ∧ V ⊆ U ∧ EqOn F f V := by
  obtain ⟨φ, hφ, hCompact, hSupport, _, V, hVopen, hDV, hVU, hVone⟩ :=
    exists_smooth_cutoff_near_closedD2 U hU hD
  refine ⟨fun p => φ p • f p, cutoff_smul_contDiff f U hU hf φ hφ hSupport,
    hCompact.smul_right, V, hVopen, hDV, hVU, ?_⟩
  intro p hp
  change φ p • f p = f p
  rw [hVone hp, one_smul]

/-- The unbundled actual global-extension API, with equality on an actual open
neighborhood rather than only pointwise equality on the closed disk. -/
theorem exists_global_smooth_extension_eq_near_closedD2
    (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hD : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧
      ∃ V : Set E2, IsOpen V ∧ closedD2 ⊆ V ∧ V ⊆ U ∧ EqOn F f V := by
  obtain ⟨F, hF, _, V, hVopen, hDV, hVU, hEq⟩ :=
    exists_compactlySupported_global_smooth_extension_eq_near_closedD2 f U hU hD hf
  exact ⟨F, hF, V, hVopen, hDV, hVU, hEq⟩

/-- Actual Fréchet derivatives agree throughout any actual open set on which
the two actual functions agree; no smoothness hypothesis is needed for congruence. -/
theorem fderiv_eq_of_eqOn_open {F f : E2 → E4} {V : Set E2}
    (hV : IsOpen V) (hEq : EqOn F f V) {p : E2} (hp : p ∈ V) :
    fderiv ℝ F p = fderiv ℝ f p := by
  have hEvent : F =ᶠ[𝓝 p] f := eventually_of_mem (hV.mem_nhds hp) hEq
  exact hEvent.fderiv_eq

/-- The actual global extension preserves actual values and actual derivatives
on the same actual open neighborhood of the entire standard closed disk. -/
theorem exists_global_smooth_extension_eq_near_closedD2_with_fderiv
    (f : E2 → E4) (U : Set E2) (hU : IsOpen U)
    (hD : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∃ V : Set E2, IsOpen V ∧ closedD2 ⊆ V ∧ V ⊆ U ∧ EqOn F f V ∧
        EqOn (fderiv ℝ F) (fderiv ℝ f) V := by
  obtain ⟨F, hF, hCompact, V, hVopen, hDV, hVU, hEq⟩ :=
    exists_compactlySupported_global_smooth_extension_eq_near_closedD2 f U hU hD hf
  exact ⟨F, hF, hCompact, V, hVopen, hDV, hVU, hEq,
    fun _ hp => fderiv_eq_of_eqOn_open hVopen hEq hp⟩

end KnotHolonomy.Geometry.NeighborhoodDiskExtension


