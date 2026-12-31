import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDiracCoefficientExtension

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B328:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_19cb9e254e5f_B328_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B328" then
    IO.FS.withFile "B328_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem compact_neighborhood_cutoff (K U : Set E4)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (J V : Set E4) (χ : E4 → ℝ), IsCompact J ∧ J ⊆ U ∧ IsOpen V ∧
      K ⊆ V ∧ V ⊆ U ∧ ContDiff ℝ ∞ χ ∧ EqOn χ (fun _ => 1) V ∧
      ∀ x ∉ J, χ x = 0 := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨s, hs, hsCompact⟩ := hK.exists_isCompact_cthickening
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  let J := Metric.cthickening δ K
  have hJ : IsCompact J :=
    hsCompact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right r s) K)
  have hKInterior : K ⊆ interior J :=
    (Metric.self_subset_thickening hδ K).trans
      (Metric.thickening_subset_interior_cthickening δ K)
  have hJU : J ⊆ U := (Metric.cthickening_mono (min_le_left r s) K).trans hrU
  obtain ⟨χ, hχOne, hχZero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E4)) (n := ⊤)
      hK.isClosed hKInterior
  have hOneNear : {x : E4 | χ x = 1} ∈ 𝓝ˢ K := hχOne
  obtain ⟨W, hW, hKW, hOneW⟩ := mem_nhdsSet_iff_exists.mp hOneNear
  refine ⟨J, W ∩ U, χ, hJ, hJU, hW.inter hU, subset_inter hKW hKU,
    inter_subset_right, χ.contMDiff.contDiff, ?_, hχZero⟩
  intro x hx
  exact hOneW hx.1

run_cmd recordBoundary "COMMON_COMPACT_SMOOTH_CUTOFF_END"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates

private theorem smooth_compact_coefficient {U J V : Set E4} (hU : IsOpen U)
    (hJ : IsCompact J) (hJU : J ⊆ U) (hV : IsOpen V)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hOne : EqOn χ (fun _ => 1) V)
    (hZero : ∀ x ∉ J, χ x = 0) (f : E4 → Operator) (hf : ContDiffOn ℝ ∞ f U) :
    let extended := fun x : E4 => χ x • f x;
    ContDiff ℝ ∞ extended ∧ HasCompactSupport extended ∧ tsupport extended ⊆ U ∧
      EqOn extended f V ∧ ∀ x ∈ V, fderiv ℝ extended x = fderiv ℝ f x := by
  intro extended
  have hOutside (x : E4) (hx : x ∉ J) : extended x = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change χ x • f x z = 0
    rw [hZero x hx, zero_smul]
  have hSmoothOn : ContDiffOn ℝ ∞ extended U := hχ.contDiffOn.smul hf
  have hSmooth : ContDiff ℝ ∞ extended := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hSmoothOn.contDiffAt (hU.mem_nhds hx)
    · have hxJ : x ∉ J := fun hm => hx (hJU hm)
      have hEventuallyZero : extended =ᶠ[𝓝 x] (fun _ : E4 => (0 : Operator)) := by
        filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds hxJ] with y hy
        exact hOutside y hy
      exact contDiffAt_const.congr_of_eventuallyEq hEventuallyZero
  have hSupport : tsupport extended ⊆ J :=
    closure_minimal (by
      intro x hx
      by_contra hm
      exact hx (hOutside x hm)) hJ.isClosed
  have hCompact : HasCompactSupport extended :=
    hJ.of_isClosed_subset (isClosed_tsupport extended) hSupport
  have hEq : EqOn extended f V := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro z
    change χ x • f x z = f x z
    rw [hOne hx, one_smul]
  refine ⟨hSmooth, hCompact, hSupport.trans hJU, hEq, ?_⟩
  intro x hx
  have hNear : extended =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hEq hy
  exact hNear.fderiv_eq

run_cmd recordBoundary "COMPACT_EXTENSION_AND_FULL_DERIVATIVE_END"

theorem original_local_dirac_coefficients_compact_extension :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let M := C →L[ℂ] C;
    ∀ (U K : Set E4), IsOpen U → IsCompact K → K ⊆ U →
      ∃ V : Set E4, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ (A : Fin 4 → E4 → M) (B : E4 → M),
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) U) → ContDiffOn ℝ ∞ B U →
        ∃ (A' : Fin 4 → E4 → M) (B' : E4 → M),
          (∀ i : Fin 4, ContDiff ℝ ∞ (A' i) ∧ HasCompactSupport (A' i) ∧ tsupport (A' i) ⊆ U ∧
            EqOn (A' i) (A i) V ∧ ∀ x ∈ V, fderiv ℝ (A' i) x = fderiv ℝ (A i) x) ∧
          ContDiff ℝ ∞ B' ∧ HasCompactSupport B' ∧ tsupport B' ⊆ U ∧ EqOn B' B V ∧
          ∀ x ∈ V, fderiv ℝ B' x = fderiv ℝ B x := by
  intro C M U K hU hK hKU
  obtain ⟨J, V, χ, hJ, hJU, hV, hKV, hVU, hχ, hOne, hZero⟩ :=
    compact_neighborhood_cutoff K U hK hU hKU
  refine ⟨V, hV, hKV, hVU, ?_⟩
  intro A B hA hB
  refine ⟨(fun i x => χ x • A i x), (fun x => χ x • B x), ?_, ?_⟩
  · intro i
    exact smooth_compact_coefficient hU hJ hJU hV χ hχ hOne hZero (A i) (hA i)
  · exact smooth_compact_coefficient hU hJ hJU hV χ hχ hOne hZero B hB

run_cmd recordBoundary "ALL_DIRAC_COEFFICIENTS_SAME_NEIGHBORHOOD_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDiracCoefficientExtension

set_option linter.ambiguousOpen false
