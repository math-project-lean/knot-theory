import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.S4JointPhysicalRadialCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B659:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if (cwd.parent.bind (fun p => p.fileName)) == some "jobs" then
    IO.FS.withFile ".lake/build/log_8ce55cd793ba_B659_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B659" then
    IO.FS.withFile "B659_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "BEGIN"

private theorem radial_zero (β : ContDiffBump (0 : ℝ)) (s : ℝ) (hs : β.rOut ≤ s ^ 2) :
    β (s ^ 2) = 0 := by
  apply β.zero_of_le_dist
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)] using hs

private theorem radial_one (β : ContDiffBump (0 : ℝ)) (s : ℝ) (hs : s ^ 2 ≤ β.rIn) :
    β (s ^ 2) = 1 := by
  apply β.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg s)] using hs

set_option linter.unusedTactic false in
private theorem construct_cutoff
    (O : Set E4) (y₀ : E4) (r R : ℝ) (hr : 0 < r) (_hR : 0 < R)
    (d : E4 × E4 → ℝ) (hd : ∀ w, 0 ≤ d w)
    (F : E4 × E4 → E4) (Linv : E4 × E4 → E4 × E4) :
    let Z := E4 × E4
    let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ R
    let S := fun (z : Z) => (F z, z.2)
    let V := S '' Ω
    IsOpen V →
    ContDiffOn ℝ ∞ F Ω →
    V = {w : Z | w.2 ∈ Metric.ball y₀ R ∧ d w < r} →
    (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ (d (S z)) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4) →
    ContDiffOn ℝ ∞ Linv V →
    (∀ z ∈ Ω, Linv (S z) = z) →
    (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) →
    ∀ (β : ContDiffBump (0 : ℝ)) (ξ : ContDiffBump y₀),
      β.rOut < r ^ 2 → ξ.rOut < R →
    let radial := fun (s : ℝ) => β (s ^ 2)
    let K := S '' (Metric.closedBall (0 : E4) (Real.sqrt β.rOut) ×ˢ
      Metric.closedBall y₀ ξ.rOut)
    let A := S '' ((Metric.closedBall (0 : E4) (Real.sqrt β.rOut) \
      Metric.ball (0 : E4) (Real.sqrt β.rIn)) ×ˢ Metric.closedBall y₀ ξ.rOut)
    Continuous radial ∧ radial 0 = 1 ∧
    (∀ s : ℝ, 0 ≤ radial s ∧ radial s ≤ 1) ∧
    (∀ s : ℝ, Real.sqrt β.rOut ≤ s → radial s = 0) ∧
    ContDiffOn ℝ ∞ (fun w : Z => (d w) ^ 2) V ∧
    (∀ w ∈ V, (d w) ^ 2 = ‖(Linv w).1‖ ^ 2) ∧
    IsCompact K ∧ K ⊆ V ∧ K ⊆ O ×ˢ O ∧
    IsCompact A ∧ A ⊆ K ∧
    (∀ w ∈ A, β.rIn ≤ (d w) ^ 2 ∧ (d w) ^ 2 ≤ β.rOut) ∧
    ∃ χ : Z → ℝ,
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K ∧
      (∀ w : Z, 0 ≤ χ w ∧ χ w ≤ 1) ∧
      (∀ w ∈ V, χ w = radial (d w) * ξ w.2) ∧
      (∀ w : Z, w ∉ V → χ w = 0) ∧
      (∀ w : Z, w.2 ∈ Metric.closedBall y₀ ξ.rIn →
        (d w) ^ 2 ≤ β.rIn → χ w = 1) ∧
      ∀ w : Z, w ∉ A →
        (fun x : E4 => χ (x, w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w) := by
  intro Z Ω S V hV hF hVexact hPhase hLinv hLeft hRight β ξ hβ hξ radial K A
  have hOutSq : (Real.sqrt β.rOut) ^ 2 = β.rOut := Real.sq_sqrt β.rOut_pos.le
  have hInSq : (Real.sqrt β.rIn) ^ 2 = β.rIn := Real.sq_sqrt β.rIn_pos.le
  have hOut : Real.sqrt β.rOut < r :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) hr.le).mp (hOutSq.symm ▸ hβ)
  have hcY : Metric.closedBall y₀ ξ.rOut ⊆ Metric.ball y₀ R := by
    intro y hy
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hξ)
  let K₀ := Metric.closedBall (0 : E4) (Real.sqrt β.rOut) ×ˢ Metric.closedBall y₀ ξ.rOut
  let A₀ := (Metric.closedBall (0 : E4) (Real.sqrt β.rOut) \
    Metric.ball (0 : E4) (Real.sqrt β.rIn)) ×ˢ Metric.closedBall y₀ ξ.rOut
  have hK₀ (z : Z) (hz : z ∈ K₀) : z ∈ Ω :=
    ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.1).trans_lt hOut), hcY hz.2⟩
  have hA₀ : A₀ ⊆ K₀ := fun _ hz => ⟨hz.1.1, hz.2⟩
  have hS : ContinuousOn S Ω := hF.continuousOn.prodMk continuous_snd.continuousOn
  have hK₀compact : IsCompact K₀ :=
    (isCompact_closedBall (0 : E4) (Real.sqrt β.rOut)).prod (isCompact_closedBall y₀ ξ.rOut)
  have hA₀compact : IsCompact A₀ :=
    ((isCompact_closedBall (0 : E4) (Real.sqrt β.rOut)).diff Metric.isOpen_ball).prod
      (isCompact_closedBall y₀ ξ.rOut)
  have hK : IsCompact K := hK₀compact.image_of_continuousOn (hS.mono hK₀)
  have hA : IsCompact A := hA₀compact.image_of_continuousOn (hS.mono (hA₀.trans hK₀))
  have hKV : K ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hK₀ z hz,rfl⟩
  have hKO : K ⊆ O ×ˢ O := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hPhase z (hK₀ z hz)).1,(hPhase z (hK₀ z hz)).2.1⟩
  have hAK : A ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hA₀ hz,rfl⟩
  have hSquare (w : Z) (hw : w ∈ V) : (d w) ^ 2 = ‖(Linv w).1‖ ^ 2 := by
    have h := (hPhase (Linv w) (hRight w hw).1).2.2
    rw [(hRight w hw).2.1] at h
    linarith
  have hDiffSq : ContDiffOn ℝ ∞ (fun w : Z => (d w) ^ 2) V :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn (contDiff_fst.comp_contDiffOn hLinv)).congr hSquare
  have hABounds (w : Z) (hw : w ∈ A) : β.rIn ≤ (d w) ^ 2 ∧ (d w) ^ 2 ≤ β.rOut := by
    have hW : w ∈ V := hKV (hAK hw)
    obtain ⟨z,hz,rfl⟩ := hw
    have hzO := hK₀ z (hA₀ hz)
    have hAngle := hSquare (S z) hW
    rw [hLeft z hzO] at hAngle
    have hdistOut : ‖z.1‖ ≤ Real.sqrt β.rOut := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp hz.1.1
    have hdistIn : Real.sqrt β.rIn ≤ ‖z.1‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz.1.2
    rw [hAngle]
    exact ⟨hInSq ▸ (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr hdistIn,
      hOutSq ▸ (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hdistOut⟩
  run_tac do liftM (recordBoundary "ACTUAL_INVERSE_DISTANCE_COMPACT_IMAGES_ANNULUS")
  classical
  let g : Z → ℝ := fun w => β ((d w) ^ 2) * ξ w.2
  let χ : Z → ℝ := V.indicator g
  have hOn (w : Z) (hw : w ∈ V) : χ w = radial (d w) * ξ w.2 :=
    indicator_of_mem hw g
  have hOff (w : Z) (hw : w ∉ V) : χ w = 0 :=
    indicator_of_notMem hw g
  have hZero (w : Z) (hw : w ∉ K) : χ w = 0 := by
    by_cases hwV : w ∈ V
    · have hno : Linv w ∉ K₀ := fun hz => hw ⟨Linv w,hz,(hRight w hwV).2.1⟩
      rw [hOn w hwV]
      by_cases h1 : (Linv w).1 ∈ Metric.closedBall (0 : E4) (Real.sqrt β.rOut)
      · have h2 : w.2 ∉ Metric.closedBall y₀ ξ.rOut := by
          intro hy
          exact hno ⟨h1, (hRight w hwV).2.2.symm ▸ hy⟩
        rw [ξ.zero_of_le_dist (not_le.mp (fun h => h2 (Metric.mem_closedBall.mpr h))).le, mul_zero]
      · have hdist : Real.sqrt β.rOut ≤ ‖(Linv w).1‖ := by
          have hd' : Real.sqrt β.rOut < dist (Linv w).1 (0 : E4) :=
            lt_of_not_ge (fun h => h1 (Metric.mem_closedBall.mpr h))
          simpa only [dist_zero_right] using hd'.le
        have ha : β.rOut ≤ (d w) ^ 2 := by
          rw [hSquare w hwV, ← hOutSq]
          exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr hdist
        change β ((d w) ^ 2) * ξ w.2 = 0
        rw [radial_zero β (d w) ha, zero_mul]
    · exact hOff w hwV
  have hSmooth : ContDiff ℝ ∞ χ := by
    have hg : ContDiffOn ℝ ∞ g V :=
      (β.contDiff.comp_contDiffOn hDiffSq).mul
        (ξ.contDiff.comp_contDiffOn contDiff_snd.contDiffOn)
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ K
    · have he := hV.mem_nhds (hKV hw)
      apply (hg.contDiffAt he).congr_of_eventuallyEq
      filter_upwards [he] with w' hw'
      exact hOn w' hw'
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Z => (0 : ℝ)) w).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with w' hw'
      exact hZero w' hw'
  have hSupp : tsupport χ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro w hw
    by_contra h
    exact (Function.mem_support.mp hw) (hZero w h)
  have hBounds (w : Z) : 0 ≤ χ w ∧ χ w ≤ 1 := by
    by_cases hw : w ∈ V
    · rw [hOn w hw]
      refine ⟨mul_nonneg β.nonneg ξ.nonneg, ?_⟩
      calc
        radial (d w) * ξ w.2 ≤ 1 * ξ w.2 := mul_le_mul_of_nonneg_right β.le_one ξ.nonneg
        _ ≤ 1 := by simpa only [one_mul] using (ξ.le_one (x := w.2))
    · rw [hOff w hw]
      norm_num
  have hOne (w : Z) (hy : w.2 ∈ Metric.closedBall y₀ ξ.rIn) (hAngle : (d w) ^ 2 ≤ β.rIn) :
      χ w = 1 := by
    have hInside : d w < r :=
      (sq_lt_sq₀ (hd w) hr.le).mp (hAngle.trans_lt (β.rIn_lt_rOut.trans hβ))
    have hw : w ∈ V := by
      rw [hVexact]
      exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (ξ.rIn_lt_rOut.trans hξ)),hInside⟩
    rw [hOn w hw, ξ.one_of_mem_closedBall hy, mul_one]
    exact radial_one β (d w) hAngle
  run_tac do liftM (recordBoundary "ACTUAL_SMOOTH_ZERO_EXTENSION_AND_GLOBAL_PLATEAU")
  have hFlat (w : Z) (hw : w ∈ V)
      (hi : (Linv w).1 ∈ Metric.ball (0 : E4) (Real.sqrt β.rIn)) : χ w = ξ w.2 := by
    have hi' : ‖(Linv w).1‖ ≤ Real.sqrt β.rIn := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hi).le
    have ha : (d w) ^ 2 ≤ β.rIn := by
      rw [hSquare w hw, ← hInSq]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hi'
    have hb : radial (d w) = 1 := radial_one β (d w) ha
    rw [hOn w hw,hb,one_mul]
  have hGerm (w : Z) (hw : w ∉ A) :
      (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w) := by
    have hSlice : Tendsto (fun x : E4 => (x,w.2)) (𝓝 w.1) (𝓝 w) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    by_cases hwK : w ∈ K
    · have hwV := hKV hwK
      have hInside : (Linv w).1 ∈ Metric.ball (0 : E4) (Real.sqrt β.rIn) := by
        obtain ⟨z,hz,rfl⟩ := hwK
        rw [hLeft z (hK₀ z hz)]
        by_contra hi
        exact hw ⟨z,⟨⟨hz.1,hi⟩,hz.2⟩,rfl⟩
      have hPre : (fun v : Z => (Linv v).1) ⁻¹' Metric.ball (0 : E4) (Real.sqrt β.rIn) ∈ 𝓝 w :=
        (hLinv.continuousOn.continuousAt (hV.mem_nhds hwV)).fst.tendsto
          (Metric.isOpen_ball.mem_nhds hInside)
      filter_upwards [hSlice (hV.mem_nhds hwV), hSlice hPre] with x hxV hxIn
      exact (hFlat (x,w.2) hxV hxIn).trans (hFlat w hwV hInside).symm
    · filter_upwards [hSlice (hK.isClosed.isOpen_compl.mem_nhds hwK)] with x hx
      exact (hZero (x,w.2) hx).trans (hZero w hwK).symm
  refine ⟨β.continuous.comp (continuous_id.pow 2), radial_one β 0 (by simpa using β.rIn_pos.le),
    (fun s => ⟨β.nonneg,β.le_one⟩), ?_, hDiffSq, hSquare, hK, hKV, hKO, hA, hAK, hABounds,
    χ, hSmooth, hSupp, hBounds, hOn, hOff, hOne, hGerm⟩
  intro s hs
  exact radial_zero β s (hOutSq ▸ (sq_le_sq₀ (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hs)).mpr hs)

theorem same_round_radial_cutoff_has_compact_physical_support_and_annular_germs :
    ∀ (c : Bool) (O : Set E4) (y₀ : E4) (r R : ℝ),
      0 < r → 0 < R →
    let Z := E4 × E4
    let p := sphereMap c
    let d := fun (w : Z) => InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)
    let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ R
    ∀ (F : Z → E4) (Linv : Z → Z),
    let S := fun (z : Z) => (F z, z.2)
    let V := S '' Ω
    IsOpen V →
    ContDiffOn ℝ ∞ F Ω →
    V = {w : Z | w.2 ∈ Metric.ball y₀ R ∧ d w < r} →
    (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ (d (S z)) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4) →
    ContDiffOn ℝ ∞ Linv V →
    (∀ z ∈ Ω, Linv (S z) = z) →
    (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) →
    ∀ (β : ContDiffBump (0 : ℝ)) (ξ : ContDiffBump y₀),
      β.rOut < r ^ 2 → ξ.rOut < R →
    let radial := fun (s : ℝ) => β (s ^ 2)
    let K := S '' (Metric.closedBall (0 : E4) (Real.sqrt β.rOut) ×ˢ
      Metric.closedBall y₀ ξ.rOut)
    let A := S '' ((Metric.closedBall (0 : E4) (Real.sqrt β.rOut) \
      Metric.ball (0 : E4) (Real.sqrt β.rIn)) ×ˢ Metric.closedBall y₀ ξ.rOut)
    Continuous radial ∧ radial 0 = 1 ∧
    (∀ s : ℝ, 0 ≤ radial s ∧ radial s ≤ 1) ∧
    (∀ s : ℝ, Real.sqrt β.rOut ≤ s → radial s = 0) ∧
    ContDiffOn ℝ ∞ (fun w : Z => (d w) ^ 2) V ∧
    (∀ w ∈ V, (d w) ^ 2 = ‖(Linv w).1‖ ^ 2) ∧
    IsCompact K ∧ K ⊆ V ∧ K ⊆ O ×ˢ O ∧
    IsCompact A ∧ A ⊆ K ∧
    (∀ w ∈ A, β.rIn ≤ (d w) ^ 2 ∧ (d w) ^ 2 ≤ β.rOut) ∧
    ∃ χ : Z → ℝ,
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K ∧
      (∀ w : Z, 0 ≤ χ w ∧ χ w ≤ 1) ∧
      (∀ w ∈ V, χ w = radial (d w) * ξ w.2) ∧
      (∀ w : Z, w ∉ V → χ w = 0) ∧
      (∀ w : Z, w.2 ∈ Metric.closedBall y₀ ξ.rIn →
        (d w) ^ 2 ≤ β.rIn → χ w = 1) ∧
      ∀ w : Z, w ∉ A →
        (fun x : E4 => χ (x, w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w) := by
  intro c O y₀ r R hr hR Z p d Ω F Linv
  exact construct_cutoff O y₀ r R hr hR d
    (fun w => InnerProductGeometry.angle_nonneg (p w.2 : E5) (p w.1 : E5)) F Linv

run_cmd recordBoundary "SAME_PHYSICAL_CUTOFF_AND_ANNULAR_GERMS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4JointPhysicalRadialCutoff
