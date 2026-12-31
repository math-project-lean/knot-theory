import KnotHolonomy.ProofExecution20261113.S4ActualPhysicalGaussianCutoffPatch
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalAngularCutoffInNativeNormalChart

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B684:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f0a87e55aae9_B684_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B684" then
    IO.FS.withFile "B684_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem the_same_native_normal_chart_has_a_compact_smooth_cutoff_with_exact_angular_annulus :
    ∀ (c : Bool) (y₀ : E4) (r R : ℝ), 0 < r → 0 < R →
    let p := sphereMap c;
    let Z := E4 × E4;
    let angle := fun (w : Z) => InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5);
    let φ := fun (w : Z) => (angle w) ^ 2 / 4;
    let Y := Metric.ball y₀ R;
    let Ω := Metric.ball (0 : E4) r ×ˢ Y;
    ∀ (S : Z → Z) (V : Set Z),
      V = S '' Ω → IsOpen V →
      ContDiffOn ℝ ∞ S Ω → ContDiffOn ℝ ∞ φ V →
      (∀ z ∈ Ω, (S z).2 = z.2 ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) →
      (∀ y ∈ Y, S (0,y) = (y,y)) →
    ∀ (a : ℝ), 0 < a → a < r →
    let ε := a ^ 2 / 16;
    let Q := Metric.closedBall (0 : E4) a ×ˢ Metric.closedBall y₀ (R / 2);
    let K := S '' Q;
    let Bnd := {w ∈ K | ε ≤ φ w};
    ∃ (cy : ContDiffBump y₀) (cx : ContDiffBump (0 : ℝ)),
      cy.rIn = R / 4 ∧ cy.rOut = R / 2 ∧ cx.rIn = ε ∧ cx.rOut = a ^ 2 / 4 ∧
      let χ : Z → ℝ := fun w => by
        classical
        exact if w ∈ V then cy w.2 * cx (φ w) else 0;
      IsCompact K ∧ K ⊆ V ∧ Bnd ⊆ K ∧ 0 < a ∧ 0 < ε ∧
      (∀ w ∈ K, angle w ≤ a) ∧
      (∀ w ∈ Bnd, ε ≤ φ w) ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K ∧
      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
      (∀ w, w ∉ Bnd → (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) ∧
      ∀ y ∈ Metric.ball y₀ (R / 4), (y,y) ∈ K ∧ χ (y,y) = 1 := by
  classical
  intro c y₀ r R _hr hR p Z angle φ Y Ω S V hV hOpen hS hφ hPhase hDiag a ha har ε Q K Bnd
  have hRhalf : R / 2 < R := by linarith
  have hQuarterHalf : R / 4 < R / 2 := by linarith
  have hε : 0 < ε := by
    change 0 < a ^ 2 / 16
    positivity
  have hRadii : ε < a ^ 2 / 4 := by
    change a ^ 2 / 16 < a ^ 2 / 4
    nlinarith [sq_pos_of_pos ha]
  let cy : ContDiffBump y₀ := ⟨R / 4, R / 2, by positivity, hQuarterHalf⟩
  let cx : ContDiffBump (0 : ℝ) := ⟨ε, a ^ 2 / 4, hε, hRadii⟩
  refine ⟨cy, cx, rfl, rfl, rfl, rfl, ?_⟩
  intro χ
  run_tac do liftM (recordBoundary "EXACT_BUMPS")
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.1).trans_lt har)
    · exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.2).trans_lt hRhalf)
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : E4) a).prod (isCompact_closedBall y₀ (R / 2))).image_of_continuousOn
      (hS.continuousOn.mono hQΩ)
  have hKV : K ⊆ V := by
    rw [hV]
    exact image_mono hQΩ
  have hAngleNonneg (w : Z) : 0 ≤ angle w := InnerProductGeometry.angle_nonneg _ _
  have hφNonneg (w : Z) : 0 ≤ φ w := by
    change 0 ≤ angle w ^ 2 / 4
    positivity
  have hAngle (w : Z) (hw : w ∈ K) : angle w ≤ a := by
    obtain ⟨z, hz, rfl⟩ := hw
    have h := (hPhase z (hQΩ hz)).2
    change angle (S z) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4 at h
    have hs : angle (S z) ^ 2 = ‖z.1‖ ^ 2 := by linarith
    rw [(sq_eq_sq₀ (hAngleNonneg (S z)) (norm_nonneg z.1)).mp hs]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hSupport : Function.support χ ⊆ K := by
    intro w hw
    have hwV : w ∈ V := by
      by_contra h
      exact hw (by simp only [χ, h, ite_false])
    have hFactors : cy w.2 ≠ 0 ∧ cx (φ w) ≠ 0 := mul_ne_zero_iff.mp <| by
      simpa only [χ, hwV, ite_true] using (show χ w ≠ 0 from hw)
    have hy : w.2 ∈ Metric.ball y₀ (R / 2) := by
      have h : w.2 ∈ Function.support cy := hFactors.1
      rw [cy.support_eq] at h
      exact h
    have hφOuter : φ w < a ^ 2 / 4 := by
      have h : φ w ∈ Function.support cx := hFactors.2
      rw [cx.support_eq] at h
      have hd := Metric.mem_ball.mp h
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hφNonneg w)] using hd
    have hwImage : w ∈ S '' Ω := hV ▸ hwV
    obtain ⟨z, hz, rfl⟩ := hwImage
    obtain ⟨hSecond, hSquared⟩ := hPhase z hz
    have hzFirst : ‖z.1‖ < a := (sq_lt_sq₀ (norm_nonneg _) ha.le).mp <| by
      rw [hSquared] at hφOuter
      linarith
    have hzSecond : z.2 ∈ Metric.ball y₀ (R / 2) := hSecond ▸ hy
    refine ⟨z, ⟨?_, Metric.ball_subset_closedBall hzSecond⟩, rfl⟩
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hzFirst.le)
  have hTSupport : tsupport χ ⊆ K := closure_minimal hSupport hK.isClosed
  have hZero (w : Z) (hw : w ∉ K) : χ w = 0 := by
    by_contra h
    exact hw (hSupport h)
  have hWithin : ContDiffOn ℝ ∞ χ V := by
    refine ((cy.contDiff.comp_contDiffOn contDiff_snd.contDiffOn).mul
      (cx.contDiff.comp_contDiffOn hφ)).congr ?_
    intro w hw
    simp only [χ, hw, ite_true, Function.comp_apply]
  have hSmooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ V
    · exact hWithin.contDiffAt (hOpen.mem_nhds hw)
    · have hwK : w ∉ K := fun h => hw (hKV h)
      have hNear : ∀ᶠ z in 𝓝 w, z ∉ K := hK.isClosed.isOpen_compl.mem_nhds hwK
      have hGerm : χ =ᶠ[𝓝 w] (fun _ : Z => (0 : ℝ)) :=
        hNear.mono fun z hz => hZero z hz
      exact contDiffAt_const.congr_of_eventuallyEq hGerm
  run_tac do liftM (recordBoundary "COMPACT_IMAGE_SUPPORT_AND_SMOOTHNESS")
  have hUnitInterval (w : Z) : 0 ≤ χ w ∧ χ w ≤ 1 := by
    by_cases hw : w ∈ V
    · simp only [χ, hw, ite_true]
      refine ⟨mul_nonneg cy.nonneg cx.nonneg, ?_⟩
      calc
        cy w.2 * cx (φ w) ≤ (1 : ℝ) * 1 :=
          mul_le_mul cy.le_one cx.le_one cx.nonneg zero_le_one
        _ = 1 := one_mul 1
    · simp only [χ, hw, ite_false, le_refl, zero_le_one, and_self]
  have hXOne (w : Z) (hw : φ w ≤ ε) : cx (φ w) = 1 := by
    apply cx.one_of_mem_closedBall
    exact Metric.mem_closedBall.mpr (by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hφNonneg w)] using hw)
  have hSlice (w : Z) (hw : w ∉ Bnd) :
      (fun x : E4 => χ (x, w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w) := by
    let line : E4 → Z := fun x => (x, w.2)
    have hLine : Continuous line := continuous_id.prodMk continuous_const
    by_cases hwK : w ∈ K
    · have hwV : w ∈ V := hKV hwK
      have hlt : φ w < ε := lt_of_not_ge (fun h => hw ⟨hwK, h⟩)
      have hNearV : ∀ᶠ x in 𝓝 w.1, line x ∈ V :=
        (hLine.tendsto w.1).eventually (hOpen.mem_nhds hwV)
      have hφAt : ContinuousAt φ w := hφ.continuousOn.continuousAt (hOpen.mem_nhds hwV)
      have hLineAt : Tendsto line (𝓝 w.1) (𝓝 w) := hLine.tendsto w.1
      have hφLine : Tendsto (φ ∘ line) (𝓝 w.1) (𝓝 (φ w)) := hφAt.tendsto.comp hLineAt
      have hφBelow : ∀ᶠ z in 𝓝 (φ w), z < ε := isOpen_Iio.mem_nhds hlt
      have hNearφ : ∀ᶠ x in 𝓝 w.1, φ (line x) < ε := hφLine.eventually hφBelow
      filter_upwards [hNearV, hNearφ] with x hxV hxφ
      have hxOne := hXOne (line x) hxφ.le
      have hwOne := hXOne w hlt.le
      change χ (line x) = χ w
      simp only [χ, hxV, hwV, ite_true, hxOne, hwOne, mul_one, line]
    · have hNearK : ∀ᶠ x in 𝓝 w.1, line x ∉ K :=
        (hLine.tendsto w.1).eventually (hK.isClosed.isOpen_compl.mem_nhds hwK)
      filter_upwards [hNearK] with x hx
      exact (hZero (line x) hx).trans (hZero w hwK).symm
  refine ⟨hK, hKV, fun _ hw => hw.1, ha, hε, hAngle, fun _ hw => hw.2,
    hSmooth, hTSupport, hUnitInterval, hSlice, ?_⟩
  intro y hy
  have hyY : y ∈ Y :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans (hQuarterHalf.trans hRhalf))
  have hQdiag : (0, y) ∈ Q := by
    refine ⟨Metric.mem_closedBall.mpr (by simpa only [dist_self] using ha.le), ?_⟩
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).trans hQuarterHalf).le
  have hKdiag : (y, y) ∈ K := ⟨(0, y), hQdiag, hDiag y hyY⟩
  have hφDiag : φ (y, y) = 0 := by
    have h := (hPhase (0, y) (hQΩ hQdiag)).2
    rw [hDiag y hyY] at h
    simpa using h
  have hyOne : cy y = 1 := cy.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hxOne := hXOne (y, y) (hφDiag.trans_le hε.le)
  refine ⟨hKdiag, ?_⟩
  have hVdiag := hKV hKdiag
  run_tac do liftM (recordBoundary "EXACT_ANNULUS_AND_INNER_DIAGONAL")
  simp only [χ, hVdiag, ite_true, hyOne, hxOne, mul_one]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalAngularCutoffInNativeNormalChart
