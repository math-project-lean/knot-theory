import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndChartMetricControlsTheSameOffAxisTransition

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1294:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_04eb9ea34c17_B1294_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let Bil := V →L[ℝ] V →L[ℝ] ℝ;
∀ (K L : Set V), IsCompact K → IsCompact L →
  ∀ (g h : V → Bil), ContinuousOn g K → ContinuousOn h L →
    (∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < g x v v) →
    (∀ y ∈ L, ∀ v : V, v ≠ 0 → 0 < h y v v) →
    ∃ (B lo hi : ℝ), 0 < B ∧ 0 < lo ∧ lo ≤ hi ∧
      ∀ (σ : OpenPartialHomeomorph V V) (W : Set V),
        IsOpen W → W ⊆ K → W ⊆ σ.source → MapsTo σ W L →
        ContDiffOn ℝ ∞ σ σ.source → ContDiffOn ℝ ∞ σ.symm σ.target →
        (∀ x ∈ W, ∀ v w : V,
          g x v w = h (σ x) (fderiv ℝ (fun y : V => σ y) x v)
            (fderiv ℝ (fun y : V => σ y) x w)) →
        ∀ x ∈ W,
          ‖fderiv ℝ (fun y : V => σ y) x‖ ≤ B ∧
          ‖fderiv ℝ (fun y : V => σ.symm y) (σ x)‖ ≤ B ∧
          lo ≤ |LinearMap.det (fderiv ℝ (fun y : V => σ y) x).toLinearMap| ∧
          |LinearMap.det (fderiv ℝ (fun y : V => σ y) x).toLinearMap| ≤ hi

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev E4 := Model 4
private abbrev Bilinear := E4 →L[ℝ] E4 →L[ℝ] ℝ

private theorem compact_quadratic_bounds {K : Set E4} (hK : IsCompact K)
    (g : E4 → Bilinear) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, ∀ v : E4, v ≠ 0 → 0 < g x v v) :
    ∃ (m M : ℝ), 0 < m ∧ 0 < M ∧
      ∀ x ∈ K, ∀ v : E4, m * ‖v‖^2 ≤ g x v v ∧ g x v v ≤ M * ‖v‖^2 := by
  let Q := K ×ˢ Metric.sphere (0 : E4) 1
  let f (p : E4 × E4) := g p.1 p.2 p.2
  have hQ : IsCompact Q := hK.prod (isCompact_sphere _ _)
  have hF : ContinuousOn f Q :=
    ((hg.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hunit {p : E4 × E4} (h : p ∈ Q) : ‖p.2‖ = 1 := by
    have hs : p.2 ∈ Metric.sphere (0 : E4) 1 := h.2
    simpa only [Metric.mem_sphere, dist_zero_right] using hs
  have hFP (p : E4 × E4) (h : p ∈ Q) : 0 < f p := by
    apply hp p.1 h.1
    intro he
    have hu := hunit h
    rw [he,norm_zero] at hu
    exact zero_ne_one hu
  have hExt : ∃ (m M : ℝ), 0 < m ∧ 0 < M ∧ ∀ p ∈ Q, m ≤ f p ∧ f p ≤ M := by
    by_cases hq : Q.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hq hF
      obtain ⟨q,hq',hmax⟩ := hQ.exists_isMaxOn hq hF
      exact ⟨_,_,hFP p hp,hFP q hq',fun x hx => ⟨hmin hx,hmax hx⟩⟩
    · exact ⟨1,1,zero_lt_one,zero_lt_one,fun x hx => (hq ⟨x,hx⟩).elim⟩
  obtain ⟨m,M,hm,hM,hExt⟩ := hExt
  refine ⟨m,M,hm,hM,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp
  · let z : E4 := ‖v‖⁻¹ • v
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hz : ‖z‖ = 1 := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hpz : (x,z) ∈ Q := by
      refine ⟨hx,?_⟩
      simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hvz : v = ‖v‖ • z := by
      change v = ‖v‖ • (‖v‖⁻¹ • v)
      rw [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
    have hEval : g x v v = ‖v‖^2 * f (x,z) := by
      calc
        _ = g x (‖v‖ • z) (‖v‖ • z) := congrArg₂ (fun u w : E4 => g x u w) hvz hvz
        _ = _ := by
          change g x (‖v‖ • z) (‖v‖ • z) = ‖v‖^2 * g x z z
          simp only [map_smul, smul_apply, smul_eq_mul]
          ring
    rw [hEval]
    constructor
    · simpa only [mul_comm m] using mul_le_mul_of_nonneg_left (hExt (x,z) hpz).1 (sq_nonneg ‖v‖)
    · simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (hExt (x,z) hpz).2 (sq_nonneg ‖v‖)

private theorem quadratic_controls_opNorm (D : E4 →L[ℝ] E4) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (h : ∀ v : E4, m * ‖D v‖^2 ≤ M * ‖v‖^2) :
    ‖D‖ ≤ Real.sqrt (M/m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (div_nonneg hM.le hm.le), div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm (‖D v‖^2) m] using h v)

run_cmd recordBoundary "COMPACT_UNIT_SPHERE_AND_EXACT_QUADRATIC_COMPARISONS"

private abbrev chartD (e : OpenPartialHomeomorph E4 E4) (x : E4) :=
  fderiv ℝ (fun y : E4 => e y) x

private theorem smooth_chart_left_inverse (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {x : E4} (hx : x ∈ e.source) :
    (chartD e.symm (e x)).comp (chartD e x) = ContinuousLinearMap.id ℝ E4 := by
  have hn := (he.differentiableOn (by simp) x hx).differentiableAt (e.open_source.mem_nhds hx)
  have ht := (hi.differentiableOn (by simp) (e x) (e.map_source hx)).differentiableAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hD := ht.hasFDerivAt.comp x hn.hasFDerivAt
  have hG : (fun y : E4 => e.symm (e y)) =ᶠ[𝓝 x] (fun y => y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact hD.fderiv.symm.trans (hG.fderiv_eq.trans (hasFDerivAt_id x).fderiv)

private theorem determinant_on_same_ball (B : ℝ) :
    ∃ hi : ℝ, 1 ≤ hi ∧ ∀ D : E4 →L[ℝ] E4, ‖D‖ ≤ B →
      |LinearMap.det D.toLinearMap| ≤ hi := by
  let Q := Metric.closedBall (0 : E4 →L[ℝ] E4) B
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hdet : Continuous (fun D : E4 →L[ℝ] E4 => |LinearMap.det D.toLinearMap|) :=
    ContinuousLinearMap.continuous_det.abs
  obtain ⟨hi,hh⟩ := hQ.exists_bound_of_continuousOn hdet.continuousOn
  refine ⟨max 1 hi,le_max_left _ _,?_⟩
  intro D hD
  have hq : D ∈ Q := by simpa only [Q,Metric.mem_closedBall,dist_zero_right] using hD
  have hb := hh D hq
  rw [Real.norm_eq_abs,abs_abs] at hb
  exact hb.trans (le_max_right _ _)

private theorem determinant_lower_from_inverse {D L : E4 →L[ℝ] E4}
    (h : L.comp D = ContinuousLinearMap.id ℝ E4) {M : ℝ} (hM : 0 < M)
    (hL : |LinearMap.det L.toLinearMap| ≤ M) : M⁻¹ ≤ |LinearMap.det D.toLinearMap| := by
  have hd := congrArg (fun A : E4 →L[ℝ] E4 => LinearMap.det A.toLinearMap) h
  change LinearMap.det (L.toLinearMap.comp D.toLinearMap) =
    LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) at hd
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have he : |LinearMap.det L.toLinearMap| * |LinearMap.det D.toLinearMap| = 1 := by
    rw [← abs_mul,hd,abs_one]
  rw [← one_div]
  apply (div_le_iff₀ hM).mpr
  calc
    1 = |LinearMap.det L.toLinearMap| * |LinearMap.det D.toLinearMap| := he.symm
    _ ≤ M * |LinearMap.det D.toLinearMap| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    _ = _ := mul_comm _ _

run_cmd recordBoundary "LITERAL_INVERSE_CHAIN_AND_SAME_DETERMINANT_INTERVAL"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_end_metric_identity_controls_the_original_chart_jacobian_uniformly : literalOriginalJudgment := by

  unfold literalOriginalJudgment
  intro V Bil K L hK hL g h hg hh hgPos hhPos
  obtain ⟨mg,Mg,hmg,hMg,hgBounds⟩ := compact_quadratic_bounds hK g hg hgPos
  obtain ⟨mh,Mh,hmh,hMh,hhBounds⟩ := compact_quadratic_bounds hL h hh hhPos
  let B := 1 + Real.sqrt (Mg/mh) + Real.sqrt (Mh/mg)
  have hB : 0 < B := by
    dsimp only [B]
    linarith [Real.sqrt_nonneg (Mg/mh),Real.sqrt_nonneg (Mh/mg)]
  have hBf : Real.sqrt (Mg/mh) ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (Mh/mg)]
  have hBi : Real.sqrt (Mh/mg) ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (Mg/mh)]
  obtain ⟨hi,hhi,hDet⟩ := determinant_on_same_ball B
  have hhi' : 0 < hi := zero_lt_one.trans_le hhi
  have hlo : hi⁻¹ ≤ hi := by
    rw [← one_div]
    apply (div_le_iff₀ hhi').mpr
    simpa only [one_mul] using mul_le_mul hhi hhi zero_le_one hhi'.le
  refine ⟨B,hi⁻¹,hi,hB,inv_pos.mpr hhi',hlo,?_⟩
  intro σ W _hOpen hWK hWS hWL hs hInv hG x hx
  let D := chartD σ x
  let I := chartD σ.symm (σ x)
  have hLeft : I.comp D = ContinuousLinearMap.id ℝ E4 :=
    smooth_chart_left_inverse σ hs hInv (hWS hx)
  have hRight : D.comp I = ContinuousLinearMap.id ℝ E4 := by
    have hs' : ContDiffOn ℝ ∞ σ.symm.symm σ.symm.target := by
      simpa only [OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target] using hs
    have hR := smooth_chart_left_inverse σ.symm hInv hs' (σ.map_source (hWS hx))
    simpa only [OpenPartialHomeomorph.symm_symm, σ.left_inv (hWS hx)] using hR
  have hComp (v : V) : D (I v) = v := congrArg (fun A : E4 →L[ℝ] E4 => A v) hRight
  have hX := hWK hx
  have hY := hWL hx
  have hForward : ‖D‖ ≤ B := by
    apply (quadratic_controls_opNorm D hmh hMg ?_).trans hBf
    intro v
    calc
      _ ≤ h (σ x) (D v) (D v) := (hhBounds _ hY (D v)).1
      _ = g x v v := (hG x hx v v).symm
      _ ≤ _ := (hgBounds x hX v).2
  have hBackward : ‖I‖ ≤ B := by
    apply (quadratic_controls_opNorm I hmg hMh ?_).trans hBi
    intro v
    calc
      _ ≤ g x (I v) (I v) := (hgBounds x hX (I v)).1
      _ = h (σ x) (D (I v)) (D (I v)) := hG x hx (I v) (I v)
      _ = h (σ x) v v := by rw [hComp]
      _ ≤ _ := (hhBounds _ hY v).2
  exact ⟨hForward,hBackward,determinant_lower_from_inverse hLeft hhi' (hDet I hBackward),hDet D hForward⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_end_metric_identity_controls_the_original_chart_jacobian_uniformly

end KnotHolonomy.ProofExecution20261113.OriginalASDEndChartMetricControlsTheSameOffAxisTransition
