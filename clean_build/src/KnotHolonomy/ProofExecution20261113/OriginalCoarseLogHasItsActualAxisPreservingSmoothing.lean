import KnotHolonomy.FullContracts20261013.ASDAdjoint
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section

open Set
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseLogHasItsActualAxisPreservingSmoothing

def ExpectedWholeB2679 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let A := ASDAdjoint.AdjointModel
  ∀ (K U Z F : Set E) (retract : E → E) (log : E → A)
    (cartan : A →L[ℝ] A) (χ η : E → ℝ) (r ε : ℝ),
    IsCompact K → IsOpen U → K ⊆ U → Z ⊆ K → F ⊆ K →
    ContinuousOn log U → ContDiff ℝ ∞ retract → ContDiff ℝ ∞ χ → ContDiff ℝ ∞ η →
    (∀ z ∈ Z, retract z = z ∧ χ z = 1) →
    (∀ x ∈ K, χ x ≠ 0 → retract x ∈ Z) →
    (∀ x ∈ K, 0 ≤ χ x ∧ χ x ≤ 1 ∧ 0 ≤ η x ∧ η x ≤ 1) →
    (∀ x ∈ F, η x = 0) →
    (∀ x ∈ K, η x • log x = log x) →
    (∀ a : A, cartan (cartan a) = cartan a) →
    (∀ z ∈ Z, cartan (log z) = log z) →
    0 < ε → ε ≤ r / 2 → (∀ x ∈ K, ‖log x‖ ≤ r / 2) →
    ∃ smooth : E → A,
      ContDiff ℝ ∞ smooth ∧
      (∀ x ∈ K, ‖smooth x - log x‖ < ε) ∧
      (∀ z ∈ Z, cartan (smooth z) = smooth z) ∧
      (∀ x ∈ F, smooth x = 0) ∧
      let path : ℝ × E → A := fun p => (1 - p.1) • log p.2 + p.1 • smooth p.2
      ContinuousOn path (Set.Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ x, path (0, x) = log x ∧ path (1, x) = smooth x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K,
        ‖path (t, x) - log x‖ < ε ∧ ‖path (t, x)‖ < r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Z, cartan (path (t, z)) = path (t, z)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ F, path (t, x) = 0)

open Filter

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev ChartSpace := EuclideanSpace ℝ (Fin 4)
private abbrev A := ASDAdjoint.AdjointModel

private theorem compact_log_approximation {K U : Set ChartSpace} {log : ChartSpace → A}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hLog : ContinuousOn log U)
    (d : ℝ) (hd : 0 < d) :
    ∃ S : ChartSpace → A, ContDiff ℝ ∞ S ∧ ∀ x ∈ K, ‖S x - log x‖ < d := by
  obtain ⟨ρ, hρ, hThick⟩ := hK.exists_cthickening_subset_open hU hKU
  let V := Metric.thickening ρ K
  have hV : IsOpen V := Metric.isOpen_thickening
  have hVc : closure V ⊆ Metric.cthickening ρ K :=
    closure_minimal (Metric.thickening_subset_cthickening ρ K) Metric.isClosed_cthickening
  have hKV : K ⊆ V := Metric.self_subset_thickening hρ K
  obtain ⟨bump, hBumpV, hBumpK, _⟩ := exists_tsupport_one_of_isOpen_isClosed hV
    (hK.cthickening.of_isClosed_subset isClosed_closure hVc) hK.isClosed hKV
  let G (x : ChartSpace) := bump x • log x
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ U
    · exact bump.continuous.continuousAt.smul (hLog.continuousAt (hU.mem_nhds hx))
    · have hxt : x ∉ tsupport bump := fun htx =>
        hx (hThick (hVc (subset_closure (hBumpV htx))))
      have hz : G =ᶠ[𝓝 x] (fun _ => (0 : A)) := by
        filter_upwards [(isClosed_tsupport bump).isOpen_compl.mem_nhds hxt] with y hy
        have hBumpy : bump y = 0 := by
          by_contra hne
          exact hy (subset_tsupport bump hne)
        simp [G, hBumpy]
      exact continuousAt_const.congr hz.symm
  have hGK (x : ChartSpace) (hx : x ∈ K) : G x = log x := by
    have hBumpx : bump x = 1 := hBumpK hx
    simp [G, hBumpx]
  have hUG : UniformContinuousOn G (Metric.cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.mp hUG (d / 2) (half_pos hd)
  obtain ⟨S, hS, hErr⟩ := hG.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨S, hS, fun x hx => ?_⟩
  rw [← hGK x hx, ← dist_eq_norm]
  refine (hErr x (d / 2) (fun y hy => ?_)).trans_lt (half_lt_self hd)
  rw [Metric.mem_ball, lt_min_iff] at hy
  exact (hgδ y (Metric.mem_cthickening_of_dist_le _ x _ _ hx hy.1.le)
    x (Metric.self_subset_cthickening _ hx) hy.2).le

/-- Remove the retracted off-Cartan part under the original axis cutoff,
then retain the original outer cutoff through the log homotopy. -/
theorem the_same_coarse_log_has_its_actual_axis_preserving_smoothing :
    ExpectedWholeB2679 := by
  intro K U Z F retract log cartan χ η r ε hK hU hKU hZK hFK hLog hRetract hχ hη
    hRetAxis hRetInto hRange hηZero hηLog hIdem hAxisLog hε hεr hRad
  let off : A →L[ℝ] A := ContinuousLinearMap.id ℝ A - cartan
  let d : ℝ := ε / (2 + ‖off‖)
  have hDen : 0 < 2 + ‖off‖ := by positivity
  have hd : 0 < d := div_pos hε hDen
  obtain ⟨S, hS, hSnear⟩ := compact_log_approximation hK hU hKU hLog d hd
  let smooth (x : ChartSpace) : A := η x • (S x - χ x • off (S (retract x)))
  have hSmooth : ContDiff ℝ ∞ smooth :=
    hη.smul (hS.sub (hχ.smul (off.contDiff.comp (hS.comp hRetract))))
  have hCorr (x : ChartSpace) (hx : x ∈ K) : ‖χ x • off (S (retract x))‖ ≤ ‖off‖ * d := by
    by_cases h₀ : χ x = 0
    · rw [h₀, zero_smul, norm_zero]
      exact mul_nonneg (norm_nonneg _) hd.le
    have ht : retract x ∈ Z := hRetInto x hx h₀
    have hOffLog : off (log (retract x)) = 0 := by
      change log (retract x) - cartan (log (retract x)) = 0
      rw [hAxisLog _ ht, sub_self]
    have hOffS : off (S (retract x)) = off (S (retract x) - log (retract x)) := by
      rw [map_sub, hOffLog, sub_zero]
    rw [norm_smul, Real.norm_of_nonneg (hRange x hx).1]
    calc
      _ ≤ ‖off (S (retract x))‖ := mul_le_of_le_one_left (norm_nonneg _) (hRange x hx).2.1
      _ = ‖off (S (retract x) - log (retract x))‖ := congrArg norm hOffS
      _ ≤ ‖off‖ * ‖S (retract x) - log (retract x)‖ := off.le_opNorm _
      _ ≤ ‖off‖ * d := mul_le_mul_of_nonneg_left (hSnear _ (hZK ht)).le (norm_nonneg _)
  have hNear (x : ChartSpace) (hx : x ∈ K) : ‖smooth x - log x‖ < ε := by
    have hDiff : smooth x - log x =
        η x • ((S x - log x) - χ x • off (S (retract x))) := by
      simp only [smooth, smul_sub, hηLog x hx]
      exact sub_right_comm _ _ _
    rw [hDiff, norm_smul, Real.norm_of_nonneg (hRange x hx).2.2.1]
    calc
      _ ≤ ‖(S x - log x) - χ x • off (S (retract x))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hRange x hx).2.2.2
      _ ≤ ‖S x - log x‖ + ‖χ x • off (S (retract x))‖ := norm_sub_le _ _
      _ ≤ d + ‖off‖ * d := add_le_add (hSnear x hx).le (hCorr x hx)
      _ < (2 + ‖off‖) * d := by nlinarith only [hd]
      _ = ε := by
        rw [mul_comm, show d = ε / (2 + ‖off‖) from rfl, div_mul_cancel₀ _ hDen.ne']
  have hFixed (z : ChartSpace) (hz : z ∈ Z) : cartan (smooth z) = smooth z := by
    obtain ⟨hRetractz, hχz⟩ := hRetAxis z hz
    have hVal : smooth z = η z • cartan (S z) := by
      dsimp only [smooth]
      rw [hRetractz, hχz, one_smul]
      change η z • (S z - (S z - cartan (S z))) = _
      rw [sub_sub_cancel]
    rw [hVal, map_smul, hIdem]
  have hZero (x : ChartSpace) (hx : x ∈ F) : smooth x = 0 := by
    simp only [smooth, hηZero x hx, zero_smul]
  have hLogZero (x : ChartSpace) (hx : x ∈ F) : log x = 0 := by
    simpa only [hηZero x hx, zero_smul] using (hηLog x (hFK hx)).symm
  let path : ℝ × ChartSpace → A := fun p => (1 - p.1) • log p.2 + p.1 • smooth p.2
  refine ⟨smooth, hSmooth, hNear, hFixed, hZero, ?_, ?_, ?_, ?_, ?_⟩
  · have hMaps : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ K) U :=
      fun _ hp => hKU hp.2
    have hL : ContinuousOn (fun p : ℝ × ChartSpace => log p.2) (Icc (0 : ℝ) 1 ×ˢ K) :=
      hLog.comp continuous_snd.continuousOn hMaps
    have hS' : Continuous (fun p : ℝ × ChartSpace => smooth p.2) :=
      hSmooth.continuous.comp continuous_snd
    have hCoeff : Continuous (fun p : ℝ × ChartSpace => 1 - p.1) :=
      continuous_const.sub continuous_fst
    exact (hCoeff.continuousOn.smul hL).add (continuous_fst.continuousOn.smul hS'.continuousOn)
  · intro x
    constructor <;> simp
  · intro t ht x hx
    have hDiff : path (t, x) - log x = t • (smooth x - log x) := by
      change (1 - t) • log x + t • smooth x - log x = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hDist : ‖path (t, x) - log x‖ < ε := by
      rw [hDiff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hNear x hx)
    have hNorm := norm_add_le (path (t, x) - log x) (log x)
    rw [sub_add_cancel] at hNorm
    exact ⟨hDist, by linarith [hRad x hx]⟩
  · intro t _ z hz
    change cartan ((1 - t) • log z + t • smooth z) = _
    rw [map_add, map_smul, map_smul, hAxisLog z hz, hFixed z hz]
  · intro t _ x hx
    simp only [hLogZero x hx, hZero x hx, smul_zero, add_zero]

end KnotHolonomy.ProofExecution20261113.OriginalCoarseLogHasItsActualAxisPreservingSmoothing
