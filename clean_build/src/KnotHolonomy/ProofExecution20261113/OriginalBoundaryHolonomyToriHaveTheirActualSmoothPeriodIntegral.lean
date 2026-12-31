import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualFiniteInverseSheets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set Filter Function Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral

universe u

private def periodCutoff (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

private theorem periodCutoff_smooth : ContDiff ℝ ∞ periodCutoff := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t + 1) := contDiff_id.add contDiff_const
  exact (Real.smoothTransition.contDiff.comp h).sub Real.smoothTransition.contDiff

private theorem periodCutoff_range (t : ℝ) : periodCutoff t ∈ Icc (0 : ℝ) 1 := by
  unfold periodCutoff
  refine ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)), ?_⟩
  exact (sub_le_self _ (Real.smoothTransition.nonneg t)).trans (Real.smoothTransition.le_one _)

private theorem periodCutoff_zero (t : ℝ) (ht : t ≤ -1 ∨ 1 ≤ t) : periodCutoff t = 0 := by
  unfold periodCutoff
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [ht]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [ht]), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith only [ht]),
      Real.smoothTransition.one_of_one_le ht, sub_self]

private theorem periodCutoff_support : tsupport periodCutoff ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact ⟨le_of_not_gt fun h => ht (periodCutoff_zero t (Or.inl h.le)),
    le_of_not_gt fun h => ht (periodCutoff_zero t (Or.inr h.le))⟩

private theorem periodCutoff_compact : HasCompactSupport periodCutoff :=
  isCompact_Icc.of_isClosed_subset isClosed_closure periodCutoff_support

private theorem periodCutoff_partition (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    periodCutoff t + periodCutoff (t - 1) = 1 := by
  unfold periodCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
    show t - 1 + 1 = t by ring, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.2)]
  ring

private theorem cutoff_integral (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : ℝ → V) (hf : Periodic f 1) (hfI : IntegrableOn f (Icc (-1 : ℝ) 1)) :
    Integrable (fun t => periodCutoff t • f t) ∧
      (∫ t : ℝ, periodCutoff t • f t) = ∫ t in Icc (0 : ℝ) 1, f t := by
  let g : ℝ → V := fun t => periodCutoff t • f t
  have hSupport : support g ⊆ Ioc (-1 : ℝ) 1 := by
    intro t ht
    refine ⟨lt_of_not_ge fun h => ht ?_, le_of_not_gt fun h => ht ?_⟩
    · simp only [g, periodCutoff_zero t (Or.inl h), zero_smul]
    · simp only [g, periodCutoff_zero t (Or.inr h.le), zero_smul]
  have hgOn : IntegrableOn g (Icc (-1 : ℝ) 1) :=
    hfI.bdd_smul 1 periodCutoff_smooth.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (periodCutoff_range t).1]; exact (periodCutoff_range t).2)
  have hg : Integrable g := by
    have he : (Icc (-1 : ℝ) 1).indicator g = g := indicator_eq_self.2 (hSupport.trans Ioc_subset_Icc_self)
    rw [← he]
    exact hgOn.integrable_indicator measurableSet_Icc
  have hl : IntervalIntegrable g volume (-1 : ℝ) 0 := hg.intervalIntegrable
  have hr : IntervalIntegrable g volume (0 : ℝ) 1 := hg.intervalIntegrable
  have htr : IntervalIntegrable (fun t => g (t - 1)) volume (0 : ℝ) 1 := by
    have h := hl.comp_sub_right 1
    norm_num at h
    exact h
  have htrInt : (∫ t in (0 : ℝ)..1, g (t - 1)) = ∫ t in (-1 : ℝ)..0, g t := by
    simpa only [zero_sub, sub_self] using intervalIntegral.integral_comp_sub_right (a := 0) (b := 1) g 1
  refine ⟨hg, ?_⟩
  change (∫ t : ℝ, g t) = _
  calc
    _ = ∫ t in (-1 : ℝ)..1, g t := (intervalIntegral.integral_eq_integral_of_support_subset hSupport).symm
    _ = (∫ t in (-1 : ℝ)..0, g t) + (∫ t in (0 : ℝ)..1, g t) :=
      (intervalIntegral.integral_add_adjacent_intervals hl hr).symm
    _ = (∫ t in (0 : ℝ)..1, g t) + (∫ t in (0 : ℝ)..1, g (t - 1)) := by rw [htrInt, add_comm]
    _ = ∫ t in (0 : ℝ)..1, (g t + g (t - 1)) := (intervalIntegral.integral_add hr htr).symm
    _ = ∫ t in (0 : ℝ)..1, f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change periodCutoff t • f t + periodCutoff (t - 1) • f (t - 1) = f t
      rw [hf.sub_eq, ← add_smul, periodCutoff_partition t ht, one_smul]
    _ = ∫ t in Icc (0 : ℝ) 1, f t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]


private abbrev X := ℝ × ℂ
private abbrev IX := 𝓘(ℝ, X)
private abbrev IY := 𝓡 3

private def diskStrip : Set X := {z : X | ‖z.2‖ < 1}

private def translate : X ≃ₜ X := Homeomorph.addRight (1, 0)

private theorem translate_apply (z : X) : translate z = (z.1 + 1, z.2) := by
  rcases z with ⟨t, c⟩
  change (t + 1, c + 0) = (t + 1, c)
  simp

private theorem translate_symm_smooth : ContMDiff IX IX ∞ (translate.symm : X → X) := by
  have h : ContDiff ℝ ∞ (fun z : X => z + (-((1, 0) : X))) :=
    contDiff_id.add contDiff_const
  rw [translate, Homeomorph.addRight_symm, Homeomorph.coe_addRight]
  exact h.contMDiff

private def translateSheet {K : Representative} (H : OpenPartialHomeomorph X (Complement K)) :
    OpenPartialHomeomorph X (Complement K) := translate.toOpenPartialHomeomorph.trans H

private theorem translateSheet_source {K : Representative}
    (H : OpenPartialHomeomorph X (Complement K)) :
    (translateSheet H).source = translate ⁻¹' H.source := by
  rw [translateSheet, OpenPartialHomeomorph.trans_source]
  change univ ∩ (translate ⁻¹' H.source) = _
  exact univ_inter _

private theorem translateSheet_target {K : Representative}
    (H : OpenPartialHomeomorph X (Complement K)) :
    (translateSheet H).target = H.target := by
  rw [translateSheet, OpenPartialHomeomorph.trans_target]
  change H.target ∩ (H.symm ⁻¹' (univ : Set X)) = _
  rw [preimage_univ, inter_univ]

private structure Sheet (K : Representative) (q : X → Complement K) where
  homeo : OpenPartialHomeomorph X (Complement K)
  patch : Set X
  open_patch : IsOpen patch
  compact_closure : IsCompact (closure patch)
  closure_subset : closure patch ⊆ homeo.source
  source_inside : homeo.source ⊆ diskStrip
  value : EqOn homeo q homeo.source
  smooth_forward : ContMDiffOn IX IY ∞ q homeo.source
  smooth_inverse : ContMDiffOn IY IX ∞ homeo.symm homeo.target

private def translated {K : Representative} {q : X → Complement K}
    (hPeriod : ∀ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → q (t + 1, z) = q (t, z))
    (hSmooth : ∀ z ∈ diskStrip, ContMDiffAt IX IY ∞ q z)
    (W : Sheet K q) : Sheet K q := by
  let H := translateSheet W.homeo
  let U := translate ⁻¹' W.patch
  have hC : closure U = translate ⁻¹' closure W.patch := (translate.preimage_closure W.patch).symm
  have hSub : H.source ⊆ diskStrip := by
    intro z hz
    rw [show H.source = translate ⁻¹' W.homeo.source from translateSheet_source W.homeo] at hz
    have h := W.source_inside hz
    change ‖(translate z).2‖ < 1 at h
    change ‖z.2‖ < 1
    simpa only [translate_apply] using h
  refine ⟨H, U, W.open_patch.preimage translate.continuous, ?_, ?_, hSub, ?_, ?_, ?_⟩
  · rw [hC]
    exact translate.isCompact_preimage.mpr W.compact_closure
  · rw [hC, show H.source = translate ⁻¹' W.homeo.source from translateSheet_source W.homeo]
    exact preimage_mono W.closure_subset
  · intro z hz
    have hz' : translate z ∈ W.homeo.source := by
      rw [show H.source = translate ⁻¹' W.homeo.source from translateSheet_source W.homeo] at hz
      exact hz
    have hNorm : ‖z.2‖ < 1 := hSub hz
    change W.homeo (translate z) = q z
    rw [W.value hz', translate_apply]
    exact hPeriod z.1 z.2 hNorm.le
  · exact fun z hz => (hSmooth z (hSub hz)).contMDiffWithinAt
  · rw [show H.target = W.homeo.target from translateSheet_target W.homeo]
    change ContMDiffOn IY IX ∞ ((translate.symm : X → X) ∘ W.homeo.symm) W.homeo.target
    exact translate_symm_smooth.comp_contMDiffOn W.smooth_inverse

private theorem core_or_shift (ρ : ℝ) (z : X)
    (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ) :
    z ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ ∨
      translate z ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ := by
  by_cases h : 0 ≤ z.1
  · exact Or.inl ⟨⟨h, hz.1.2⟩, hz.2⟩
  · right
    rw [translate_apply]
    exact ⟨⟨by linarith only [hz.1.1], by linarith only [lt_of_not_ge h]⟩, hz.2⟩

open private finite_support_fiber from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualFiniteInverseSheets

private theorem enlarged_cover {K : Representative} {q : X → Complement K} (ρ : ℝ)
    (hPeriod : ∀ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → q (t + 1, z) = q (t, z))
    (hSmooth : ∀ z ∈ diskStrip, ContMDiffAt IX IY ∞ q z)
    {n : ℕ} (W : Fin n → Sheet K q)
    (hCov : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ ⊆ ⋃ j, (W j).patch) :
    let enlarged := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph X (Complement K)) (U : Fin n → Set X),
      enlarged ⊆ ⋃ j, U j ∧
      (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧
        closure (U j) ⊆ (H j).source ∧ (H j).source ⊆ diskStrip ∧
        EqOn (H j) q (H j).source ∧ ContMDiffOn IX IY ∞ q (H j).source ∧
        ContMDiffOn IY IX ∞ (H j).symm (H j).target ∧
        (∀ p ∈ (H j).target, q ((H j).symm p) = p) ∧
        ∀ z ∈ (H j).source, (H j).symm (q z) = z) ∧
      ∀ p : Complement K,
        let fiber := {z ∈ enlarged | q z = p}
        fiber.Finite ∧ fiber.ncard ≤ n := by
  classical
  dsimp only
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let W' : Fin (n + n) → Sheet K q :=
    fun k => Sum.elim W (fun j => translated hPeriod hSmooth (W j)) (e k)
  have hC : Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ ⊆ ⋃ k, (W' k).patch := by
    intro z hz
    rcases core_or_shift ρ z hz with hz | hz
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hCov hz)
      refine mem_iUnion.mpr ⟨e.symm (Sum.inl j), ?_⟩
      simpa only [W', e.apply_symm_apply, Sum.elim_inl] using hj
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hCov hz)
      refine mem_iUnion.mpr ⟨e.symm (Sum.inr j), ?_⟩
      simpa only [W', e.apply_symm_apply, Sum.elim_inr, translated, mem_preimage] using hj
  refine ⟨n + n, (fun k => (W' k).homeo), (fun k => (W' k).patch), hC, ?_, ?_⟩
  · intro k
    let w := W' k
    refine ⟨w.open_patch, w.compact_closure, w.closure_subset, w.source_inside, w.value,
      w.smooth_forward, w.smooth_inverse, ?_, ?_⟩
    · intro p hp
      exact (w.value (w.homeo.map_target hp)).symm.trans (w.homeo.right_inv hp)
    · intro z hz
      exact (congrArg w.homeo.symm (w.value hz).symm).trans (w.homeo.left_inv hz)
  · intro p
    apply finite_support_fiber q _ (fun k => (W' k).patch) hC _ p
    intro k x hx y hy hq
    let w := W' k
    have hxs := w.closure_subset (subset_closure hx)
    have hys := w.closure_subset (subset_closure hy)
    exact w.homeo.injOn hxs hys ((w.value hxs).trans (hq.trans (w.value hys).symm))

private theorem original_enlarged_sheets (K : Representative) (P : IntrinsicGenerator K)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (i : Fin P.arity) :
    let core := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    let enlarged := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    let q := P.tori.q i
    q '' enlarged = q '' core ∧ IsCompact (q '' enlarged) ∧
      ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph X (Complement K)) (U : Fin n → Set X),
        enlarged ⊆ ⋃ j, U j ∧
        (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧
          closure (U j) ⊆ (H j).source ∧ (H j).source ⊆ diskStrip ∧
          EqOn (H j) q (H j).source ∧ ContMDiffOn IX IY ∞ q (H j).source ∧
          ContMDiffOn IY IX ∞ (H j).symm (H j).target ∧
          (∀ p ∈ (H j).target, q ((H j).symm p) = p) ∧
          ∀ z ∈ (H j).source, (H j).symm (q z) = z) ∧
        ∀ p : Complement K,
          let fiber := {z ∈ enlarged | q z = p}
          fiber.Finite ∧ fiber.ncard ≤ n := by
  let core : Set X := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
  let enlarged : Set X := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
  let q := P.tori.q i
  change q '' enlarged = q '' core ∧ IsCompact (q '' enlarged) ∧ _
  obtain ⟨hCompact, hPeriodOnCore, n, H, U, hCover, hSheet, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualFiniteInverseSheets.the_same_original_boundary_holonomy_tori_have_their_actual_finite_inverse_sheets K P ρ hρ hρ1 i
  have hEq : q '' enlarged = q '' core := by
    apply Subset.antisymm
    · rintro p ⟨z, hz, rfl⟩
      have hNorm : ‖z.2‖ ≤ ρ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
      obtain ⟨t, ht, hq⟩ := hPeriodOnCore z.1 z.2 hNorm
      exact ⟨(t, z.2), ⟨ht, hz.2⟩, hq.symm⟩
    · exact image_mono (fun z hz => ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hz.1.1, hz.1.2⟩, hz.2⟩)
  refine ⟨hEq, hEq.symm ▸ hCompact, ?_⟩
  let W (j : Fin n) : Sheet K q := by
    obtain ⟨hOu, hCu, hSu, hD, hV, hF, hI, _, _⟩ := hSheet j
    exact ⟨H j, U j, hOu, hCu, hSu, hD, hV, hF, hI⟩
  exact enlarged_cover ρ (fun t z hz => P.tori.periodic i t z hz)
    (fun z hz => P.tori.smooth_at i z.1 z.2 hz.le) W hCover


theorem the_same_original_boundary_holonomy_tori_have_their_actual_smooth_period_integral :
  let ζ := fun t : ℝ => Real.smoothTransition (t + 1) - Real.smoothTransition t
  ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
  (∀ t : ℝ, ζ t ∈ Set.Icc (0 : ℝ) 1) ∧ tsupport ζ ⊆ Set.Icc (-1 : ℝ) 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ζ t + ζ (t - 1) = 1) ∧
  (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : ℝ → V), Function.Periodic f 1 → IntegrableOn f (Set.Icc (-1 : ℝ) 1) →
    Integrable (fun t : ℝ => ζ t • f t) ∧
    (∫ t : ℝ, ζ t • f t) = ∫ t in Set.Icc (0 : ℝ) 1, f t) ∧
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
    let core := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    let enlarged := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ
    ∀ i : Fin P.arity,
      let q := P.tori.q i
      q '' enlarged = q '' core ∧ IsCompact (q '' enlarged) ∧
      ∃ (n : ℕ) (H : Fin n → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
        (U : Fin n → Set (ℝ × ℂ)),
        enlarged ⊆ ⋃ j, U j ∧
        (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧
          closure (U j) ⊆ (H j).source ∧
          (H j).source ⊆ {tz : ℝ × ℂ | ‖tz.2‖ < 1} ∧
          Set.EqOn (H j) q (H j).source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (H j).source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H j).symm (H j).target ∧
          (∀ p ∈ (H j).target, q ((H j).symm p) = p) ∧
          ∀ tz ∈ (H j).source, (H j).symm (q tz) = tz) ∧
        ∀ p : Complement K,
          let fiber := {tz ∈ enlarged | q tz = p}
          fiber.Finite ∧ fiber.ncard ≤ n := by
  dsimp only
  exact ⟨periodCutoff_smooth, periodCutoff_compact, periodCutoff_range, periodCutoff_support,
    periodCutoff_partition, cutoff_integral, original_enlarged_sheets⟩

#print axioms the_same_original_boundary_holonomy_tori_have_their_actual_smooth_period_integral

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSmoothPeriodIntegral
