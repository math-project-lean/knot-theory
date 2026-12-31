import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1050000000
set_option maxRecDepth 141000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison

theorem coordinate_change_and_its_local_inverse_control_the_same_flat_pushforward_on_any_compact_lift :
  let V := EuclideanSpace ℝ (Fin 4)
    ∀ (O Q : Set V) (F G : V → V), IsOpen O → IsCompact Q → Q ⊆ O →
      ContDiffOn ℝ ∞ F O →
      (∀ z ∈ O, ContDiffAt ℝ ∞ G (F z) ∧ G (F z) = z ∧
        ∀ᶠ y in 𝓝 (F z), F (G y) = y) →
      let μQ := (volume : Measure V).restrict Q
      let σ := (volume : Measure V).restrict (F '' Q)
      IsOpen (F '' O) ∧ IsOpen (F '' interior Q) ∧ InjOn F O ∧
        AEMeasurable F μQ ∧ Measure.map F μQ ≪ σ ∧
        ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ σ ≤ c • Measure.map F μQ := by
  intro V O Q F G hO hQ hQO hF hG μ σ
  have hopen : ∀ S : Set V, IsOpen S → S ⊆ O → IsOpen (F '' S) := by
    intro S hS hSO
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hg, hgf, hfg⟩ := hG z (hSO hz)
    have hs : S ∈ 𝓝 (G (F z)) := by rw [hgf]; exact hS.mem_nhds hz
    filter_upwards [hg.continuousAt.preimage_mem_nhds hs, hfg] with y hy he
    exact ⟨G y, hy, he⟩
  have hi : InjOn F O := by
    intro x hx y hy hxy
    exact (hG x hx).2.1.symm.trans ((congrArg G hxy).trans (hG y hy).2.1)
  have hm : AEMeasurable F μ :=
    (hF.continuousOn.mono hQO).aemeasurable hQ.measurableSet
  refine ⟨hopen O hO (Subset.rfl), hopen _ isOpen_interior (interior_subset.trans hQO),
    hi, hm, ?_⟩
  let D : V → ℝ := fun x => |(fderiv ℝ F x).det|
  let J : V → ℝ≥0∞ := fun x => ENNReal.ofReal (D x)
  have hf : ∀ x ∈ Q, DifferentiableAt ℝ F x := fun x hx =>
    (hF.contDiffAt (hO.mem_nhds (hQO hx))).differentiableAt (by simp)
  have hc : ContinuousOn D Q := by
    intro x hx
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hF.contDiffAt (hO.mem_nhds (hQO hx))).continuousAt_fderiv (by simp))).abs.continuousWithinAt
  have hpos : ∀ᵐ x ∂μ, J x ≠ 0 := by
    apply (ae_restrict_mem hQ.measurableSet).mono
    intro x hx
    have hg := ((hG x (hQO hx)).1.differentiableAt (by simp)).hasFDerivAt
    have he : id =ᶠ[𝓝 x] G ∘ F :=
      (hO.eventually_mem (hQO hx)).mono fun z hz => (hG z hz).2.1.symm
    have hid := ((hg.comp x (hf x hx).hasFDerivAt).congr_of_eventuallyEq he).unique
      (hasFDerivAt_id (𝕜 := ℝ) x)
    have hd : (fderiv ℝ G (F x)).toLinearMap.comp (fderiv ℝ F x).toLinearMap =
        (LinearMap.id : V →ₗ[ℝ] V) :=
      congrArg (fun L : V →L[ℝ] V => L.toLinearMap) hid
    have ht := congrArg LinearMap.det hd
    rw [LinearMap.det_comp, LinearMap.det_id] at ht
    refine (ENNReal.ofReal_pos.mpr (abs_pos.mpr ?_)).ne'
    change LinearMap.det (fderiv ℝ F x).toLinearMap ≠ 0
    intro hzero
    rw [hzero, mul_zero] at ht
    exact zero_ne_one ht
  have hJ : AEMeasurable J μ := (hc.aemeasurable hQ.measurableSet).ennreal_ofReal
  have hmJ : AEMeasurable F (μ.withDensity J) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have harea : Measure.map F (μ.withDensity J) = σ :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hQ.measurableSet.nullMeasurableSet
      (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) (hi.mono hQO)
  rw [← harea]
  refine ⟨(withDensity_absolutelyContinuous' hJ hpos).map_of_aemeasurable hmJ, ?_⟩
  obtain ⟨b, hb⟩ := hQ.bddAbove_image hc
  let c := ENNReal.ofReal b
  have hbound : μ.withDensity J ≤ c • μ := by
    rw [← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hQ.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem D hx)))
  refine ⟨c, ENNReal.ofReal_ne_top, Measure.le_iff.mpr ?_⟩
  intro s hs
  rw [Measure.map_apply_of_aemeasurable hmJ hs, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable hm hs]
  exact hbound (F ⁻¹' s)

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothBranchHasTheExactLocalFlatMeasureClassAndACompactVolumeComparison
