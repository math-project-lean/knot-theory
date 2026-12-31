import KnotHolonomy.Unknotting.DiagramEquivalence.GeometricCrossingDiagram
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual height order near a projected cusp

A spatial immersion whose planar angular derivative vanishes has nonzero
vertical derivative. Actual joint smoothness then gives a uniform source
interval on which the height is strictly monotone, with one fixed direction
for all nearby times. No RI crossing order is an input.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspHeightOrder
open CircleTangentComparison DiagramReparametrization

abbrev Space := PlanarLift.Space

/-- A genuine differential immersion has nonzero actual angular velocity. -/
theorem angularVelocity_ne_zero {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p : Circle}
    (hr : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) f p) : angularVelocity f p ≠ 0 := by
  have hi : Injective (mvfderiv (𝓡 1) f p) :=
    (NormedSpace.fromTangentSpace (f p)).injective.comp hr.mfderiv_injective
  have he := deriv_comp_angularCurve hf p
  change angularVelocity f p = mvfderiv (𝓡 1) f p (angularDirection p) at he
  intro hz
  apply angularDirection_ne_zero p
  apply hi
  rw [map_zero, ← he]
  exact hz

/-- At a projected cusp the actual remaining spatial derivative is vertical
and nonzero, so an over-order can be derived from actual source order. -/
theorem height_derivative_ne_zero {f : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) {p : Circle}
    (hr : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) f p)
    (hc : angularTangent (fun x => PlanarLift.projection (f x)) p = 0) :
    angularVelocity f p 2 ≠ 0 := by
  have hp : PlanarLift.projection (angularVelocity f p) = 0 := by
    rw [← GeometricCrossingDiagram.angularVelocity_comp_clm PlanarLift.projection f hf p]
    exact hc
  intro hz
  apply angularVelocity_ne_zero hf hr
  funext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
  · exact hz

/-- A nonzero source derivative has one strict order direction, uniformly in
nearby times, as a direct consequence of actual derivative continuity. -/
theorem exists_uniform_strict_order {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hn : deriv (fun s => g (0, s)) 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ((∀ t : ℝ, |t| < r → StrictMonoOn (fun s => g (t, s)) (Ioo (-r) r)) ∨
       (∀ t : ℝ, |t| < r → StrictAntiOn (fun s => g (t, s)) (Ioo (-r) r))) := by
  let v : ℝ × ℝ → ℝ := fun q => fderiv ℝ g q (0, 1)
  have hvc : ContDiff ℝ ∞ v := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hv : Continuous v := hvc.continuous
  have hd (t s : ℝ) : deriv (fun u => g (t, u)) s = v (t, s) :=
    (((hg.differentiable (by simp) (t, s)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))).deriv
  have hnv : v (0, 0) ≠ 0 := by rwa [hd] at hn
  have hball (r t s : ℝ) (ht : |t| < r) (hs : s ∈ Ioo (-r) r) :
      (t, s) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs,
      max_lt_iff, abs_lt, Set.mem_Ioo] using And.intro (abs_lt.mp ht) hs
  have hcont (t : ℝ) : Continuous (fun s => g (t, s)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  rcases lt_or_gt_of_ne hnv with hneg | hpos
  · obtain ⟨r, hr, hsign⟩ := Metric.mem_nhds_iff.mp
      (hv.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg))
    refine ⟨r, hr, Or.inr ?_⟩
    intro t ht
    apply strictAntiOn_of_deriv_neg (convex_Ioo (-r) r) (hcont t).continuousOn
    intro s hs
    rw [hd]
    exact hsign (hball r t s ht (by simpa only [isOpen_Ioo.interior_eq] using hs))
  · obtain ⟨r, hr, hsign⟩ := Metric.mem_nhds_iff.mp
      (hv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
    refine ⟨r, hr, Or.inl ?_⟩
    intro t ht
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r) (hcont t).continuousOn
    intro s hs
    rw [hd]
    exact hsign (hball r t s ht (by simpa only [isOpen_Ioo.interior_eq] using hs))

/-- The literal spatial height in angular source coordinates. -/
def heightCoordinates (F : ℝ × Circle → Space) (p : Circle) (q : ℝ × ℝ) : ℝ :=
  F (q.1, p * Circle.exp q.2) 2

theorem heightCoordinates_contDiff {F : ℝ × Circle → Space}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) (p : Circle) :
    ContDiff ℝ ∞ (heightCoordinates F p) := by
  have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : ℝ × ℝ => (q.1, p * Circle.exp q.2)) :=
    contDiff_fst.contMDiff.prodMk (contMDiff_const.mul (contMDiff_circleExp.comp contDiff_snd.contMDiff))
  exact ((ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contMDiff.comp
    (hF.comp hm)).contDiff

/-- Actual spatial immersion and projected cusp data force one uniform local
height order for all nearby actual slices. -/
theorem exists_cusp_height_order {F : ℝ × Circle → Space}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) {p : Circle}
    (hr : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun x => F (0, x)) p)
    (hc : angularTangent (fun x => PlanarLift.projection (F (0, x))) p = 0) :
    ∃ r : ℝ, 0 < r ∧
      ((∀ t : ℝ, |t| < r → StrictMonoOn (fun s => F (t, p * Circle.exp s) 2) (Ioo (-r) r)) ∨
       (∀ t : ℝ, |t| < r → StrictAntiOn (fun s => F (t, p * Circle.exp s) 2) (Ioo (-r) r))) := by
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (0, x)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hn := height_derivative_ne_zero hf hr hc
  have he := GeometricCrossingDiagram.angularVelocity_comp_clm
    (ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ) (fun x => F (0, x)) hf p
  apply exists_uniform_strict_order (heightCoordinates_contDiff hF p)
  change angularVelocity (fun x => F (0, x) 2) p ≠ 0
  simp only [ContinuousLinearMap.proj_apply] at he
  rw [he]
  exact hn

/-- A single actual Boolean RI height choice works on every nearby source pair
and time; it is derived from spatial immersion and the projected cusp. -/
theorem exists_ri_height_label {F : ℝ × Circle → Space}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) {p : Circle}
    (hr : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun x => F (0, x)) p)
    (hc : angularTangent (fun x => PlanarLift.projection (F (0, x))) p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : Bool,
      ∀ t : ℝ, |t| < r → ∀ s ∈ Ioo (-r) r, ∀ u ∈ Ioo (-r) r, s ≠ u →
        (F (t, p * Circle.exp s) 2 > F (t, p * Circle.exp u) 2 ↔
          Reidemeister.riOver b 0 s 0 u = true) := by
  obtain ⟨r, hrpos, hmono | hanti⟩ := exists_cusp_height_order hF hr hc
  · refine ⟨r, hrpos, false, ?_⟩
    intro t ht s hs u hu hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [Reidemeister.riOver, if_pos hlt, Bool.false_eq_true, iff_false]
      exact not_lt_of_ge (hmono t ht hs hu hlt).le
    · simp only [Reidemeister.riOver, if_neg (not_lt_of_ge hgt.le), Bool.not_false, iff_true]
      exact hmono t ht hu hs hgt
  · refine ⟨r, hrpos, true, ?_⟩
    intro t ht s hs u hu hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [Reidemeister.riOver, if_pos hlt, iff_true]
      exact hanti t ht hs hu hlt
    · simp only [Reidemeister.riOver, if_neg (not_lt_of_ge hgt.le), Bool.not_true,
        Bool.false_eq_true, iff_false]
      exact not_lt_of_ge (hanti t ht hu hs hgt).le

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspHeightOrder
