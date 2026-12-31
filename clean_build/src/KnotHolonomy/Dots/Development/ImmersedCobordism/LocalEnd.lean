import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedDisk

/-!
# The actual source circle and surviving outer collar of a punctured disk

The inner end is the smooth image of a round circle in the source two-plane.
It is a topologically embedded circle in the open four-ball. Its identification
with an oriented standard unknot in an ambient round three-sphere is not asserted.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Literal round inner boundary in the oriented source plane. -/
def innerSource (p : E2) (r : ℝ) (z : Circle) : E2 := p + r • circlePoint z

/-- Its actual image under the supplied disk map. -/
def innerEnd (d : ImmersedDisk K) (p : E2) (r : ℝ) (z : Circle) : E4 :=
  d.map (innerSource p r z)

theorem innerSource_dist (p : E2) {r : ℝ} (hr : 0 < r) (z : Circle) :
    dist (innerSource p r z) p = r := by
  simp [innerSource, dist_eq_norm, norm_smul, abs_of_pos hr]

theorem range_innerSource (p : E2) {r : ℝ} (hr : 0 < r) :
    range (innerSource p r) = Metric.sphere p r := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact innerSource_dist p hr z
  · intro hq
    have hnorm : ‖q - p‖ = r := by simpa [dist_eq_norm] using hq
    have hunit : ‖r⁻¹ • (q - p)‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, hnorm]
      exact inv_mul_cancel₀ hr.ne'
    obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one _ hunit
    refine ⟨z, ?_⟩
    rw [innerSource, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel

theorem innerSource_injective (p : E2) {r : ℝ} (hr : 0 < r) :
    Injective (innerSource p r) := by
  intro z w h
  apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
  exact smul_right_injective E2 hr.ne' (add_left_cancel h)

theorem innerSource_smooth (p : E2) (r : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (innerSource p r) := by
  have ha : ContDiff ℝ ∞ (fun q : E2 => p + r • q) :=
    contDiff_const.add (contDiff_id.const_smul r)
  exact ha.contMDiff.comp KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff

theorem innerEnd_smooth (d : ImmersedDisk K) (p : E2) (r : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (innerEnd d p r) :=
  d.smooth.contMDiff.comp (innerSource_smooth p r)

theorem innerEnd_isClosedEmbedding (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hi : InjOn d.map (Metric.closedBall p r)) :
    Topology.IsClosedEmbedding (innerEnd d p r) := by
  apply (innerEnd_smooth d p r).continuous.isClosedEmbedding
  intro z w h
  apply innerSource_injective p hr
  exact hi (by exact (innerSource_dist p hr z).le)
    (by exact (innerSource_dist p hr w).le) h

theorem innerSource_mem_puncturedDomain {p : E2} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) (z : Circle) :
    innerSource p r z ∈ puncturedDomain p r := by
  refine ⟨interiorD2_subset_closedD2 (hsub (innerSource_dist p hr z).le), ?_⟩
  simp [Metric.mem_ball, innerSource_dist p hr]

theorem innerEnd_mem_puncturedImage (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) (z : Circle) :
    innerEnd d p r z ∈ puncturedImage d p r :=
  ⟨innerSource p r z, innerSource_mem_puncturedDomain hr hsub z, rfl⟩

theorem innerEnd_norm_lt_one (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) (z : Circle) :
    ‖innerEnd d p r z‖ < 1 :=
  d.interior_mem _ (hsub (innerSource_dist p hr z).le)


/-- The new source circle has its actual injective manifold differential. -/
theorem innerSource_mfderiv_injective (p : E2) {r : ℝ} (hr : 0 < r) (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) (innerSource p r) z) := by
  let L : ℂ →L[ℝ] E2 :=
    r • Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let A : ℂ → E2 := fun w => p + L w
  have hAi : Injective L := by
    intro u v huv
    apply Complex.orthonormalBasisOneI.repr.injective
    exact smul_right_injective E2 hr.ne' huv
  have hAdiff : HasFDerivAt A L (z : ℂ) := L.hasFDerivAt.const_add p
  have hAsmooth : ContDiff ℝ ∞ A := contDiff_const.add L.contDiff
  have hAd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) A (z : ℂ) :=
    (hAsmooth.contMDiff (z : ℂ)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (M := Circle) (M' := ℂ) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞) z).mdifferentiableAt (by simp)
  change Injective (mfderiv (M := Circle) (M' := E2) (𝓡 1) 𝓘(ℝ, E2)
    (A ∘ (fun w : Circle => (w : ℂ))) z)
  rw [mfderiv_comp z hAd hcd]
  have hA : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) A (z : ℂ)) := by
    rw [mfderiv_eq_fderiv, hAdiff.fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A (z : ℂ))).symm.injective.comp
      (hAi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ)).injective)
  have hc : Injective (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z) := by
    intro u v huv
    apply injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ))
        (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z u) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ))
        (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z v)
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ)) huv
  exact hA.comp hc

/-- The actual image circle has injective differential, inherited from the given disk. -/
theorem innerEnd_mfderiv_injective (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, E4) (innerEnd d p r) z) := by
  change Injective (mfderiv (𝓡 1) 𝓘(ℝ, E4) (d.map ∘ innerSource p r) z)
  have hdd := (d.smooth.contMDiff (innerSource p r z)).mdifferentiableAt (by simp)
  have hsd := (innerSource_smooth p r z).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hdd hsd]
  have hd : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) d.map (innerSource p r z)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (d.map (innerSource p r z))).symm.injective.comp
      ((d.regular _ (interiorD2_subset_closedD2 (hsub (innerSource_dist p hr z).le))).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (innerSource p r z)).injective)
  exact hd.comp (innerSource_mfderiv_injective p hr z)


/-- This is the genuine smooth chart-normal-form immersion of the inner image circle. -/
theorem innerEnd_isImmersion (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) :
    IsImmersion (𝓡 1) 𝓘(ℝ, E4) ∞ (innerEnd d p r) :=
  KnotHolonomy.Unknotting.DiagramEquivalence.circle_isImmersion_of_isDiffImmersionAt
    (innerEnd_smooth d p r)
    (fun z => IsDiffImmersionAt.of_injective_of_finiteDimensional
      (innerEnd_mfderiv_injective d hr hsub z))

/-- A source radius can be chosen with a strict quantitative gap to the outer boundary. -/
theorem exists_clean_patch_with_margin (d : ImmersedDisk K) :
    ∃ p ∈ interiorD2, ∃ r : ℝ, 0 < r ∧ ‖p‖ + r < 1 ∧
      Metric.closedBall p r ⊆ interiorD2 ∧
      InjOn d.map (Metric.closedBall p r) ∧
      ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map := by
  obtain ⟨p, hp, R, hR, hsub, hi, hclean⟩ := exists_clean_patch d
  have hpn : ‖p‖ < 1 := by simpa [interiorD2, dist_zero_right] using hp
  let r := min (R / 2) ((1 - ‖p‖) / 2)
  have hr : 0 < r := lt_min (by positivity) (by linarith)
  have hrR : r ≤ R := (min_le_left _ _).trans (by linarith)
  have hmargin : ‖p‖ + r < 1 := by
    have := min_le_right (R / 2) ((1 - ‖p‖) / 2)
    dsimp [r]
    linarith
  have hsmall : Metric.closedBall p r ⊆ Metric.closedBall p R :=
    Metric.closedBall_subset_closedBall hrR
  exact ⟨p, hp, r, hr, hmargin, hsmall.trans hsub,
    hi.mono hsmall, fun q hq => hclean q (hsmall hq)⟩

/-- A positive-width subcollar of the literal original knot collar survives puncturing. -/
theorem exists_surviving_outer_collar (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hmargin : ‖p‖ + r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ d.collarWidth ∧
      ∀ t ∈ Icc (1 - δ) 1, ∀ z : Circle,
        t • circlePoint z ∈ puncturedDomain p r ∧
        d.map (t • circlePoint z) = t • ambientKnot K z := by
  let δ := min d.collarWidth ((1 - (‖p‖ + r)) / 2)
  have hδ : 0 < δ := lt_min d.collarWidth_pos (by linarith)
  have hδwidth : δ ≤ d.collarWidth := min_le_left _ _
  have hδ1 : δ < 1 := hδwidth.trans_lt d.collarWidth_lt_one
  refine ⟨δ, hδ, hδ1, hδwidth, ?_⟩
  intro t ht z
  have htpos : 0 < t := by linarith [ht.1]
  have htgap : ‖p‖ + r < t := by
    have := min_le_right d.collarWidth ((1 - (‖p‖ + r)) / 2)
    change δ ≤ (1 - (‖p‖ + r)) / 2 at this
    linarith [ht.1]
  have hnorm : ‖t • circlePoint z‖ = t := by
    simp [norm_smul, abs_of_pos htpos]
  have hout : t • circlePoint z ∉ Metric.ball p r := by
    intro hin
    have hdist : dist (t • circlePoint z) p < r := hin
    have htri := norm_le_norm_sub_add (t • circlePoint z) p
    rw [hnorm] at htri
    rw [dist_eq_norm] at hdist
    linarith
  refine ⟨⟨?_, hout⟩, d.collar_eq t ⟨by linarith [ht.1], ht.2⟩ z⟩
  simpa [closedD2, dist_zero_right, hnorm] using ht.2

end KnotHolonomy.Dots.Development.ImmersedCobordism
