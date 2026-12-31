import KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry ASDAdjoint

open OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms
open private base base_eval base_smooth dθ dθ_eval angular_smooth radius_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis
open private normalCoordinatesAndNorm from
  KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalCoveredAngularCutoffHasItsSmoothCompatibleResidual

/-- Use the equation on a single chart. The tangent at the image is a
velocity in that chart, so its first pair and angle are the two slots
of the uniformization derivative. -/
private theorem chartEvaluation :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (ν : ℕ), 0 < ν →
  ∀ (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (χ : ℝ → ℝ)
    (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    ∀ z : OffAxisSource ν C,
      0 < normalRadius z.val ∧
      ∀ v : Model 4,
        η (coverPoint ν C z) (coverTangent ν C z v) =
          χ (normalRadius z.val) *
            ((ν : ℝ) * angularCoefficient z.val v +
              A (baseCoordinates z.val) (baseCoordinates v)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  dsimp only
  intro ν hν C A χ η hη z
  obtain ⟨hpoint, hd, hchart⟩ :=
    normalUniformizationPullsBackTheActualAngularAndRadialForms ν hν
  obtain ⟨hz, hr, hx, hn, hp, hv⟩ := (hchart G C).2 z
  obtain ⟨hb, _, hradius, _⟩ := hpoint z.val
  obtain ⟨_, _, _, hder⟩ := hd z.val hz
  refine ⟨hr, ?_⟩
  intro v
  let x := normalUniformizingCoordinates ν z.val
  let u := fderiv ℝ (normalUniformizingCoordinates ν) z.val v
  have he :
      η (coverPoint ν C z) (coverTangent ν C z v) =
        η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn u) := by
    let eval : ASDGeometry.Complement G → Model 4 → ℝ := fun q t => η q t
    exact congrArg₂ eval hp (hv v)
  obtain ⟨hbv, _, _, hθ⟩ := hder v
  have hmodel := hη (normalUniformizingCoordinates ν z.val) hx hn
    (fderiv ℝ (normalUniformizingCoordinates ν) z.val v)
  rw [hradius, hθ, hb, hbv] at hmodel
  exact he.trans hmodel

/-- This algebraic identity keeps the cutoff error in the same sign
convention as the positive cover angle. -/
private theorem chargeIdentity (ν ell : ℕ) (omegaReal : ℝ)
    (h : (ν : ℝ) * omegaReal = (ell : ℝ)) (c a t y : ℝ)
    (hy : y = c * ((ν : ℝ) * t + a)) :
    -omegaReal * y + (ell : ℝ) * t =
      -omegaReal * a + omegaReal * (1 - c) * ((ν : ℝ) * t + a) := by
  rw [hy, ← h]
  ring

/-- The totalized angular coefficient is used only in a summand whose
multiplier vanishes throughout a neighborhood of the axis. -/
private def extension (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (w : Model 4) : Model 4 →L[ℝ] ℝ :=
  let B := (A (baseCoordinates w)).comp base
  (-omegaReal) • B + (omegaReal * (1 - χ (normalRadius w))) • ((ν : ℝ) • dθ w + B)

private theorem extensionApply (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (w v : Model 4) :
    extension ν omegaReal χ A w v =
      -omegaReal * A (baseCoordinates w) (baseCoordinates v) +
      omegaReal * (1 - χ (normalRadius w)) *
        ((ν : ℝ) * angularCoefficient w v + A (baseCoordinates w) (baseCoordinates v)) := by
  simp only [extension, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, dθ_eval, base_eval]

private theorem extensionNear (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ)
    (hχ : ∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1)
    (w : Model 4) (hw : normalRadius w ≤ ρ / 2) (v : Model 4) :
    extension ν omegaReal χ A w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v) := by
  have hr : 0 ≤ normalRadius w := Real.sqrt_nonneg _
  rw [extensionApply, hχ _ hr hw, sub_self, mul_zero, zero_mul, add_zero]

private theorem extensionFar (ν ell : ℕ) (omegaReal : ℝ)
    (hcompat : (ν : ℝ) * omegaReal = (ell : ℝ)) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ)
    (hχ : ∀ x : ℝ, ρ ≤ x → χ x = 0)
    (w : Model 4) (hw : ρ ≤ normalRadius w) (v : Model 4) :
    extension ν omegaReal χ A w v = (ell : ℝ) * angularCoefficient w v := by
  rw [extensionApply, hχ _ hw, ← hcompat]
  ring

private theorem radiusContinuous : Continuous normalRadius := by
  have he : normalRadius = fun w => ‖normalProjection w‖ :=
    funext fun w => (normalCoordinatesAndNorm w).2.2.1.symm
  rw [he]
  exact normalProjection.continuous.norm

/-- A genuine neighborhood identity also at the axis. It makes the
smoothness proof independent of any choice of branch of the argument. -/
private theorem extensionGerm (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ)
    (hχ : ∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1)
    (w : Model 4) (hw : normalRadius w < ρ / 2) :
    ∀ᶠ y in 𝓝 w, ∀ v : Model 4,
      extension ν omegaReal χ A y v = -omegaReal * A (baseCoordinates y) (baseCoordinates v) := by
  filter_upwards [radiusContinuous.continuousAt.eventually (gt_mem_nhds hw)] with y hy
  exact extensionNear ν omegaReal χ A ρ hχ y (le_of_lt hy)

private theorem planeSmooth (omegaReal : ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (v : Model 4) :
    ContDiff ℝ ∞ (fun w => -omegaReal * A (baseCoordinates w) (baseCoordinates v)) :=
  contDiff_const.mul ((hA.comp base_smooth).clm_apply
    (contDiff_const (c := baseCoordinates v)))

private theorem extensionSmoothOffAxis (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hA : ContDiff ℝ ∞ A) (v : Model 4) :
    ContDiffOn ℝ ∞ (fun w => extension ν omegaReal χ A w v)
      {w : Model 4 | ¬ (w 2 = 0 ∧ w 3 = 0)} := by
  simp only [extensionApply]
  have hB : ContDiff ℝ ∞ (fun w => A (baseCoordinates w) (baseCoordinates v)) :=
    (hA.comp base_smooth).clm_apply (contDiff_const (c := baseCoordinates v))
  exact (planeSmooth omegaReal A hA v).contDiffOn.add
    ((contDiffOn_const.mul (contDiffOn_const.sub
      (hχ.comp_contDiffOn radius_smooth))).mul
      ((contDiffOn_const.mul (angular_smooth v)).add hB.contDiffOn))

private theorem extensionSmooth (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hnear : ∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (extension ν omegaReal χ A) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : normalRadius w < ρ / 2
  · apply (planeSmooth omegaReal A hA v).contDiffAt.congr_of_eventuallyEq
    filter_upwards [extensionGerm ν omegaReal χ A ρ hnear w hw] with y hy
    exact hy v
  · have hp : 0 < normalRadius w :=
      lt_of_lt_of_le (half_pos hρ) (le_of_not_gt hw)
    apply (extensionSmoothOffAxis ν omegaReal χ A hχ hA v).contDiffAt
    filter_upwards [radiusContinuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    change 0 < normalRadius y at hy
    rintro ⟨h₂, h₃⟩
    simp [normalRadius, h₂, h₃] at hy

/-- On the inner tube the extension descends to the two base coordinates.
In particular, its value on every vertical velocity vanishes identically. -/
private theorem descendsNear (ν : ℕ) (omegaReal : ℝ) (χ : ℝ → ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (ρ : ℝ)
    (hχ : ∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1)
    (w : Model 4) (hw : normalRadius w ≤ ρ / 2) :
    (∀ v : Model 4, baseCoordinates v = 0 → extension ν omegaReal χ A w v = 0) ∧
    ∀ y : Model 4, normalRadius y ≤ ρ / 2 →
      baseCoordinates y = baseCoordinates w →
      ∀ u v : Model 4, baseCoordinates u = baseCoordinates v →
        extension ν omegaReal χ A y u = extension ν omegaReal χ A w v := by
  have h := extensionNear ν omegaReal χ A ρ hχ w hw
  constructor
  · intro v hv
    rw [h v, hv, map_zero, mul_zero]
  · intro y hy he u v huv
    calc
      extension ν omegaReal χ A y u =
          -omegaReal * A (baseCoordinates y) (baseCoordinates u) :=
        extensionNear ν omegaReal χ A ρ hχ y hy u
      _ = -omegaReal * A (baseCoordinates w) (baseCoordinates v) := by rw [he, huv]
      _ = extension ν omegaReal χ A w v := (h v).symm

/-- The raw pullback and charge identity require only the chart formula.
The plateau and vanishing conditions then determine both specializations.
Smoothness of the two supplied coefficients gives a global smooth covector
whose restriction is the actual compatible residual. -/
theorem coveredAngularCutoffHasItsSmoothCompatibleResidual :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (ν : ℕ), 0 < ν →
  ∀ (C : AdaptedNormalChart G)
    (A : Model 2 → Model 2 →L[ℝ] ℝ) (χ : ℝ → ℝ)
    (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    (∀ (z : OffAxisSource ν C) (v : Model 4),
      η (coverPoint ν C z) (coverTangent ν C z v) =
        χ (normalRadius z.val) *
          ((ν : ℝ) * angularCoefficient z.val v +
            A (baseCoordinates z.val) (baseCoordinates v))) ∧
    ∀ (ell : ℕ) (omegaReal : ℝ), (ν : ℝ) * omegaReal = (ell : ℝ) →
      (∀ (z : OffAxisSource ν C) (v : Model 4),
        -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v =
        -omegaReal * A (baseCoordinates z.val) (baseCoordinates v) +
          omegaReal * (1 - χ (normalRadius z.val)) *
            ((ν : ℝ) * angularCoefficient z.val v +
              A (baseCoordinates z.val) (baseCoordinates v))) ∧
      ∀ ρ : ℝ, 0 < ρ →
        (∀ x : ℝ, 0 ≤ x → x ≤ ρ / 2 → χ x = 1) →
        (∀ x : ℝ, ρ ≤ x → χ x = 0) →
        (∀ z : OffAxisSource ν C, normalRadius z.val ≤ ρ / 2 →
          ∀ v : Model 4,
            η (coverPoint ν C z) (coverTangent ν C z v) =
              (ν : ℝ) * angularCoefficient z.val v +
                A (baseCoordinates z.val) (baseCoordinates v) ∧
            -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
              (ell : ℝ) * angularCoefficient z.val v =
                -omegaReal * A (baseCoordinates z.val) (baseCoordinates v)) ∧
        (∀ z : OffAxisSource ν C, ρ ≤ normalRadius z.val →
          ∀ v : Model 4,
            η (coverPoint ν C z) (coverTangent ν C z v) = 0 ∧
            -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
              (ell : ℝ) * angularCoefficient z.val v =
                (ell : ℝ) * angularCoefficient z.val v) ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          (∀ w v : Model 4,
            B w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v) +
              omegaReal * (1 - χ (normalRadius w)) *
                ((ν : ℝ) * angularCoefficient w v +
                  A (baseCoordinates w) (baseCoordinates v))) ∧
          (∀ (z : OffAxisSource ν C) (v : Model 4),
            B z.val v = -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
              (ell : ℝ) * angularCoefficient z.val v) ∧
          (∀ w : Model 4, normalRadius w ≤ ρ / 2 →
            ∀ v : Model 4, B w v = -omegaReal * A (baseCoordinates w) (baseCoordinates v)) ∧
          (∀ w : Model 4, normalRadius w ≤ ρ / 2 →
            (∀ v : Model 4, baseCoordinates v = 0 → B w v = 0) ∧
            ∀ y : Model 4, normalRadius y ≤ ρ / 2 →
              baseCoordinates y = baseCoordinates w →
              ∀ u v : Model 4, baseCoordinates u = baseCoordinates v → B y u = B w v) ∧
          (∀ w : Model 4, normalProjection w = 0 →
            ∀ᶠ y in 𝓝 w, ∀ v : Model 4,
              B y v = -omegaReal * A (baseCoordinates y) (baseCoordinates v)) ∧
          (∀ w : Model 4, ρ ≤ normalRadius w →
            ∀ v : Model 4, B w v = (ell : ℝ) * angularCoefficient w v) ∧
          (ContDiff ℝ ∞ χ → ContDiff ℝ ∞ A → ContDiff ℝ ∞ B) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  dsimp only
  intro ν hν C A χ η hη
  have hcover := chartEvaluation G ν hν C A χ η hη
  refine ⟨fun z => (hcover z).2, ?_⟩
  intro ell omegaReal hcompat
  have hres (z : OffAxisSource ν C) (v : Model 4) :
      -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
        (ell : ℝ) * angularCoefficient z.val v =
      -omegaReal * A (baseCoordinates z.val) (baseCoordinates v) +
        omegaReal * (1 - χ (normalRadius z.val)) *
          ((ν : ℝ) * angularCoefficient z.val v +
            A (baseCoordinates z.val) (baseCoordinates v)) :=
    chargeIdentity ν ell omegaReal hcompat _ _ _ _ ((hcover z).2 v)
  refine ⟨hres, ?_⟩
  intro ρ hρ hnear hfar
  have hmatch (z : OffAxisSource ν C) (v : Model 4) :
      extension ν omegaReal χ A z.val v =
        -omegaReal * η (coverPoint ν C z) (coverTangent ν C z v) +
          (ell : ℝ) * angularCoefficient z.val v :=
    (extensionApply ν omegaReal χ A z.val v).trans (hres z v).symm
  refine ⟨?_, ?_, extension ν omegaReal χ A, extensionApply ν omegaReal χ A, hmatch,
    extensionNear ν omegaReal χ A ρ hnear, descendsNear ν omegaReal χ A ρ hnear, ?_,
    extensionFar ν ell omegaReal hcompat χ A ρ hfar,
    extensionSmooth ν omegaReal χ A ρ hρ hnear⟩
  · intro z hz v
    have h₁ := hnear _ (hcover z).1.le hz
    constructor
    · rw [(hcover z).2 v, h₁, one_mul]
    · exact (hmatch z v).symm.trans (extensionNear ν omegaReal χ A ρ hnear z.val hz v)
  · intro z hz v
    constructor
    · rw [(hcover z).2 v, hfar _ hz, zero_mul]
    · exact (hmatch z v).symm.trans
        (extensionFar ν ell omegaReal hcompat χ A ρ hfar z.val hz v)
  · intro w hw
    have hr : normalRadius w = 0 := by
      rw [← (normalCoordinatesAndNorm w).2.2.1, hw, norm_zero]
    apply extensionGerm ν omegaReal χ A ρ hnear w
    rw [hr]
    exact half_pos hρ

end KnotHolonomy.ProofExecution20261113.OriginalCoveredAngularCutoffHasItsSmoothCompatibleResidual
