import KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameInverseCylinderChartCarriesTheFourEndDirections

noncomputable section

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
open OriginalTheVerySameInverseCylinderChartCarriesTheFourEndDirections

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFourEndDirectionsControlEveryNearbyStereographicDifferential

universe u

section FourDirections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The four rows obtained by testing against the metric frame recover
the original vector, even though our product norm need not be Euclidean. -/
private theorem reconstruct [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 4)
    (v : Fin 4 → V) (A : Fin 4 → V →L[ℝ] ℝ)
    (hA : ∀ i j, A i (v j) = if i = j then 1 else 0) :
    ∀ w : V, (∑ i, A i w • v i) = w := by
  let L : V →ₗ[ℝ] (Fin 4 → ℝ) :=
    LinearMap.pi fun i => (A i).toLinearMap
  have hread (b : Fin 4 → ℝ) :
      L (∑ i, b i • v i) = b := by
    funext k
    change A k (∑ i, b i • v i) = b k
    rw [map_sum]
    simp [map_smul, hA, smul_eq_mul]
  have hsurj : Surjective L :=
    fun b => ⟨∑ i, b i • v i, hread b⟩
  have heq :
      Module.finrank ℝ V = Module.finrank ℝ (Fin 4 → ℝ) := by
    rw [hdim, Module.finrank_pi, Fintype.card_fin]
  have hinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      heq (f := L)).mpr hsurj
  intro w
  exact hinj (hread (L w))

private theorem boundByRows
    (v : Fin 4 → V) (A : Fin 4 → V →L[ℝ] ℝ)
    (hrec : ∀ w : V, (∑ i, A i w • v i) = w)
    (l : V →L[ℝ] ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ‖l (v i)‖ ≤ b) :
    ‖l‖ ≤ (∑ i, ‖A i‖) * b := by
  have hsum : 0 ≤ ∑ i, ‖A i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply l.opNorm_le_bound (mul_nonneg hsum hb)
  intro w
  have hexp : l w = ∑ i, A i w • l (v i) := by
    calc
      l w = l (∑ i, A i w • v i) := congrArg l (hrec w).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hexp]
  calc
    ‖∑ i, A i w • l (v i)‖ ≤ ∑ i, ‖A i w • l (v i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ‖A i‖ * b * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_right_comm ‖A i‖ b ‖w‖]
      exact mul_le_mul ((A i).le_opNorm w) (h i) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

private theorem fixedControl [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 4)
    (v : Fin 4 → V) (A : Fin 4 → V →L[ℝ] ℝ)
    (hA : ∀ i j, A i (v j) = if i = j then 1 else 0) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (l : V →L[ℝ] ℝ) (b : ℝ), 0 ≤ b →
        (∀ i, ‖l (v i)‖ ≤ b) → ‖l‖ ≤ D * b := by
  have hrec := reconstruct hdim v A hA
  have hsum : 0 ≤ ∑ i, ‖A i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(∑ i, ‖A i‖) + 1, by linarith, ?_⟩
  intro l b hb h
  exact (boundByRows v A hrec l b hb h).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb)

/-- Estimate the tests on the fixed frame by the moving tests plus
a controlled fraction of the unknown operator norm. -/
private theorem compareTests
    (v w : Fin 4 → V) (ε : ℝ)
    (hnear : ∀ i, ‖v i - w i‖ ≤ ε)
    (l : V →L[ℝ] ℝ) (b : ℝ) (hb : ∀ i, ‖l (w i)‖ ≤ b) :
    ∀ i, ‖l (v i)‖ ≤ b + ‖l‖ * ε := by
  intro i
  calc
    ‖l (v i)‖ = ‖l (w i) + l (v i - w i)‖ := by
      rw [map_sub, add_comm, sub_add_cancel]
    _ ≤ ‖l (w i)‖ + ‖l (v i - w i)‖ := norm_add_le _ _
    _ ≤ b + ‖l‖ * ε :=
      add_le_add (hb i) ((l.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hnear i) (norm_nonneg _)))

private theorem movingControl
    (v w : Fin 4 → V) {D : ℝ} (hD : 0 < D)
    (hfixed : ∀ (l : V →L[ℝ] ℝ) (b : ℝ), 0 ≤ b →
      (∀ i, ‖l (v i)‖ ≤ b) → ‖l‖ ≤ D * b)
    (hnear : ∀ i, ‖v i - w i‖ ≤ 1 / (2 * D))
    (l : V →L[ℝ] ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, ‖l (w i)‖ ≤ b) :
    ‖l‖ ≤ 2 * D * b := by
  have hε : 0 < 1 / (2 * D) := by positivity
  have htest := compareTests v w _ hnear l b h
  have hg := hfixed l _
    (add_nonneg hb (mul_nonneg (norm_nonneg _) hε.le)) htest
  have heq : D * (b + ‖l‖ * (1 / (2 * D))) =
      D * b + ‖l‖ / 2 := by
    field_simp
  rw [heq] at hg
  linarith

end FourDirections

section Neighborhood

variable {Y : Type*} [TopologicalSpace Y]

private theorem sameBallForFour
    (σ : Y → Model 3) (τ : Model 3 → Y)
    (ho : IsOpen (range σ)) (hl : LeftInverse τ σ)
    (ht : ContinuousOn τ (range σ))
    (E : Fin 4 → Y → ℝ × Model 3) (he : ∀ i, Continuous (E i))
    (x : Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (σ x) r ⊆ range σ ∧
      ∀ u ∈ Metric.ball (σ x) r,
        ∀ i, ‖E i x - E i (τ u)‖ ≤ ε := by
  have hn : range σ ∈ 𝓝 (σ x) :=
    ho.mem_nhds (mem_range_self x)
  have hτ : ContinuousAt τ (σ x) :=
    ht.continuousAt hn
  have hsingle (i : Fin 4) :
      ∀ᶠ u in 𝓝 (σ x), ‖E i x - E i (τ u)‖ ≤ ε := by
    have ha : ContinuousAt (fun u => E i (τ u)) (σ x) :=
      (he i).continuousAt.comp hτ
    have hb : ContinuousAt (fun u => ‖E i x - E i (τ u)‖) (σ x) :=
      (continuousAt_const.sub ha).norm
    have hx : ‖E i x - E i (τ (σ x))‖ < ε := by
      rw [hl x, sub_self, norm_zero]
      exact hε
    exact (hb.tendsto.eventually (gt_mem_nhds hx)).mono fun _ h => le_of_lt h
  have hall : ∀ᶠ u in 𝓝 (σ x), ∀ i, ‖E i x - E i (τ u)‖ ≤ ε :=
    eventually_all.mpr hsingle
  have hmem : range σ ∩ {u | ∀ i, ‖E i x - E i (τ u)‖ ≤ ε} ∈ 𝓝 (σ x) :=
    inter_mem hn hall
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  exact ⟨r, hr, fun _ hu => (hsub hu).1, fun _ hu => (hsub hu).2⟩

private theorem localControl
    (σ : Y → Model 3) (τ : Model 3 → Y)
    (ho : IsOpen (range σ)) (hl : LeftInverse τ σ)
    (ht : ContinuousOn τ (range σ))
    (E : Fin 4 → Y → ℝ × Model 3) (he : ∀ i, Continuous (E i))
    (x : Y)
    (A : Fin 4 → (ℝ × Model 3) →L[ℝ] ℝ)
    (hA : ∀ i j, A i (E j x) = if i = j then 1 else 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ Metric.ball (σ x) r ⊆ range σ ∧
      ∀ u ∈ Metric.ball (σ x) r,
        ∀ (l : (ℝ × Model 3) →L[ℝ] ℝ) (b : ℝ), 0 ≤ b →
          (∀ i, ‖l (E i (τ u))‖ ≤ b) → ‖l‖ ≤ C * b := by
  have hdim : Module.finrank ℝ (ℝ × Model 3) = 4 := by
    simp [Module.finrank_prod, Model]
  obtain ⟨D, hD, hfixed⟩ := fixedControl hdim (fun i => E i x) A hA
  obtain ⟨r, hr, hsub, hnear⟩ :=
    sameBallForFour σ τ ho hl ht E he x (1 / (2 * D)) (by positivity)
  refine ⟨r, 2 * D, hr, by positivity, hsub, ?_⟩
  intro u hu l b hb h
  exact movingControl (fun i => E i x) (fun i => E i (τ u))
    hD hfixed (hnear u hu) l b hb h

end Neighborhood

theorem the_actual_four_end_directions_control_every_nearby_stereographic_differential :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    IsOpen (range σ) ∧ (∀ y, E 0 y = (1, 0)) ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ContMDiffOn I (𝓡 4) ∞ Φ D ∧
      (∀ p : B, 1 < p.2.val →
        Φ (Λ p) = j p ∧
        ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
      ∀ x : Y, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        Metric.ball (σ x) r ⊆ range σ ∧
        ∀ u ∈ Metric.ball (σ x) r,
          ∀ (l : F →L[ℝ] ℝ) (b : ℝ), 0 ≤ b →
            (∀ i, ‖l (E i (τ u))‖ ≤ b) → ‖l‖ ≤ C * b := by
  intro K disk ν omega S hν hG e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D j E
  obtain ⟨_, ho, hs, _, τ, hleft, hτ, hκ, hΦ, hD, hB, _⟩ :=
    the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends S e c hc θ hθ
  let κ := fun z : F =>
    (τ z.2, (⟨max 1 z.1, by
      change 0 < max (1 : ℝ) z.1
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
  let Φ := j ∘ κ
  obtain ⟨hcont, _, hframe⟩ :=
    the_very_same_inverse_cylinder_chart_carries_the_four_end_directions
      S hν e σ hs ho κ hκ hD hB
  have hread (p : B) (hp : 1 < p.2.val) :
      Φ (Λ p) = j p ∧
      ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
        actualEndMetricFrame S e (p.1.val, p.2)
          (actual_boundary_cylinder_is_off_surface G e p) 1 i := by
    refine ⟨congrArg j (hB p hp), ?_⟩
    intro i
    exact ((hframe p hp).2 i).2
  refine ⟨ho, fun _ => rfl, τ, hleft, hΦ, hread, ?_⟩
  intro x
  -- Freeze the clock only to identify the dual of the spatially varying frame.
  let p : B := (x, ⟨2, by change (0 : ℝ) < 2; norm_num⟩)
  have hp : 1 < p.2.val := by change (1 : ℝ) < 2; norm_num
  let L := mfderiv I (𝓡 4) Φ (Λ p)
  let Q := S.metricData.metric.tensor (j p)
  let A : Fin 4 → F →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap
      (show F →ₗ[ℝ] ℝ from (Q (L (E i x))).toLinearMap.comp L.toLinearMap)
  have hA (i k : Fin 4) : A i (E k x) = if i = k then 1 else 0 := by
    change S.metricData.metric.tensor (j p)
      (mfderiv I (𝓡 4) Φ (Λ p) (E i p.1))
      (mfderiv I (𝓡 4) Φ (Λ p) (E k p.1)) = _
    rw [(hread p hp).2 i, (hread p hp).2 k]
    exact same_original_full_end_frame_is_orthonormal S hG hν e
      (p.1.val, p.2) hp (actual_boundary_cylinder_is_off_surface G e p) 1 i k
  exact localControl σ τ ho hleft hτ.continuousOn E hcont x A hA

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    IsOpen (range σ) ∧ (∀ y, E 0 y = (1, 0)) ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ContMDiffOn I (𝓡 4) ∞ Φ D ∧
      (∀ p : B, 1 < p.2.val →
        Φ (Λ p) = j p ∧
        ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
      ∀ x : Y, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        Metric.ball (σ x) r ⊆ range σ ∧
        ∀ u ∈ Metric.ball (σ x) r,
          ∀ (l : F →L[ℝ] ℝ) (b : ℝ), 0 ≤ b →
            (∀ i, ‖l (E i (τ u))‖ ≤ b) → ‖l‖ ≤ C * b := the_actual_four_end_directions_control_every_nearby_stereographic_differential.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFourEndDirectionsControlEveryNearbyStereographicDifferential
