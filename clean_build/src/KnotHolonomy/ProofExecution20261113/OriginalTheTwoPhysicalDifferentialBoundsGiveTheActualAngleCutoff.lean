import KnotHolonomy.ProofExecution20261113.OriginalTheActualFourEndDirectionsControlEveryNearbyStereographicDifferential
import KnotHolonomy.ProofExecution20261113.OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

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
open OriginalASDLinearizationToNativeFredholm
open OriginalTheActualFourEndDirectionsControlEveryNearbyStereographicDifferential
open OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalDifferentialBoundsGiveTheActualAngleCutoff

universe u

private theorem spatialRestriction
    (H : ℝ × Model 3 → ℝ) (t : ℝ) (u : Model 3)
    (hd : DifferentiableAt ℝ H (t, u)) :
    DifferentiableAt ℝ (fun v => H (t, v)) u ∧
      ‖fderiv ℝ (fun v => H (t, v)) u‖ ≤ ‖fderiv ℝ H (t, u)‖ := by
  have ha : HasFDerivAt (fun v : Model 3 => (t, v))
      (ContinuousLinearMap.inr ℝ ℝ (Model 3)) u :=
    hasFDerivAt_prodMk_right t u
  have hh := hd.hasFDerivAt.comp u ha
  refine ⟨hh.differentiableAt, ?_⟩
  change ‖fderiv ℝ (H ∘ fun v => (t, v)) u‖ ≤ _
  rw [hh.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ H (t, u) (0, v)‖ ≤ _
  have hnorm : ‖((0 : ℝ), v)‖ = ‖v‖ := by
    simp [Prod.norm_def]
  exact (fderiv ℝ H (t, u)).le_opNorm (0, v) |>.trans_eq (by rw [hnorm])

private theorem timeRestriction
    (H : ℝ × Model 3 → ℝ) (t : ℝ) (u : Model 3)
    (hd : DifferentiableAt ℝ H (t, u)) :
    HasDerivAt (fun s => H (s, u)) (fderiv ℝ H (t, u) (1, 0)) t := by
  have ha : HasDerivAt (fun s => (s, u)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  exact hd.hasFDerivAt.comp_hasDerivAt t ha

private theorem onAxis
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (c₀ : Completion.Ambient disk → ℝ)
    (haxis : ∀ s, c₀ (Completion.surfaceMap disk s) = 1)
    (e : Bool) (x : UnitS3) (t : ↥Completion.PositiveTime)
    (hx : x ∈ range (fun z : Circle => ASDGeometry.endKnot (K := K) e z)) :
    c₀ (ASDGeometry.openEndMap (d := disk) e (x, t)) = 1 := by
  have hmem : ASDGeometry.openEndMap (d := disk) e (x, t) ∈
      range (Completion.surfaceMap disk) := by
    cases e with
    | false =>
      change (x, t) ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.innerOpenEnd_surface_preimage]
      exact hx
    | true =>
      change (x, t) ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.outerOpenEnd_surface_preimage]
      exact hx
  obtain ⟨s, hs⟩ := hmem
  rw [← hs]
  exact haxis s

theorem the_two_physical_differential_bounds_give_the_actual_angle_cutoff :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    let g := fun q : P => c₀ q.val
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g →
    (∀ e : Bool, ∃ R δ C : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ p : EndBase K e × ↥Completion.PositiveTime, R ≤ p.2.val →
        ∀ i, ‖mvfderiv (𝓡 4) g (actualEndMap G e p)
          (actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i)‖ ≤
              C * Real.exp (-δ * p.2.val)) →
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    IsCompact {q : P | g q ≤ 0} := by
  intro K disk ν omega S hν hG hcharts G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P c₀ hc₀ haxis g hg hdecay
  refine And.imp id And.left
    (both_actual_ends_and_the_axis_give_one_compact_test_for_all_bad_angles
      G c₀ hc₀ haxis ?_)
  intro e L O Y σ
  obtain ⟨c, hc, θ, hθ⟩ := hcharts e
  obtain ⟨R, δ, C, hR, hδ, hC, htest⟩ := hdecay e
  obtain ⟨ho, hzero, τ, hl, hΦ, hread, hlocal⟩ :=
    the_actual_four_end_directions_control_every_nearby_stereographic_differential S hν hG e c hc θ hθ
  let T := ↥Completion.PositiveTime
  let F := ℝ × Model 3
  let I := 𝓘(ℝ, F)
  let B := Y × T
  let D := Ioi (1 : ℝ) ×ˢ range σ
  let j := actualEndMap G e
  let Λ := fun p : B => (p.2.val, σ p.1)
  let E : Fin 4 → Y → F :=
    Fin.cons (fun _ => (1, 0)) (fun k y =>
      (0, mfderiv (𝓡 3) (𝓡 3) σ y
        (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
  let clock : ℝ → T := fun t => ⟨max 1 t, by
    change 0 < max (1 : ℝ) t
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  let κ : F → B := fun z => (τ z.2, clock z.1)
  let Φ := j ∘ κ
  let H := g ∘ Φ
  let a := fun (t : ℝ) (x : UnitS3) =>
    c₀ (ASDGeometry.openEndMap (d := disk) e (x, clock t))
  let d := fun (t : ℝ) (x : UnitS3) =>
    fderiv ℝ H (t, stereographic' 3 (L (1 : Circle)) x) (1, 0)
  have hclock (t : ℝ) (ht : R ≤ t) : (clock t).val = t :=
    max_eq_right (hR.le.trans ht)
  have hvalue (t : ℝ) (x : Y) : H (t, σ x) = a t x.val := by
    change g (j (τ (σ x), clock t)) = _
    exact congrArg (fun y => g (j (y, clock t))) (hl x)
  have hop : IsOpen D := isOpen_Ioi.prod ho
  have hfull (p : B) (hp : R ≤ p.2.val) :
      DifferentiableAt ℝ H (Λ p) ∧
      ∀ i, ‖fderiv ℝ H (Λ p) (E i p.1)‖ ≤ C * Real.exp (-δ * p.2.val) := by
    have ht : 1 < p.2.val := hR.trans_le hp
    have hn : D ∈ 𝓝 (Λ p) :=
      hop.mem_nhds ⟨ht, mem_range_self p.1⟩
    have hd : MDifferentiableAt I (𝓡 4) Φ (Λ p) :=
      (hΦ.mdifferentiableOn (by simp)).mdifferentiableAt hn
    have hgm := hg.mdifferentiable (by simp)
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp
      ((hgm (Φ (Λ p))).comp (Λ p) hd), ?_⟩
    intro i
    have he := mvfderiv_comp_apply_of_eq (Λ p) (hgm (j p)) hd
      (hread p ht).1 (E i p.1)
    rw [mvfderiv_eq_fderiv, (hread p ht).2 i] at he
    change fderiv ℝ H (Λ p) (E i p.1) = _ at he
    rw [he]
    exact htest p hp i
  have hslice (t : ℝ) (ht : R ≤ t) (x : Y) :
      DifferentiableAt ℝ H (t, σ x) ∧
      ∀ i, ‖fderiv ℝ H (t, σ x) (E i x)‖ ≤ C * Real.exp (-δ * t) := by
    have hp : R ≤ (clock t).val := by rw [hclock t ht]; exact ht
    have ha := hfull (x, clock t) hp
    change DifferentiableAt ℝ H ((clock t).val, σ x) ∧
      ∀ i, ‖fderiv ℝ H ((clock t).val, σ x) (E i x)‖ ≤
        C * Real.exp (-δ * (clock t).val) at ha
    rw [hclock t ht] at ha
    exact ha
  refine ⟨a, d, R, δ, C, hR.le, hδ, hC, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have he : clock t = (⟨t, by change 0 < t; linarith⟩ : T) :=
      Subtype.ext (hclock t ht)
    unfold a
    rw [he]
  · intro t _ z hz
    have hz' : z ∈ range (fun w : Circle => L w) := by
      by_contra h
      exact hz h
    exact onAxis G c₀ haxis e z (clock t) hz'
  · intro z hz t ht
    let x : Y := ⟨z, hz⟩
    obtain ⟨hd, hb⟩ := hslice t ht x
    refine ⟨?_, ?_⟩
    · exact (timeRestriction H t (σ x) hd).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hvalue s x).symm)
    · have he : E 0 x = (1, 0) := hzero x
      have hh := hb 0
      rw [he] at hh
      exact hh
  intro x
  obtain ⟨r, A, hr, hA, hsub, hbound⟩ := hlocal x
  refine ⟨r, A * C, hr, mul_nonneg hA hC, ?_⟩
  intro t ht
  refine ⟨fun u => H (t, u), fun y _ => hvalue t y, ?_⟩
  intro u hu
  obtain ⟨y, rfl⟩ := hsub hu
  obtain ⟨hd, hb⟩ := hslice t ht y
  obtain ⟨hs, hnorm⟩ := spatialRestriction H t (σ y) hd
  refine ⟨hs, hnorm.trans ?_⟩
  rw [mul_assoc]
  apply hbound (σ y) hu (fderiv ℝ H (t, σ y)) _
    (mul_nonneg hC (Real.exp_pos _).le)
  intro i
  rw [hl y]
  exact hb i

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    let g := fun q : P => c₀ q.val
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g →
    (∀ e : Bool, ∃ R δ C : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ p : EndBase K e × ↥Completion.PositiveTime, R ≤ p.2.val →
        ∀ i, ‖mvfderiv (𝓡 4) g (actualEndMap G e p)
          (actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i)‖ ≤
              C * Real.exp (-δ * p.2.val)) →
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    IsCompact {q : P | g q ≤ 0} := the_two_physical_differential_bounds_give_the_actual_angle_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalDifferentialBoundsGiveTheActualAngleCutoff
