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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection

universe u

section Inverse

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} {D : Set F} {χ : X → F} {Φ : F → X}

/-- Both compositions agree with the respective identity maps locally.
Their derivatives are taken at q and at the *same* coordinate χ q. -/
private theorem physicalInverse
    (hU : IsOpen U) (hD : IsOpen D)
    (hχ : ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ χ U)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) (𝓡 4) ∞ Φ D)
    (hleft : ∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q)
    (hright : ∀ z ∈ D, χ (Φ z) = z)
    (q : X) (hq : q ∈ U) :
    (mfderiv (𝓡 4) 𝓘(ℝ, F) χ q).IsInvertible ∧
    (mfderiv (𝓡 4) 𝓘(ℝ, F) χ q).inverse =
      mfderiv 𝓘(ℝ, F) (𝓡 4) Φ (χ q) := by
  obtain ⟨hz, heq⟩ := hleft q hq
  have hnU : U ∈ 𝓝 q := hU.mem_nhds hq
  have hnD : D ∈ 𝓝 (χ q) := hD.mem_nhds hz
  have hχd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) χ q :=
    (hχ.mdifferentiableOn (by simp)).mdifferentiableAt hnU
  have hΦd : MDifferentiableAt 𝓘(ℝ, F) (𝓡 4) Φ (χ q) :=
    (hΦ.mdifferentiableOn (by simp)).mdifferentiableAt hnD
  have hl : Φ ∘ χ =ᶠ[𝓝 q] id := by
    filter_upwards [hnU] with p hp
    exact (hleft p hp).2
  have hr : χ ∘ Φ =ᶠ[𝓝 (χ q)] id := by
    filter_upwards [hnD] with z hz'
    exact hright z hz'
  let d := mfderiv (𝓡 4) 𝓘(ℝ, F) χ q
  let b := mfderiv 𝓘(ℝ, F) (𝓡 4) Φ (χ q)
  have hbd : b.comp d = ContinuousLinearMap.id ℝ _ := by
    have h := mfderiv_comp q hΦd hχd
    rw [hl.mfderiv_eq, mfderiv_id] at h
    apply ContinuousLinearMap.ext
    intro v
    exact (DFunLike.congr_fun h v).symm
  have hdb : d.comp b = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (x := χ q) (y := q) hχd hΦd heq v
    rw [hr.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hdb hbd,
    ContinuousLinearMap.inverse_eq hdb hbd⟩

/-- A translation acts trivially on model tangent vectors. -/
private theorem translateVector (a z v : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y : F => y + a) z v = v := by
  have hd : fderiv ℝ (fun y : F => y + a) z = ContinuousLinearMap.id ℝ F := by
    change fderiv ℝ (fun y : F => id y + a) z = _
    rw [fderiv_add_const, fderiv_id]
  rw [mfderiv_eq_fderiv, hd]
  rfl

/-- No choice of inverse on the complement of the physical region is used. -/
private theorem translatedRead
    (hU : IsOpen U) (hχ : ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ χ U)
    (hi : InjOn χ U) (a : F) :
    let g := fun q => χ q + a
    InjOn g U ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ g U ∧
    ∀ q ∈ U, mfderiv (𝓡 4) 𝓘(ℝ, F) g q = mfderiv (𝓡 4) 𝓘(ℝ, F) χ q := by
  intro g
  let t := fun y : F => y + a
  have ht : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ t :=
    contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  refine ⟨?_, ht.comp_contMDiffOn hχ, ?_⟩
  · intro x hx y hy h
    change χ x + a = χ y + a at h
    exact hi hx hy (add_right_cancel h)
  intro q hq
  have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) χ q :=
    (hχ.mdifferentiableOn (by simp)).mdifferentiableAt (hU.mem_nhds hq)
  have htd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) t (χ q) :=
    ht.mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  exact (mfderiv_comp_apply q htd hd v).trans
    (translateVector a (χ q) (mfderiv (𝓡 4) 𝓘(ℝ, F) χ q v))

end Inverse

theorem the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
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
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    Injective σ ∧ IsOpen D ∧ IsOpen U ∧
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ContMDiffOn I (𝓡 4) ∞ Φ D ∧
      ContMDiffOn (𝓡 4) I ∞ χ U ∧
      (∀ z ∈ D, Φ z ∈ U ∧ χ (Φ z) = z) ∧
      (∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q ∧
        (mfderiv (𝓡 4) I χ q).IsInvertible ∧
        (mfderiv (𝓡 4) I χ q).inverse = mfderiv I (𝓡 4) Φ (χ q)) ∧
      (∀ p : B, 1 < p.2.val →
        Φ (Λ p) = j p ∧ j p ∈ U ∧ χ (j p) = Λ p ∧
        ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
      ∀ s : ℝ,
        let χs := fun q : NativeP S => ((θ q).1 + s, σ (θ q).2)
        InjOn χs U ∧ ContMDiffOn (𝓡 4) I ∞ χs U ∧
        ∀ q ∈ U, mfderiv (𝓡 4) I χs q = mfderiv (𝓡 4) I χ q := by
  intro K disk ν omega S hν e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D j E U χ
  obtain ⟨hi, ho, hs, _, τ, hleft, _, hκ, hΦ, hD, hB, hU, _, hξ, hread, hback, hp⟩ :=
    the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends S e c hc θ hθ
  let κ := fun z : F =>
    (τ z.2, (⟨max 1 z.1, by
      change 0 < max (1 : ℝ) z.1
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
  let Φ := j ∘ κ
  let r := fun q : NativeP S =>
    ((θ q).2, (⟨max 1 (θ q).1, by
      change 0 < max (1 : ℝ) (θ q).1
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
  let ξ := Λ ∘ r
  have hopen : IsOpen D := isOpen_Ioi.prod ho
  obtain ⟨hcont, htime, hframe⟩ :=
    the_very_same_inverse_cylinder_chart_carries_the_four_end_directions
      S hν e σ hs ho κ hκ hD hB
  refine ⟨hi, hopen, hU, hcont, htime, τ, hleft, ?_⟩
  change ContMDiffOn I (𝓡 4) ∞ Φ D ∧ _
  have heq : EqOn χ ξ U := by
    intro q hq
    exact (hread q hq).1.symm
  have hχ : ContMDiffOn (𝓡 4) I ∞ χ U :=
    hξ.congr (fun _ hq => heq hq)
  have hforward : ∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q := by
    intro q hq
    rw [heq hq]
    exact (hread q hq).2
  have hreverse : ∀ z ∈ D, Φ z ∈ U ∧ χ (Φ z) = z := by
    intro z hz
    obtain ⟨hu, hz'⟩ := hback z hz
    exact ⟨hu, (heq hu).trans hz'⟩
  refine ⟨hΦ, hχ, hreverse, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hz, hcomp⟩ := hforward q hq
    exact ⟨hz, hcomp, physicalInverse hU hopen hχ hΦ hforward
      (fun z hz' => (hreverse z hz').2) q hq⟩
  · intro p ht
    have hpoint : Φ (Λ p) = j p := congrArg j (hB p ht)
    obtain ⟨hu, hr⟩ := hp p ht
    have hcoord : χ (j p) = Λ p := by
      calc
        χ (j p) = ξ (j p) := heq hu
        _ = Λ p := congrArg Λ hr
    refine ⟨hpoint, hu, hcoord, ?_⟩
    intro i
    exact ((hframe p ht).2 i).2
  · intro s χs
    have hiχ : InjOn χ U := by
      intro x hx y hy hxy
      calc
        x = Φ (χ x) := (hforward x hx).2.symm
        _ = Φ (χ y) := congrArg Φ hxy
        _ = y := (hforward y hy).2
    have hshift : χs = fun q => χ q + ((s, 0) : F) := by
      funext q
      apply Prod.ext
      · rfl
      · exact (add_zero (σ (θ q).2)).symm
    rw [hshift]
    exact translatedRead hU hχ hiχ (s, 0)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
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
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    Injective σ ∧ IsOpen D ∧ IsOpen U ∧
    (∀ i, Continuous (E i)) ∧
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ContMDiffOn I (𝓡 4) ∞ Φ D ∧
      ContMDiffOn (𝓡 4) I ∞ χ U ∧
      (∀ z ∈ D, Φ z ∈ U ∧ χ (Φ z) = z) ∧
      (∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q ∧
        (mfderiv (𝓡 4) I χ q).IsInvertible ∧
        (mfderiv (𝓡 4) I χ q).inverse = mfderiv I (𝓡 4) Φ (χ q)) ∧
      (∀ p : B, 1 < p.2.val →
        Φ (Λ p) = j p ∧ j p ∈ U ∧ χ (j p) = Λ p ∧
        ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
          actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
      ∀ s : ℝ,
        let χs := fun q : NativeP S => ((θ q).1 + s, σ (θ q).2)
        InjOn χs U ∧ ContMDiffOn (𝓡 4) I ∞ χs U ∧
        ∀ q ∈ U, mfderiv (𝓡 4) I χs q = mfderiv (𝓡 4) I χ q := the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
