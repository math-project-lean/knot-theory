import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourEuclideanDirectionsReadEveryActualUncutEndFrame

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
open OriginalTheSameFourEuclideanDirectionsReadEveryActualUncutEndFrame
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open scoped Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoMixedGermsUseOnlyOneReadInEveryActualFrame

universe u

private theorem sameRead {X : Type*} {V : X → Type*}
    (C : ∀ q, V q → Matrix2) {a b : X} {v : V a} {w : V b}
    (hab : a = b) (hvw : HEq v w) : C a v = C b w := by
  subst b
  exact congrArg (C a) (eq_of_heq hvw)

section Germs

local notation "P" => (ℝ × Model 3)

variable {Y : Type*} (σ : Y → Model 3)
    (E : Fin 4 → Y → P) (D₄ : Model 4 ≃L[ℝ] P)

/-- Recover a spatial witness from the actual image of s. -/
private theorem coordinateWitness
    (s : Model 4) (hs : s ∈ D₄ ⁻¹' (Ioi (1 : ℝ) ×ˢ range σ)) :
    ∃ y : Y, 1 < (D₄ s).1 ∧
      D₄ s = ((D₄ s).1, σ y) ∧ D₄.symm ((D₄ s).1, σ y) = s := by
  obtain ⟨y, hy⟩ := hs.2
  have he : D₄ s = ((D₄ s).1, σ y) := Prod.ext rfl hy.symm
  exact ⟨y, hs.1, he, (congrArg D₄.symm he.symm).trans (D₄.symm_apply_apply s)⟩

/-- The line parallel to the zeroth vector leaves the spatial witness fixed. -/
private theorem sameSection
    (hE : ∀ y, E 0 y = (1, 0))
    (t : ℝ) (y : Y) (h : ℝ) :
    let p : P := (t, σ y)
    let z := D₄.symm p
    let u := D₄.symm (E 0 y)
    p + h • E 0 y = (t + h, σ y) ∧
    z + h • u = D₄.symm (t + h, σ y) := by
  intro p z u
  have hp : p + h • E 0 y = (t + h, σ y) := by
    rw [hE]
    apply Prod.ext
    · change t + h * 1 = t + h
      rw [mul_one]
    · change σ y + h • (0 : Model 3) = σ y
      rw [smul_zero, add_zero]
  refine ⟨hp, ?_⟩
  rw [← hp, map_add, map_smul]

private theorem twoGerms
    (hE : ∀ y, E 0 y = (1, 0))
    (hO : IsOpen (D₄ ⁻¹' (Ioi (1 : ℝ) ×ˢ range σ)))
    (R : Model 4 → Model 4 → Matrix2)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (ρ : Q →L[ℝ] Matrix2)
    (B₀ : Fin 4 → Y → Q) (L : Fin 4 → P → Q)
    (hzero : ∀ y, B₀ 0 y = 0)
    (hread : ∀ t : ℝ, 1 < t → ∀ y i,
      R (D₄.symm (t, σ y)) (D₄.symm (E i y)) = ρ (B₀ i y + L i (t, σ y)))
    (t : ℝ) (ht : 1 < t) (y : Y) :
    let p : P := (t, σ y)
    let z := D₄.symm p
    let u := fun i => D₄.symm (E i y)
    ∀ A : Model 4 → Model 4 →L[ℝ] Matrix2,
      (∀ᶠ s in 𝓝 z, ∀ v, A s v = R s v) →
      (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D₄ s))) ∧
      (∀ i, ∀ᶠ h : ℝ in 𝓝 0,
        A (z + h • u 0) (u i) = ρ (B₀ i y + L i (p + h • E 0 y))) := by
  intro p z u A hA
  have hz : z ∈ D₄ ⁻¹' (Ioi (1 : ℝ) ×ˢ range σ) := by
    change D₄ (D₄.symm p) ∈ Ioi (1 : ℝ) ×ˢ range σ
    rw [D₄.apply_symm_apply]
    exact ⟨ht, ⟨y, rfl⟩⟩
  constructor
  · filter_upwards [hO.mem_nhds hz, hA] with s hs ha
    obtain ⟨x, hx, he, hinv⟩ := coordinateWitness σ D₄ s hs
    have hr := hread (D₄ s).1 hx x 0
    rw [hinv, ← he, hzero, zero_add] at hr
    have hu : u 0 = D₄.symm (E 0 x) :=
      congrArg D₄.symm ((hE y).trans (hE x).symm)
    exact (ha _).trans ((congrArg (R s) hu).trans hr)
  · intro i
    have hline : Tendsto (fun h : ℝ => z + h • u 0) (𝓝 0) (𝓝 z) := by
      have hc : Continuous (fun h : ℝ => z + h • u 0) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto (0 : ℝ))
    have htime : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
      have hc : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.tendsto (0 : ℝ)
    filter_upwards [hline.eventually hA, htime.eventually (Ioi_mem_nhds ht)] with h ha hh
    obtain ⟨hp, hl⟩ := sameSection σ E D₄ hE t y h
    refine (ha (u i)).trans ?_
    rw [hl, hp]
    exact hread (t + h) hh y i

end Germs

theorem the_two_mixed_germs_use_only_one_read_in_every_actual_frame :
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
    let _I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let _U := nativeEndRegion G e
    let _χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ∀ D₄ : Model 4 ≃L[ℝ] F,
        let I₄ := 𝓘(ℝ, Model 4)
        let φ := Φ ∘ D₄
        let O := D₄ ⁻¹' D
        IsOpen O ∧ ContMDiffOn I₄ (𝓡 4) ∞ φ O ∧
        MapsTo φ O {q : NativeP S | ∃ r : Completion.PositiveTime,
          ∃ x : Y, q = endSlice G e r x} ∧
        (∀ z ∈ O, (mfderiv I₄ (𝓡 4) φ z).IsInvertible) ∧
        (∀ t : ℝ, 1 < t → ∀ y : Y,
          let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
          let z := D₄.symm (t, σ y)
          z ∈ O ∧ φ z = j p ∧
          ∀ i, HEq (mfderiv I₄ (𝓡 4) φ z (D₄.symm (E i y)))
            (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i)) ∧
        ∀ (C : ∀ q : NativeP S, TangentSpace (𝓡 4) q → Matrix2)
          {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
          (ρ : Q →L[ℝ] Matrix2)
          (B₀ : Fin 4 → Y → Q) (L : Fin 4 → F → Q),
          (∀ y, B₀ 0 y = 0) →
          (∀ t : ℝ, 1 < t → ∀ (y : Y) (i : Fin 4),
            let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
            C (j p) (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i) =
                ρ (B₀ i y + L i (t, σ y))) →
          ∀ t : ℝ, 1 < t → ∀ y : Y,
            let p : F := (t, σ y)
            let z := D₄.symm p
            let u := fun i => D₄.symm (E i y)
            ∀ A : Model 4 → Model 4 →L[ℝ] Matrix2,
              (∀ᶠ s in 𝓝 z, ∀ v, A s v = C (φ s) (mfderiv I₄ (𝓡 4) φ s v)) →
              (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D₄ s))) ∧
              (∀ i, ∀ᶠ h : ℝ in 𝓝 0,
                A (z + h • u 0) (u i) = ρ (B₀ i y + L i (p + h • E 0 y))) := by
  intro K disk ν omega S hν e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F _I B σ _Λ D j E _U _χ
  obtain ⟨τ, hτ, hchart⟩ :=
    the_same_four_euclidean_directions_read_every_actual_uncut_end_frame
      S hν e c hc θ hθ
  refine ⟨τ, hτ, ?_⟩
  intro κ Φ D₄ I₄ φ O
  obtain ⟨hO, hs, hm, hi, hframe⟩ := hchart D₄
  refine ⟨hO, hs, hm, hi, hframe, ?_⟩
  intro C Q _ _ ρ B₀ L hzero hread t ht y
  let R := fun (s v : Model 4) => C (φ s) (mfderiv I₄ (𝓡 4) φ s v)
  have hE : ∀ x : Y, E 0 x = (1, 0) := fun _ => rfl
  refine twoGerms σ E D₄ hE hO R ρ B₀ L hzero ?_ t ht y
  intro r hr x i
  obtain ⟨_, he, hv⟩ := hframe r hr x
  exact (sameRead (V := fun q : NativeP S => TangentSpace (𝓡 4) q)
    C he (hv i)).trans (hread r hr x i)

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
    let _I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let _U := nativeEndRegion G e
    let _χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let Φ := j ∘ κ
      ∀ D₄ : Model 4 ≃L[ℝ] F,
        let I₄ := 𝓘(ℝ, Model 4)
        let φ := Φ ∘ D₄
        let O := D₄ ⁻¹' D
        IsOpen O ∧ ContMDiffOn I₄ (𝓡 4) ∞ φ O ∧
        MapsTo φ O {q : NativeP S | ∃ r : Completion.PositiveTime,
          ∃ x : Y, q = endSlice G e r x} ∧
        (∀ z ∈ O, (mfderiv I₄ (𝓡 4) φ z).IsInvertible) ∧
        (∀ t : ℝ, 1 < t → ∀ y : Y,
          let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
          let z := D₄.symm (t, σ y)
          z ∈ O ∧ φ z = j p ∧
          ∀ i, HEq (mfderiv I₄ (𝓡 4) φ z (D₄.symm (E i y)))
            (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i)) ∧
        ∀ (C : ∀ q : NativeP S, TangentSpace (𝓡 4) q → Matrix2)
          {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
          (ρ : Q →L[ℝ] Matrix2)
          (B₀ : Fin 4 → Y → Q) (L : Fin 4 → F → Q),
          (∀ y, B₀ 0 y = 0) →
          (∀ t : ℝ, 1 < t → ∀ (y : Y) (i : Fin 4),
            let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
            C (j p) (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i) =
                ρ (B₀ i y + L i (t, σ y))) →
          ∀ t : ℝ, 1 < t → ∀ y : Y,
            let p : F := (t, σ y)
            let z := D₄.symm p
            let u := fun i => D₄.symm (E i y)
            ∀ A : Model 4 → Model 4 →L[ℝ] Matrix2,
              (∀ᶠ s in 𝓝 z, ∀ v, A s v = C (φ s) (mfderiv I₄ (𝓡 4) φ s v)) →
              (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D₄ s))) ∧
              (∀ i, ∀ᶠ h : ℝ in 𝓝 0,
                A (z + h • u 0) (u i) = ρ (B₀ i y + L i (p + h • E 0 y))) := the_two_mixed_germs_use_only_one_read_in_every_actual_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoMixedGermsUseOnlyOneReadInEveryActualFrame
