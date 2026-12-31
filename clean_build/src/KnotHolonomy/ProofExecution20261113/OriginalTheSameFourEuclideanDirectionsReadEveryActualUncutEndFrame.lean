import KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection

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
open OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFourEuclideanDirectionsReadEveryActualUncutEndFrame

universe u

section ChangeOfCoordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    {D : Set F} {U : Set X} {χ : X → F} {Φ : F → X}

/-- Evaluate the inverse differential at the image of each coordinate.
The right inverse is used before changing any linear coordinates. -/
private theorem inverseAtImage
    (hback : ∀ w ∈ D, Φ w ∈ U ∧ χ (Φ w) = w)
    (hread : ∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q ∧
      (mfderiv (𝓡 4) 𝓘(ℝ, F) χ q).IsInvertible ∧
      (mfderiv (𝓡 4) 𝓘(ℝ, F) χ q).inverse =
        mfderiv 𝓘(ℝ, F) (𝓡 4) Φ (χ q))
    (w : F) (hw : w ∈ D) :
    (mfderiv 𝓘(ℝ, F) (𝓡 4) Φ w).IsInvertible := by
  obtain ⟨hq, hcoord⟩ := hback w hw
  obtain ⟨_, _, hi, hinv⟩ := hread (Φ w) hq
  have h : (mfderiv 𝓘(ℝ, F) (𝓡 4) Φ (χ (Φ w))).IsInvertible := by
    rw [← hinv]
    exact hi.inverse
  rw [hcoord] at h
  exact h

/-- Identify the model tangent spaces at both endpoints explicitly. -/
private theorem linearDifferential
    (D₄ : Model 4 ≃L[ℝ] F) (z : Model 4) :
    let d := mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, F) D₄ z
    d.IsInvertible ∧ ∀ v : F, d (D₄.symm v) = v := by
  intro d
  let source := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let target := NormedSpace.fromTangentSpace (𝕜 := ℝ) (D₄ z)
  have hf : fderiv ℝ D₄ z = D₄.toContinuousLinearMap :=
    D₄.toContinuousLinearMap.hasFDerivAt.fderiv
  have hd : d = target.symm.toContinuousLinearMap.comp
      (D₄.toContinuousLinearMap.comp source.toContinuousLinearMap) := by
    unfold d
    rw [mfderiv_eq_fderiv, hf]
  rw [hd]
  constructor
  · exact ContinuousLinearMap.IsInvertible.comp ContinuousLinearMap.isInvertible_equiv
      (ContinuousLinearMap.IsInvertible.comp ContinuousLinearMap.isInvertible_equiv
        ContinuousLinearMap.isInvertible_equiv)
  · intro v
    change D₄ (D₄.symm v) = v
    exact D₄.apply_symm_apply v

/-- The derivative on the pulled-back domain is invertible there, and
its action can be evaluated on the pullback of any given vector. -/
private theorem pullDifferential
    (hD : IsOpen D)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) (𝓡 4) ∞ Φ D)
    (hi : ∀ w ∈ D, (mfderiv 𝓘(ℝ, F) (𝓡 4) Φ w).IsInvertible)
    (D₄ : Model 4 ≃L[ℝ] F) :
    let I₄ := 𝓘(ℝ, Model 4)
    let φ := Φ ∘ D₄
    let O := D₄ ⁻¹' D
    IsOpen O ∧ ContMDiffOn I₄ (𝓡 4) ∞ φ O ∧
    (∀ z ∈ O, (mfderiv I₄ (𝓡 4) φ z).IsInvertible) ∧
    ∀ w ∈ D, ∀ v : F,
      mfderiv I₄ (𝓡 4) φ (D₄.symm w) (D₄.symm v) =
        mfderiv 𝓘(ℝ, F) (𝓡 4) Φ w v := by
  intro I₄ φ O
  have hs : ContMDiff I₄ 𝓘(ℝ, F) ∞ D₄ := D₄.contDiff.contMDiff
  have hd : ∀ z, MDifferentiableAt I₄ 𝓘(ℝ, F) D₄ z :=
    fun z => (hs z).mdifferentiableAt (by simp)
  have hp : ∀ w ∈ D, MDifferentiableAt 𝓘(ℝ, F) (𝓡 4) Φ w := by
    intro w hw
    exact (hΦ.mdifferentiableOn (by simp)).mdifferentiableAt (hD.mem_nhds hw)
  refine ⟨hD.preimage D₄.continuous,
    hΦ.comp hs.contMDiffOn (Subset.refl _), ?_, ?_⟩
  · intro z hz
    have hcomp := mfderiv_comp z (hp (D₄ z) hz) (hd z)
    unfold φ
    rw [hcomp]
    exact (hi (D₄ z) hz).comp (linearDifferential D₄ z).1
  · intro w hw v
    have h := mfderiv_comp_apply_of_eq
      (x := D₄.symm w) (y := w) (hp w hw) (hd (D₄.symm w))
      (D₄.apply_symm_apply w) (D₄.symm v)
    exact h.trans (congrArg (mfderiv 𝓘(ℝ, F) (𝓡 4) Φ w)
      ((linearDifferential D₄ (D₄.symm w)).2 v))

end ChangeOfCoordinates

section PhysicalPoints

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The product coordinate at time t agrees with the parameter used
by the physical frame, including the positive-time subtype. -/
private theorem physicalPoint
    (e : Bool) (σ : EndBase K e → Model 3)
    (D₄ : Model 4 ≃L[ℝ] (ℝ × Model 3))
    (t : ℝ) (ht : 1 < t) (y : EndBase K e) :
    let T := ↥Completion.PositiveTime
    let p : EndBase K e × T :=
      (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
    let w := (t, σ y)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    1 < p.2.val ∧
    (p.2.val, σ p.1) = w ∧
    w ∈ D ∧ D₄.symm w ∈ D₄ ⁻¹' D := by
  intro T p w D
  have ht' : p.2.val = t := max_eq_right ht.le
  have hw : w ∈ D := ⟨ht, ⟨y, rfl⟩⟩
  refine ⟨ht.trans_eq ht'.symm, ?_, hw, ?_⟩
  · exact Prod.ext ht' rfl
  · change D₄ (D₄.symm w) ∈ D
    rw [D₄.apply_symm_apply]
    exact hw

/-- Every output of the chosen positive cylinder parametrization
has an actual slice witness, even before restriction to the open set. -/
private theorem sliceWitness
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (κ : ℝ × Model 3 → EndBase K e × ↥Completion.PositiveTime)
    (D₄ : Model 4 ≃L[ℝ] (ℝ × Model 3))
    (O : Set (Model 4)) :
    MapsTo ((actualEndMap S.completion e ∘ κ) ∘ D₄) O
      {q : NativeP S | ∃ r : Completion.PositiveTime,
        ∃ x : EndBase K e, q = endSlice S.completion e r x} := by
  intro z _
  exact ⟨(κ (D₄ z)).2, (κ (D₄ z)).1, rfl⟩

end PhysicalPoints

theorem the_same_four_euclidean_directions_read_every_actual_uncut_end_frame :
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
        ∀ t : ℝ, 1 < t → ∀ y : Y,
          let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
          let z := D₄.symm (t, σ y)
          z ∈ O ∧ φ z = j p ∧
          ∀ i, HEq (mfderiv I₄ (𝓡 4) φ z (D₄.symm (E i y)))
            (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i) := by
  intro K disk ν omega S hν e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D j E U χ
  obtain ⟨_, hD, _, _, _, τ, hτ, hΦ, _, hback, hread, hframe, _⟩ :=
    the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction
      S hν e c hc θ hθ
  refine ⟨τ, hτ, ?_⟩
  intro κ Φ D₄ I₄ φ O
  have hinv : ∀ w ∈ D, (mfderiv I (𝓡 4) Φ w).IsInvertible :=
    inverseAtImage (U := U) (χ := χ) (Φ := Φ) hback hread
  obtain ⟨hO, hs, hi, hd⟩ := pullDifferential (Φ := Φ) hD hΦ hinv D₄
  refine ⟨hO, hs, sliceWitness S e κ D₄ O, hi, ?_⟩
  intro t ht y p z
  obtain ⟨hp, hcoord, hw, hz⟩ := physicalPoint e σ D₄ t ht y
  have hw' : Λ p = (t, σ y) := hcoord
  obtain ⟨hpoint, _, _, hvec⟩ := hframe p hp
  have hz' : D₄ z = Λ p := (D₄.apply_symm_apply (t, σ y)).trans hw'.symm
  have hvalue : φ z = j p := (congrArg Φ hz').trans hpoint
  refine ⟨hz, hvalue, ?_⟩
  intro i
  have hdir : mfderiv I₄ (𝓡 4) φ z (D₄.symm (E i y)) =
      mfderiv I (𝓡 4) Φ (t, σ y) (E i y) :=
    hd (t, σ y) hw (E i y)
  have hbase : mfderiv I (𝓡 4) Φ (t, σ y) (E i y) =
      mfderiv I (𝓡 4) Φ (Λ p) (E i y) := by
    rw [hw']
  exact heq_of_eq (hdir.trans (hbase.trans (hvec i)))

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
        ∀ t : ℝ, 1 < t → ∀ y : Y,
          let p : B := (y, ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩)
          let z := D₄.symm (t, σ y)
          z ∈ O ∧ φ z = j p ∧
          ∀ i, HEq (mfderiv I₄ (𝓡 4) φ z (D₄.symm (E i y)))
            (actualEndMetricFrame S e (p.1.val, p.2)
              (actual_boundary_cylinder_is_off_surface G e p) 1 i) := the_same_four_euclidean_directions_read_every_actual_uncut_end_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFourEuclideanDirectionsReadEveryActualUncutEndFrame
