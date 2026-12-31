import KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
import KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryEndPointCarriesOneConstantSectionForAllShiftedColumns

universe u

/-- The inverse of the supplied homeomorphism recovers a positive time
strictly inside the uncut cylinder, with the exact prescribed reading. -/
private theorem recover_point
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (θ : NativeP S → ℝ × EndBase K e)
    (hθ : ∀ x, θ (c x).val = endTimeProduct K e x)
    (q : NativeP S) (hq : q ∈ nativeEndRegion S.completion e) :
    ∃ p : EndBase K e × ↥Completion.PositiveTime,
      1 < p.2.val ∧ q = actualEndMap S.completion e p ∧ θ q = (p.2.val, p.1) := by
  obtain ⟨x, hx⟩ := c.surjective ⟨q, hq⟩
  have hval : (c x).val = q := congrArg Subtype.val hx
  have ht : 1 < x.2.val := x.2.property
  let t : Completion.PositiveTime := ⟨x.2.val, zero_lt_one.trans ht⟩
  refine ⟨(x.1, t), ht, ?_, ?_⟩
  · refine hval.symm.trans ?_
    apply Subtype.ext
    exact hc.1 x
  · exact (congrArg θ hval.symm).trans (hθ x)

/-- Evaluate the inverse differential at the point given by the cylinder.
The coordinate of that point and the argument of the differential are
both recovered from the same inverse chart. -/
private theorem physical_frame :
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
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let _U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    ∀ (p : B) (_ht : 1 < p.2.val) (_hread : θ (j p) = (p.2.val, p.1)),
      ∀ k, Fₖ (j p) k =
        actualEndMetricFrame S e (p.1.val, p.2)
          (actual_boundary_cylinder_is_off_surface G e p) 1 k := by
  intro K disk ν omega S hν e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D₀ j E U χ dχ Fₖ p ht hread k
  obtain ⟨_, _, _, _, _, τ, _, hinv⟩ :=
    the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction
      S hν e c hc θ hθ
  let κ := fun z : F =>
    (τ z.2, (⟨max 1 z.1, by
      change 0 < max (1 : ℝ) z.1
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
  let Φ := j ∘ κ
  have hpoint := hinv.2.2.2.2.1 p ht
  have hcoord : χ (j p) = Λ p := hpoint.2.2.1
  have hmem : j p ∈ U := hpoint.2.1
  have hder : (dχ (j p)).inverse = mfderiv I (𝓡 4) Φ (χ (j p)) :=
    (hinv.2.2.2.1 (j p) hmem).2.2.2
  have hy : (θ (j p)).2 = p.1 := congrArg Prod.snd hread
  change (dχ (j p)).inverse (E k (θ (j p)).2) = _
  rw [hder, hcoord, hy]
  exact hpoint.2.2.2 k

/-- Shifting the real coordinate leaves each boundary entry unchanged.
The zero slot and the tangent slots use the actual Hilbert identification. -/
private theorem shifted_boundary
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (p : EndBase K e × ↥Completion.PositiveTime) :
    let G := S.completion
    let Y := EndBase K e
    let y := ASDGeometry.endBoundaryPoint G e (p.1.val, p.2)
      (actual_boundary_cylinder_is_off_surface G e p)
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j => C₀.val y (v₀ y j))
    ∀ (t : ℝ) (k : Fin 4), SU2HilbertTrace.toMatrix (b₀ k (t, p.1)) = B k := by
  intro G Y y C₀ v₀ b₀ B t k
  have hy : y = p.1 := Subtype.ext rfl
  cases k using Fin.cases with
  | zero =>
    change SU2HilbertTrace.toMatrix 0 = 0
    exact map_zero _
  | succ j =>
    change SU2HilbertTrace.toMatrix (SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.1 (v₀ p.1 j))) =
        C₀.val y (v₀ y j)
    rw [hy, SU2HilbertTrace.toMatrix_symm, GaugeGeometry.tangentFormToSU2_coe]

theorem every_end_point_carries_one_constant_section_for_all_shifted_columns :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ _hGeom : S.GeometryConditions,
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
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let R := originalActualAdjointEndCoefficientLinear S.bundle e
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    ∀ q ∈ U,
      Function.Surjective (fun γ : ASDAdjoint.Section S.bundle => R q (γ q)) ∧
      (∃ A : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model,
        (∀ v : S.bundle.Fiber q, A v = ASDReference.endCoefficient S.bundle e q v) ∧
        ∀ (γ : ASDAdjoint.Section S.bundle) (v : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (R q (γ q)) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v)) ∧
      ∀ v : ASDAdjoint.AdjointModel, ∃ γ : ASDAdjoint.Section S.bundle,
        ASDAdjoint.SmoothSection S.bundle J γ ∧
        (∀ᶠ p in 𝓝 q, R p (γ p) = v) ∧
        ∀ (s : ℝ) (w : Fin 4 → ℝ),
          let B := fun k => SU2HilbertTrace.toMatrix (b₀ k ((θ q).1 + s, (θ q).2))
          m (R q (S.nativeAdjoint.val γ q (∑ k, w k • Fₖ q k))) =
            ∑ k, w k • (B k * m v - m v * B k) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D₀ j E U χ dχ Fₖ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro R C₀ v₀ b₀ m q hq
  obtain ⟨p, ht, hqj, hread⟩ := recover_point S e c hc θ hθ q hq
  subst q
  have hframe := physical_frame S hν e c hc θ hθ p ht hread
  let x := (p.1.val, p.2)
  have hx := actual_boundary_cylinder_is_off_surface G e p
  let y := ASDGeometry.endBoundaryPoint G e x hx
  let L := actualEndMetricFrame S e x hx 1
  let C : Fin 4 → Matrix2 := Fin.cons 0 (fun k => C₀.val y (v₀ y k))
  obtain ⟨hsections, hsurj, hact⟩ :=
    the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
      S hGeom e x ht hx
  refine ⟨hsurj, hact, ?_⟩
  intro v
  obtain ⟨γ, hγ, hgerm, hrows⟩ := hsections v
  refine ⟨γ, hγ, hgerm, ?_⟩
  intro s w B'
  have hb : ∀ k, B' k = C k := by
    intro k
    change SU2HilbertTrace.toMatrix
      (b₀ k ((θ (actualEndMap G e p)).1 + s, (θ (actualEndMap G e p)).2)) = _
    rw [hread]
    exact shifted_boundary S e p (p.2.val + s) k
  have hrow : ∀ k,
      m (R (j p) (S.nativeAdjoint.val γ (j p) (Fₖ (j p) k))) =
        B' k * m v - m v * B' k := by
    intro k
    have hf : Fₖ (j p) k = L k := hframe k
    rw [hf, hb k]
    exact hrows k
  calc
    _ = ∑ k, w k • m (R (j p) (S.nativeAdjoint.val γ (j p) (Fₖ (j p) k))) := by
      simp only [m, map_sum, map_smul]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hrow k]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ _hGeom : S.GeometryConditions,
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
    let _Λ := fun p : B => (p.2.val, σ p.1)
    let _D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    let E : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχ : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) I χ q
    let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let R := originalActualAdjointEndCoefficientLinear S.bundle e
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    ∀ q ∈ U,
      Function.Surjective (fun γ : ASDAdjoint.Section S.bundle => R q (γ q)) ∧
      (∃ A : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model,
        (∀ v : S.bundle.Fiber q, A v = ASDReference.endCoefficient S.bundle e q v) ∧
        ∀ (γ : ASDAdjoint.Section S.bundle) (v : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (R q (γ q)) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v)) ∧
      ∀ v : ASDAdjoint.AdjointModel, ∃ γ : ASDAdjoint.Section S.bundle,
        ASDAdjoint.SmoothSection S.bundle J γ ∧
        (∀ᶠ p in 𝓝 q, R p (γ p) = v) ∧
        ∀ (s : ℝ) (w : Fin 4 → ℝ),
          let B := fun k => SU2HilbertTrace.toMatrix (b₀ k ((θ q).1 + s, (θ q).2))
          m (R q (S.nativeAdjoint.val γ q (∑ k, w k • Fₖ q k))) =
            ∑ k, w k • (B k * m v - m v * B k) := every_end_point_carries_one_constant_section_for_all_shifted_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryEndPointCarriesOneConstantSectionForAllShiftedColumns
