import KnotHolonomy.ProofExecution20261113.OriginalEveryEndPointCarriesOneConstantSectionForAllShiftedColumns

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
open OriginalEveryEndPointCarriesOneConstantSectionForAllShiftedColumns

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothEndSectionGivesTheFourActualDerivativeWitnesses

universe u

theorem one_smooth_end_section_gives_the_four_actual_derivative_witnesses :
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
    let _j := actualEndMap G e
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
    let X := Model 4
    let Γ := ASDAdjoint.Section S.bundle
    ∀ (O : Set X) (Q : X → NativeP S) (M : X → Matrix (Fin 4) (Fin 4) ℝ)
      (D : X → Fin 4 → Model 4),
      MapsTo Q O U →
      (∀ z ∈ O, ContinuousAt Q z) →
      (∀ z ∈ O, ∀ i, D z i = ∑ k, M z k i • Fₖ (Q z) k) →
      let a := fun z (γ : Γ) => R (Q z) (γ (Q z))
      ∀ z ∈ O,
      Function.Surjective (a z) ∧
      (∃ A : S.bundle.Fiber (Q z) ≃ₗᵢ[ℂ] SU2Model,
        (∀ v : S.bundle.Fiber (Q z), A v = ASDReference.endCoefficient S.bundle e (Q z) v) ∧
        ∀ (γ : ASDAdjoint.Section S.bundle) (v : S.bundle.Fiber (Q z)),
          ASDAdjoint.AdjointFiber.toEnd _ (R (Q z) (γ (Q z))) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd _ (γ (Q z)) v)) ∧
      ∀ v : ASDAdjoint.AdjointModel, ∃ γ : Γ,
        ASDAdjoint.SmoothSection S.bundle J γ ∧
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ∀ i, ∃ δ : Γ,
          δ (Q z) = S.nativeAdjoint.val γ (Q z) (D z i) ∧
          ∀ s : ℝ,
            let B := fun k =>
              SU2HilbertTrace.toMatrix (b₀ k ((θ (Q z)).1 + s, (θ (Q z)).2))
            m (a z δ) = ∑ k, M z k i • (B k * m v - m v * B k) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D₀ j E U χ dχ Fₖ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro R C₀ v₀ b₀ m X Γ O Q M D hmap hcont hD a z hz
  obtain ⟨hsurj, hact, hread⟩ :=
    every_end_point_carries_one_constant_section_for_all_shifted_columns
      S hν e c hc θ hθ hGeom (Q z) (hmap hz)
  refine ⟨hsurj, hact, ?_⟩
  intro v
  obtain ⟨γ, hγ, hgerm, hcols⟩ := hread v
  refine ⟨γ, hγ, (hcont z hz).tendsto.eventually hgerm, ?_⟩
  intro i
  let δ : Γ := fun p => S.nativeAdjoint.val γ p (D z i)
  refine ⟨δ, rfl, ?_⟩
  intro s B'
  change m (R (Q z) (S.nativeAdjoint.val γ (Q z) (D z i))) = _
  rw [hD z hz i]
  exact hcols s (fun k => M z k i)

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
    let _j := actualEndMap G e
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
    let X := Model 4
    let Γ := ASDAdjoint.Section S.bundle
    ∀ (O : Set X) (Q : X → NativeP S) (M : X → Matrix (Fin 4) (Fin 4) ℝ)
      (D : X → Fin 4 → Model 4),
      MapsTo Q O U →
      (∀ z ∈ O, ContinuousAt Q z) →
      (∀ z ∈ O, ∀ i, D z i = ∑ k, M z k i • Fₖ (Q z) k) →
      let a := fun z (γ : Γ) => R (Q z) (γ (Q z))
      ∀ z ∈ O,
      Function.Surjective (a z) ∧
      (∃ A : S.bundle.Fiber (Q z) ≃ₗᵢ[ℂ] SU2Model,
        (∀ v : S.bundle.Fiber (Q z), A v = ASDReference.endCoefficient S.bundle e (Q z) v) ∧
        ∀ (γ : ASDAdjoint.Section S.bundle) (v : S.bundle.Fiber (Q z)),
          ASDAdjoint.AdjointFiber.toEnd _ (R (Q z) (γ (Q z))) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd _ (γ (Q z)) v)) ∧
      ∀ v : ASDAdjoint.AdjointModel, ∃ γ : Γ,
        ASDAdjoint.SmoothSection S.bundle J γ ∧
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ∀ i, ∃ δ : Γ,
          δ (Q z) = S.nativeAdjoint.val γ (Q z) (D z i) ∧
          ∀ s : ℝ,
            let B := fun k =>
              SU2HilbertTrace.toMatrix (b₀ k ((θ (Q z)).1 + s, (θ (Q z)).2))
            m (a z δ) = ∑ k, M z k i • (B k * m v - m v * B k) := one_smooth_end_section_gives_the_four_actual_derivative_witnesses.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothEndSectionGivesTheFourActualDerivativeWitnesses
