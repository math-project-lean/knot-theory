import KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryGaugeEquationSurvivesEveryPhysicalMove

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal Classical Matrix

open OriginalOneOrdinaryGaugeEquationSurvivesEveryPhysicalMove

local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFourResidualsReachEveryTranslatedGaugePoint

universe u

theorem the_same_four_residuals_reach_every_translated_gauge_point :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G₀ := S.completion
    letI := G₀.ambientT2
    letI := G₀.ambientSecondCountable
    letI := G₀.ambientCharts
    letI := G₀.ambientManifold
    let P := ASDGeometry.Complement G₀
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ U : Set P, IsOpen U →
    ∀ (θ : P → F₃) (V : Set E₄) (Q₀ : E₄ → P),
      Measure.QuasiMeasurePreserving Q₀ (volume.restrict V) μ →
      ∀ (G : ℕ → F₃ → Q) (D : ℕ → P → Fin 4 → F₃)
        (B A Z : ℕ → P → Fin 4 → Q),
      (∀ n : ℕ,
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = θ p ∧ DifferentiableAt ℝ (G n) (θ p) ∧
              ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
                DifferentiableAt ℝ ψ z ∧
                DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
                (∀ x y, R z (x * y) = R z x * R z y) ∧
                (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                  R z x * C i - C i * R z x) ∧
                (∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D n p k) ∧
                (∀ i, C i + (∑ k, M k i • R z (B n p k)) = Bc i ∧
                  C i + (∑ k, M k i • R z (A n p k)) = Ac i ∧
                  (∑ k, M k i • R z (Z n p k)) = Zc i) ∧
                let Y := fun w => R w (G n (ψ w))
                let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                  Bc i * Y z - Y z * Ac i + Zc i * Y z
                ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                  0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧ ∀ i, H i = 0)) →
      ∀ (f : ℕ → P → P) (D₀ T : ℕ → Set P) (χ : ℕ → E₄ → F₃),
      (∀ n,
        let push : P → P := by classical exact (D₀ n).piecewise (f n) id
        MeasurePreserving push (μ.restrict (D₀ n)) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        Q₀ z ∈ D₀ n ∧ f n (Q₀ z) ∈ U ∧ χ n z = θ (f n (Q₀ z))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (G n) p ∧
        (∀ k, fderiv ℝ (G n) p (D n x k) + B n x k * G n p -
          G n p * A n x k + Z n x k * G n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V, ∀ n,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (G n) p ∧
        (∀ k, fderiv ℝ (G n) p (D n x k) + B n x k * G n p -
          G n p * A n x k + Z n x k * G n p = 0)) := by
  intro K disk ν omega S G₀
  let _ := G₀.ambientT2
  let _ := G₀.ambientSecondCountable
  let _ := G₀.ambientCharts
  let _ := G₀.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro μ hgeom U hU θ V Q₀ hQ G D B A Z hlocal f D₀ T χ hpush hpoint
  have hall : ∀ n, ∀ᵐ z ∂volume.restrict V,
      let p := χ n z
      let x := f n (Q₀ z)
      DifferentiableAt ℝ (G n) p ∧
      (∀ k, fderiv ℝ (G n) p (D n x k) + B n x k * G n p -
        G n p * A n x k + Z n x k * G n p = 0) := by
    intro n
    obtain ⟨_, _, hmove⟩ :=
      one_ordinary_gauge_equation_survives_every_physical_move
        S hgeom U hU θ (G n) (D n) (B n) (A n) (Z n) (hlocal n)
    obtain ⟨_, hread⟩ := hmove (D₀ n) (T n) (f n) (hpush n)
    filter_upwards [hread V Q₀ hQ, hpoint n] with z hr hz
    obtain ⟨hD, htarget, he⟩ := hz
    rw [he]
    exact hr.2 hD htarget
  exact ⟨hall, ae_all_iff.mpr hall⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G₀ := S.completion
    letI := G₀.ambientT2
    letI := G₀.ambientSecondCountable
    letI := G₀.ambientCharts
    letI := G₀.ambientManifold
    let P := ASDGeometry.Complement G₀
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    S.GeometryConditions →
    ∀ U : Set P, IsOpen U →
    ∀ (θ : P → F₃) (V : Set E₄) (Q₀ : E₄ → P),
      Measure.QuasiMeasurePreserving Q₀ (volume.restrict V) μ →
      ∀ (G : ℕ → F₃ → Q) (D : ℕ → P → Fin 4 → F₃)
        (B A Z : ℕ → P → Fin 4 → Q),
      (∀ n : ℕ,
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = θ p ∧ DifferentiableAt ℝ (G n) (θ p) ∧
              ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
                DifferentiableAt ℝ ψ z ∧
                DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
                (∀ x y, R z (x * y) = R z x * R z y) ∧
                (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                  R z x * C i - C i * R z x) ∧
                (∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D n p k) ∧
                (∀ i, C i + (∑ k, M k i • R z (B n p k)) = Bc i ∧
                  C i + (∑ k, M k i • R z (A n p k)) = Ac i ∧
                  (∑ k, M k i • R z (Z n p k)) = Zc i) ∧
                let Y := fun w => R w (G n (ψ w))
                let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                  Bc i * Y z - Y z * Ac i + Zc i * Y z
                ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                  0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧ ∀ i, H i = 0)) →
      ∀ (f : ℕ → P → P) (D₀ T : ℕ → Set P) (χ : ℕ → E₄ → F₃),
      (∀ n,
        let push : P → P := by classical exact (D₀ n).piecewise (f n) id
        MeasurePreserving push (μ.restrict (D₀ n)) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        Q₀ z ∈ D₀ n ∧ f n (Q₀ z) ∈ U ∧ χ n z = θ (f n (Q₀ z))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (G n) p ∧
        (∀ k, fderiv ℝ (G n) p (D n x k) + B n x k * G n p -
          G n p * A n x k + Z n x k * G n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V, ∀ n,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (G n) p ∧
        (∀ k, fderiv ℝ (G n) p (D n x k) + B n x k * G n p -
          G n p * A n x k + Z n x k * G n p = 0)) := the_same_four_residuals_reach_every_translated_gauge_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFourResidualsReachEveryTranslatedGaugePoint
