import KnotHolonomy.ProofExecution20261113.OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections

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

open OriginalEveryRegularAffineReadDescendsDirectlyToTheUnmeasuredPhysicalPredicate
open OriginalOnePhysicalGaugeRowTransfersThroughTheSameFourProductDirections

local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryGaugeEquationSurvivesEveryPhysicalMove

universe u

/-- Pull back both implications together, without a measurability
assumption on the residuals or on the physical coordinate function. -/
private theorem read_both {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {U D₀ : Set X} {f : X → X} {Good : X → Prop}
    (h₁ : ∀ᵐ p ∂μ, p ∈ U → Good p)
    (h₂ : ∀ᵐ p ∂μ, p ∈ D₀ → f p ∈ U → Good (f p))
    (V : Set E₄) (Q₀ : E₄ → X)
    (hQ : Measure.QuasiMeasurePreserving Q₀ (volume.restrict V) μ) :
    ∀ᵐ z ∂volume.restrict V, (Q₀ z ∈ U → Good (Q₀ z)) ∧
      (Q₀ z ∈ D₀ → f (Q₀ z) ∈ U → Good (f (Q₀ z))) := by
  exact hQ.ae (h₁.and h₂)

/-- Invert the chart equation at each ordinary point before descending
to the physical space. All four directions use the same derivative. -/
theorem one_ordinary_gauge_equation_survives_every_physical_move :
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
    ∀ (θ : P → F₃) (G : F₃ → Q) (D : P → Fin 4 → F₃) (B A Z : P → Fin 4 → Q),
      let Good := fun p => DifferentiableAt ℝ G (θ p) ∧
        ∀ k, fderiv ℝ G (θ p) (D p k) + B p k * G (θ p) -
          G (θ p) * A p k + Z p k * G (θ p) = 0
      (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
        let c := extChartAt (𝓡 4) a
        IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
        α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
        ∃ (χ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q),
          ∀ᵐ z ∂volume.restrict O,
            let p := c.symm (α z)
            χ z = θ p ∧ DifferentiableAt ℝ G (θ p) ∧
            ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
              DifferentiableAt ℝ χ z ∧
              DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              (∀ x y, R z (x * y) = R z x * R z y) ∧
              (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                R z x * C i - C i * R z x) ∧
              (∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D p k) ∧
              (∀ i, C i + (∑ k, M k i • R z (B p k)) = Bc i ∧
                C i + (∑ k, M k i • R z (A p k)) = Ac i ∧
                (∑ k, M k i • R z (Z p k)) = Zc i) ∧
              let Y := fun w => R w (G (χ w))
              let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                Bc i * Y z - Y z * Ac i + Zc i * Y z
              ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧ ∀ i, H i = 0) →
      (∀ᵐ p ∂μ.restrict U, Good p) ∧
      (∀ᵐ p ∂μ, p ∈ U → Good p) ∧
      ∀ (D₀ T : Set P) (f : P → P),
        let push : P → P := by classical exact D₀.piecewise f id
        MeasurePreserving push (μ.restrict D₀) (μ.restrict T) →
        (∀ᵐ p ∂μ, p ∈ D₀ → f p ∈ U → Good (f p)) ∧
        ∀ (V : Set E₄) (Q₀ : E₄ → P),
          Measure.QuasiMeasurePreserving Q₀ (volume.restrict V) μ →
          ∀ᵐ z ∂volume.restrict V,
            (Q₀ z ∈ U → Good (Q₀ z)) ∧
            (Q₀ z ∈ D₀ → f (Q₀ z) ∈ U → Good (f (Q₀ z))) := by
  intro K disk ν omega S G₀
  let _ := G₀.ambientT2
  let _ := G₀.ambientSecondCountable
  let _ := G₀.ambientCharts
  let _ := G₀.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro μ hgeom U hU θ G D B A Z Good hlocal
  have hcharts : ∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
      let c := extChartAt (𝓡 4) a
      IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
      α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
      (∀ᵐ z ∂volume.restrict O, Good (c.symm (α z))) := by
    intro p hp
    obtain ⟨a, O, α, ho, hα, him, ht, hs, hc, χ, R, hz⟩ := hlocal p hp
    refine ⟨a, O, α, ho, hα, him, ht, hs, hc, ?_⟩
    filter_upwards [hz] with z h
    let x := (extChartAt (𝓡 4) a).symm (α z)
    obtain ⟨he, hd, M, C, Bc, Ac, Zc, hχ, hR, hmul, hcol, hD, hcfs,
      t, g, L, hpos, hgram, hinv, hzero⟩ := h
    have hrow := one_physical_gauge_row_transfers_through_the_same_four_product_directions
      G (θ x) hd (D x) (B x) (A x) (Z x) χ R z M C Bc Ac Zc
      he hχ hR hmul hcol hD hcfs
    exact ⟨hd, (hrow.2.2.1 t g L hpos hgram hinv).mp hzero⟩
  obtain ⟨hres, hbefore, hmove⟩ :=
    every_regular_affine_read_descends_directly_to_the_unmeasured_physical_predicate
      S hgeom U Good hU hcharts
  refine ⟨hres, hbefore, ?_⟩
  intro D₀ T f push hpush
  have hafter : ∀ᵐ p ∂μ, p ∈ D₀ → f p ∈ U → Good (f p) :=
    hmove D₀ T f hpush
  exact ⟨hafter, read_both (Good := Good) (f := f) hbefore hafter⟩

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
    ∀ (θ : P → F₃) (G : F₃ → Q) (D : P → Fin 4 → F₃) (B A Z : P → Fin 4 → Q),
      let Good := fun p => DifferentiableAt ℝ G (θ p) ∧
        ∀ k, fderiv ℝ G (θ p) (D p k) + B p k * G (θ p) -
          G (θ p) * A p k + Z p k * G (θ p) = 0
      (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
        let c := extChartAt (𝓡 4) a
        IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
        α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
        ∃ (χ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q),
          ∀ᵐ z ∂volume.restrict O,
            let p := c.symm (α z)
            χ z = θ p ∧ DifferentiableAt ℝ G (θ p) ∧
            ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
              DifferentiableAt ℝ χ z ∧
              DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              (∀ x y, R z (x * y) = R z x * R z y) ∧
              (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                R z x * C i - C i * R z x) ∧
              (∀ i, fderiv ℝ χ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D p k) ∧
              (∀ i, C i + (∑ k, M k i • R z (B p k)) = Bc i ∧
                C i + (∑ k, M k i • R z (A p k)) = Ac i ∧
                (∑ k, M k i • R z (Z p k)) = Zc i) ∧
              let Y := fun w => R w (G (χ w))
              let H := fun i => fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                Bc i * Y z - Y z * Ac i + Zc i * Y z
              ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧ ∀ i, H i = 0) →
      (∀ᵐ p ∂μ.restrict U, Good p) ∧
      (∀ᵐ p ∂μ, p ∈ U → Good p) ∧
      ∀ (D₀ T : Set P) (f : P → P),
        let push : P → P := by classical exact D₀.piecewise f id
        MeasurePreserving push (μ.restrict D₀) (μ.restrict T) →
        (∀ᵐ p ∂μ, p ∈ D₀ → f p ∈ U → Good (f p)) ∧
        ∀ (V : Set E₄) (Q₀ : E₄ → P),
          Measure.QuasiMeasurePreserving Q₀ (volume.restrict V) μ →
          ∀ᵐ z ∂volume.restrict V,
            (Q₀ z ∈ U → Good (Q₀ z)) ∧
            (Q₀ z ∈ D₀ → f (Q₀ z) ∈ U → Good (f (Q₀ z))) := one_ordinary_gauge_equation_survives_every_physical_move.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryGaugeEquationSurvivesEveryPhysicalMove
