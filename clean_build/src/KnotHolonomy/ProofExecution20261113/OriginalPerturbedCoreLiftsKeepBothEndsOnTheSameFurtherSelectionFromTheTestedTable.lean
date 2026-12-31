import KnotHolonomy.ProofExecution20261113.OriginalPerturbedCoreLiftsKeepBothEndsOnTheSameFurtherSelection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheSameStrongPhysicalCoverHasActualContinuousGaugesOnEachCompactCore

open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip (EndBase)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
open KnotHolonomy.ProofExecution20261113.OriginalPerturbedCoreLiftsKeepBothEndsOnTheSameFurtherSelection

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbedCoreLiftsKeepBothEndsOnTheSameFurtherSelectionFromTheTestedTable

universe u

theorem perturbed_core_lifts_keep_both_ends_on_the_same_further_selection_from_the_tested_table :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (H : ℕ → ASDClosedGraph.TwoForm E)
      (b₀ : OrthonormalBasis (Fin 3) ℝ V), SamePhysicalStrongCoreExtraction S x H b₀ →
    ∀ aBase : ℕ,
    let k := fun n : ℕ => n + aBase
    ∀ σ : ℕ → ℕ, StrictMono σ →
    let φ := fun i => k (σ i)
    let b := aBase + 6
    ∀ N : ℕ → ℕ, (∀ n, n ≤ N n) →
    let Y := fun e => EndBase Knot e
    ∀ (ε : Bool → ℝ) (g : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (enc : ∀ e, ℝ × Y e → Model 4),
    (∀ e, ε e = 1 ∨ ε e = -1) →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ u : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g e (aBase, φ i) (enc e (u.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y))
        let v := (1 - r) • (ε e • w) + r • (1 : Quaternion ℝ)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g e (aBase, φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g e (aBase, φ i) (enc e (t, y))‖⁻¹ • (ε e • g e (aBase, φ i) (enc e (t, y)))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quaternion ℝ, (∀ k, (X k).re = 0) →
        let w := ε e • g e (aBase, φ i) (enc e (t, y))
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) →
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∃ (τ : ℕ → ℕ) (F₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      let Φ := φ ∘ τ
      StrictMono τ ∧ StrictMono Φ ∧
      (∀ i, i + aBase ≤ Φ i) ∧ (∀ i, i + aBase ≤ N (Φ i)) ∧
      (∀ n p v w, E.Hermitian p (F₀ n p v) (F₀ n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (F₀ n p v) (F₀ n p w) = E.Determinant p v w) ∧
      (∀ p₀ : M, actualCompletedHeight disk p₀ ≤ (b : ℝ) → Lift Φ F₀ p₀) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      (∀ i e, ∀ d : ℕ, d < L (Φ i) → ∀ u : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
        ∀ r ∈ Icc (0 : ℝ) 1,
          let w := g e (aBase, Φ i) (enc e (u.val + ((j₀ (Φ i) + d - 3 : ℕ) : ℝ), y))
          let v := (1 - r) • (ε e • w) + r • (1 : Quaternion ℝ)
          5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) ∧
      (∀ i e,
        let n := Φ i
        let Q := q n
        let V := fun t y => (1 - Q t) • (ε e • g e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
        let p := fun t y => ‖V t y‖⁻¹ • V t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y e,
          5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
        (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
          Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
            p t y = ‖g e (aBase, Φ i) (enc e (t, y))‖⁻¹ • (ε e • g e (aBase, Φ i) (enc e (t, y)))) ∧
        (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
          Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
        ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
          ∀ r X : Fin 4 → Quaternion ℝ, (∀ k, (X k).re = 0) →
          let w := ε e • g e (aBase, Φ i) (enc e (t, y))
          let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
            (if k = 0 then deriv Q t else 0) • (1 - w)
          let b := fun k =>
            -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
          p t y = 1 ∧ b = X) ∧
      ∀ e, ∀ i,
        let Q := q (Φ i)
        let H := fun t y => (1 - Q t) • (ε e • g e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
        let p := fun t y => ‖H t y‖⁻¹ • H t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
          5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro ctr M proj valid₀ hG x H b₀ core
    aBase k σ hσ φ b N hN Y ε g enc hsign L j₀ θ q hramp hsafe basis₄ Lift
  have hφ : StrictMono φ := fun _ _ hij => Nat.add_lt_add_right (hσ hij) aBase
  have hbase : ∀ i, i + aBase ≤ φ i := fun i => Nat.add_le_add_right (hσ.id_le i) aBase
  exact perturbed_core_lifts_keep_both_ends_on_the_same_further_selection
    S hG x H b₀ core φ hφ aBase N hN hbase ε g enc hsign hramp hsafe

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (H : ℕ → ASDClosedGraph.TwoForm E)
      (b₀ : OrthonormalBasis (Fin 3) ℝ V), SamePhysicalStrongCoreExtraction S x H b₀ →
    ∀ aBase : ℕ,
    let k := fun n : ℕ => n + aBase
    ∀ σ : ℕ → ℕ, StrictMono σ →
    let φ := fun i => k (σ i)
    let b := aBase + 6
    ∀ N : ℕ → ℕ, (∀ n, n ≤ N n) →
    let Y := fun e => EndBase Knot e
    ∀ (ε : Bool → ℝ) (g : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (enc : ∀ e, ℝ × Y e → Model 4),
    (∀ e, ε e = 1 ∨ ε e = -1) →
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    (∀ i e, ∀ d : ℕ, d < L (φ i) → ∀ u : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
      ∀ r ∈ Icc (0 : ℝ) 1,
        let w := g e (aBase, φ i) (enc e (u.val + ((j₀ (φ i) + d - 3 : ℕ) : ℝ), y))
        let v := (1 - r) • (ε e • w) + r • (1 : Quaternion ℝ)
        5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) →
    (∀ i e,
      let n := φ i
      let Q := q n
      let V := fun t y => (1 - Q t) • (ε e • g e (aBase, φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
      let p := fun t y => ‖V t y‖⁻¹ • V t y
      ContDiff ℝ ∞ Q ∧
      (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y e,
        5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
      (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
        Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
          p t y = ‖g e (aBase, φ i) (enc e (t, y))‖⁻¹ • (ε e • g e (aBase, φ i) (enc e (t, y)))) ∧
      (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
        Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
      ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
        ∀ r X : Fin 4 → Quaternion ℝ, (∀ k, (X k).re = 0) →
        let w := ε e • g e (aBase, φ i) (enc e (t, y))
        let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
          (if k = 0 then deriv Q t else 0) • (1 - w)
        let b := fun k =>
          -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
        p t y = 1 ∧ b = X) →
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∃ (τ : ℕ → ℕ) (F₀ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      let Φ := φ ∘ τ
      StrictMono τ ∧ StrictMono Φ ∧
      (∀ i, i + aBase ≤ Φ i) ∧ (∀ i, i + aBase ≤ N (Φ i)) ∧
      (∀ n p v w, E.Hermitian p (F₀ n p v) (F₀ n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (F₀ n p v) (F₀ n p w) = E.Determinant p v w) ∧
      (∀ p₀ : M, actualCompletedHeight disk p₀ ≤ (b : ℝ) → Lift Φ F₀ p₀) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      (∀ i e, ∀ d : ℕ, d < L (Φ i) → ∀ u : ↥(Icc (3 : ℝ) 4), ∀ y : Y e,
        ∀ r ∈ Icc (0 : ℝ) 1,
          let w := g e (aBase, Φ i) (enc e (u.val + ((j₀ (Φ i) + d - 3 : ℕ) : ℝ), y))
          let v := (1 - r) • (ε e • w) + r • (1 : Quaternion ℝ)
          5 / 32 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2) ∧
      (∀ i e,
        let n := Φ i
        let Q := q n
        let V := fun t y => (1 - Q t) • (ε e • g e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
        let p := fun t y => ‖V t y‖⁻¹ • V t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Y e,
          5 / 32 ≤ ‖V t y‖ ^ 2 ∧ ‖V t y‖ ≤ 2 ∧ ‖p t y‖ = 1) ∧
        (∀ t : ℝ, t ≤ (j₀ n : ℝ) + 1 / 8 →
          Q t = 0 ∧ deriv Q t = 0 ∧ ∀ y : Y e,
            p t y = ‖g e (aBase, Φ i) (enc e (t, y))‖⁻¹ • (ε e • g e (aBase, Φ i) (enc e (t, y)))) ∧
        (∀ t : ℝ, (N n : ℝ) - 13 / 4 ≤ t →
          Q t = 1 ∧ deriv Q t = 0 ∧ ∀ y : Y e, p t y = 1) ∧
        ∀ (t : ℝ) (y : Y e), Q t = 1 → deriv Q t = 0 →
          ∀ r X : Fin 4 → Quaternion ℝ, (∀ k, (X k).re = 0) →
          let w := ε e • g e (aBase, Φ i) (enc e (t, y))
          let D := fun k => (1 - Q t) • (ε e • r k) - Q t • X k +
            (if k = 0 then deriv Q t else 0) • (1 - w)
          let b := fun k =>
            -((‖V t y‖⁻¹ • (D k - ⟪p t y, D k⟫_ℝ • p t y)) * star (p t y))
          p t y = 1 ∧ b = X) ∧
      ∀ e, ∀ i,
        let Q := q (Φ i)
        let H := fun t y => (1 - Q t) • (ε e • g e (aBase, Φ i) (enc e (t, y))) + Q t • (1 : Quaternion ℝ)
        let p := fun t y => ‖H t y‖⁻¹ • H t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : EndBase Knot e,
          5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1) := perturbed_core_lifts_keep_both_ends_on_the_same_further_selection_from_the_tested_table.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPerturbedCoreLiftsKeepBothEndsOnTheSameFurtherSelectionFromTheTestedTable
