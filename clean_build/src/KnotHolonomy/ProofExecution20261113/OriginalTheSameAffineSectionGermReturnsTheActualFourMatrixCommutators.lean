import KnotHolonomy.ProofExecution20261113.OriginalEveryLiftedSectionReadsTheNativeDerivativeInBothRawCharts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option synthInstance.maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1050000000
set_option maxRecDepth 113000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalEveryLiftedSectionReadsTheNativeDerivativeInBothRawCharts
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineSectionGermReturnsTheActualFourMatrixCommutators

universe u

theorem the_same_affine_section_germ_returns_the_actual_four_matrix_commutators :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    ∀ (i : I) (R : ℝ),
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        Sum.elim (fun a : P => ∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection (ctr i) = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ Ω → bracket (r j z) = Y z (e j)) i →
        ∀ q₀ : X → P,
          Sum.elim (fun a : P => q₀ = (χ a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
          let D := Sum.elim (fun a : P => (χ a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
          let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
              (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (e j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let b := fun γ => obs i γ ∘ α
            ∀ z ∈ O, ContinuousAt Q₀ z ∧
              ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
                ContDiffAt ℝ ∞ (b γ) z ∧
                ∀ (j : Fin 4) (δ : ASDAdjoint.Section E),
                  δ (Q₀ z) = D₀.val γ (Q₀ z) (d (α z) (Pscale (e j))) →
                  matrixRead (fderiv ℝ (b γ) z (e j)) =
                    matrixRead (b δ z) - (matrixRead (Rc j z) * matrixRead (b γ z) -
                      matrixRead (b γ z) * matrixRead (Rc j z)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro b A₀ D₀ V X I C χ ctr valid e i R Ω hvalid r hconn q₀ hq D d T obs Pscale O α hΩ hD Rc Q₀ read z hz
  have hraw := every_lifted_section_reads_the_native_derivative_in_both_raw_charts
    S i R hvalid r hconn q₀ hq (α z) (hΩ ⟨z, hz, rfl⟩) (hD ⟨z, hz, rfl⟩)
  have ha : ContDiff ℝ ∞ (α : X → X) := (contDiff_const (c := ctr i)).add Pscale.contDiff
  have hd : HasFDerivAt (α : X → X) Pscale.toContinuousLinearMap z :=
    Pscale.toContinuousLinearMap.hasFDerivAt.const_add (ctr i)
  refine ⟨hraw.1.continuousAt.comp ha.continuous.continuousAt, ?_⟩
  intro γ hγ
  obtain ⟨hs, hdir⟩ := hraw.2 γ hγ
  refine ⟨hs.comp z ha.contDiffAt, ?_⟩
  intro j δ hδ
  have hchain : fderiv ℝ (read γ) z =
      (fderiv ℝ (obs i γ) (α z)).comp Pscale.toContinuousLinearMap :=
    (((hs.differentiableAt (by simp)).hasFDerivAt).comp z hd).fderiv
  have hrow : fderiv ℝ (read γ) z (e j) + bracket (Rc j z) (read γ z) = read δ z := by
    rw [hchain]
    exact hdir (Pscale (e j)) δ hδ
  have hm := the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [eq_sub_of_add_eq hrow, hm.2.1, hm.2.2.2.1]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    ∀ (i : I) (R : ℝ),
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        Sum.elim (fun a : P => ∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection (ctr i) = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ Ω → bracket (r j z) = Y z (e j)) i →
        ∀ q₀ : X → P,
          Sum.elim (fun a : P => q₀ = (χ a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
          let D := Sum.elim (fun a : P => (χ a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
          let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
              (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (e j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let b := fun γ => obs i γ ∘ α
            ∀ z ∈ O, ContinuousAt Q₀ z ∧
              ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
                ContDiffAt ℝ ∞ (b γ) z ∧
                ∀ (j : Fin 4) (δ : ASDAdjoint.Section E),
                  δ (Q₀ z) = D₀.val γ (Q₀ z) (d (α z) (Pscale (e j))) →
                  matrixRead (fderiv ℝ (b γ) z (e j)) =
                    matrixRead (b δ z) - (matrixRead (Rc j z) * matrixRead (b γ z) -
                      matrixRead (b γ z) * matrixRead (Rc j z)) := the_same_affine_section_germ_returns_the_actual_four_matrix_commutators.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineSectionGermReturnsTheActualFourMatrixCommutators
