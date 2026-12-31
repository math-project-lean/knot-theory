import KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections
import KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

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
open OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections
open private cover_germ from
  KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
open private cover_local_lift_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLiftedSectionReadsTheNativeDerivativeInBothRawCharts

universe u


-- Equality on the four rows gives equality of the two operators before
-- either one is applied to a particular section.
private theorem read_direction
    (r : Fin 4 → ASDAdjoint.AdjointModel)
    (Y : Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hr : ∀ j, bracket (r j) = Y (S4StereographicMetric.basis j))
    (u : Model 4) :
    bracket (∑ j : Fin 4, u.ofLp j • r j) = Y u := by
  have hu : (∑ j : Fin 4, u.ofLp j • S4StereographicMetric.basis j) = u := by
    have he := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at he
    exact he
  calc
    _ = ∑ j : Fin 4, u.ofLp j • Y (S4StereographicMetric.basis j) := by
      simp only [map_sum, map_smul, hr]
    _ = Y (∑ j : Fin 4, u.ofLp j • S4StereographicMetric.basis j) := by
      simp only [map_sum, map_smul]
    _ = Y u := congrArg Y hu

-- In the ordinary chart the tangent trivialization used to compute the
-- coefficients is the differential of the very same inverse chart.
private theorem ordinary_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (r : Fin 4 → ASDAdjoint.AdjointModel) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let χ := extChartAt (𝓡 4) a
    let p := χ.symm z
    let Tr := trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun (σ : ASDAdjoint.Section E) (y : X) =>
      Tr.continuousLinearMapAt ℝ (χ.symm y) (σ (χ.symm y))
    z ∈ AdjointTensorChartReadout.chartDomain E J a →
    (∀ j (o l : Fin ASDDomains.coefficientDimension),
      b.repr (bracket (r j) (b l)) o =
        CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z) →
    ContMDiffAt 𝓘(ℝ, X) (𝓡 4) ∞ χ.symm z ∧
    ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
      ContDiffAt ℝ ∞ (obs γ) z ∧
      ∀ (u : X) (δ : ASDAdjoint.Section E),
        δ p = D.val γ p (mfderiv 𝓘(ℝ, X) (𝓡 4) χ.symm z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) →
        fderiv ℝ (obs γ) z u + bracket (∑ j : Fin 4, u.ofLp j • r j) (obs γ z) =
          obs δ z := by
  intro G
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro D X V b χ p Tr obs hz hr
  let P := ASDGeometry.Complement G
  let v := (trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ p
  have ht : z ∈ χ.target := hz.1
  have hinv : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ χ.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z ht).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)
  have hv (w : X) : v w = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) := by
    have hs : p ∈ χ.source := χ.map_target ht
    have h : (v : Model 4 →L[ℝ] Model 4) =
        (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) χ.symm (range (𝓡 4)) (χ p) :
          Model 4 →L[ℝ] Model 4) :=
      TangentBundle.symmL_trivializationAt (I := 𝓡 4) (x₀ := a) (x := p)
        (by simpa [χ] using hs)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      show χ p = z from χ.right_inv ht] at h
    exact DFunLike.congr_fun h w
  have hread :=
    the_actual_ordinary_connection_coefficient_gives_the_full_scalar_and_adjoint_pullback_rule_in_true_tangent_vectors
      S a z r hz hr
  refine ⟨hinv, ?_⟩
  intro γ hγ
  obtain ⟨hs, hrow⟩ := hread.2 γ hγ
  refine ⟨hs, ?_⟩
  intro u δ hδ
  have hvalue : D.val γ p (v u) = δ p := (congrArg (D.val γ p) (hv u)).trans hδ.symm
  exact (hrow u).trans (congrArg (Tr.continuousLinearMapAt ℝ p) hvalue)

-- The hypothesis on q is pointwise on the open regular source. No
-- derivative of its total extension is used at a point of the axis.
private theorem cover_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (q : Model 4 → ASDGeometry.Complement S.completion)
    (Y : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let C := S.atlas.charts s
    let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let obs := ASDAdjoint.localLift E C
    ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val D Y →
    (∀ z : U, q z.val = ASDAdjoint.coverPoint ν C.chart z) →
    ∀ (y : X), y ∈ U →
    ∀ (r : Fin 4 → V), (∀ j, bracket (r j) = Y y (S4StereographicMetric.basis j)) →
    ContMDiffAt 𝓘(ℝ, X) (𝓡 4) ∞ q y ∧
    ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
      ContDiffAt ℝ ∞ (obs γ) y ∧
      ∀ (u : X) (δ : ASDAdjoint.Section E),
        δ (q y) = D.val γ (q y) (mfderiv 𝓘(ℝ, X) (𝓡 4) q y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)) →
        fderiv ℝ (obs γ) y u + bracket (∑ j : Fin 4, u.ofLp j • r j) (obs γ y) =
          obs δ y := by
  intro G
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro D X V C U obs hY hq y hy r hr
  let z : U := ⟨y, hy⟩
  obtain ⟨hs, _, ht⟩ := cover_germ S s q hq z
  refine ⟨hs, ?_⟩
  intro γ hγ
  have hlift : ContDiffOn ℝ ∞ (obs γ) U := cover_local_lift_smooth E J C γ hγ
  refine ⟨hlift.contDiffAt (C.offAxis_open.mem_nhds hy), ?_⟩
  intro u δ hδ
  let w := ASDAdjoint.coverTangent ν C.chart z u
  have hqval : δ (q y) = D.val γ (q y) w :=
    hδ.trans (congrArg (D.val γ (q y)) (ht u))
  have heq : δ (ASDAdjoint.coverPoint ν C.chart z) =
      D.val γ (ASDAdjoint.coverPoint ν C.chart z) w :=
    Eq.mp (congrArg (fun p : ASDGeometry.Complement G => δ p = D.val γ p w) (hq z)) hqval
  have hnative := hY.2.2 γ hγ z u
  rw [fderivWithin_of_isOpen C.offAxis_open z.property] at hnative
  have hobs : obs δ y = C.fiberIsometry z (δ (ASDAdjoint.coverPoint ν C.chart z)) := by
    change ASDAdjoint.localLift E C δ z.val = _
    rw [ASDAdjoint.localLift, dite_eq_left z.property]
  rw [read_direction r (Y y) hr u, hobs]
  exact hnative.trans (congrArg (C.fiberIsometry z) heq.symm)

theorem every_lifted_section_reads_the_native_derivative_in_both_raw_charts :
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
          ∀ y ∈ Ω, y ∈ D →
            ContMDiffAt 𝓘(ℝ, X) (𝓡 4) ∞ q₀ y ∧
            ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
              ContDiffAt ℝ ∞ (obs i γ) y ∧
              ∀ (u : X) (δ : ASDAdjoint.Section E),
                δ (q₀ y) = D₀.val γ (q₀ y) (d y u) →
                fderiv ℝ (obs i γ) y u +
                  bracket (∑ j : Fin 4, u.ofLp j • r j y) (obs i γ y) = obs i δ y := by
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
  intro b A₀ D₀ V X I C χ ctr valid e i
  cases i with
  | inl a =>
    intro R Ω hvalid r hconn q₀ hq
    change q₀ = (χ a).symm at hq
    subst q₀
    intro D d T obs y hy _hyD
    have hchart : y ∈ AdjointTensorChartReadout.chartDomain E J a :=
      hvalid (Metric.ball_subset_closedBall hy)
    change ∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
      b.repr (bracket (r j z) (b l)) o =
        CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z at hconn
    exact ordinary_read S a y (fun j => r j y) hchart (hconn y hy)
  | inr s =>
    intro R Ω _hvalid r hconn q₀ hq D d T obs y hy hyD
    change ASDGeometry.normalProjection (ctr (Sum.inr s)) = 0 ∧
      ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
        ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
        ∀ j z, z ∈ Ω → bracket (r j z) = Y z (e j) at hconn
    obtain ⟨_, Y, hY, hr⟩ := hconn
    exact cover_read S s q₀ Y hY hq y hyD (fun j => r j y) (fun j => hr j y hy)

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
          ∀ y ∈ Ω, y ∈ D →
            ContMDiffAt 𝓘(ℝ, X) (𝓡 4) ∞ q₀ y ∧
            ∀ γ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J γ →
              ContDiffAt ℝ ∞ (obs i γ) y ∧
              ∀ (u : X) (δ : ASDAdjoint.Section E),
                δ (q₀ y) = D₀.val γ (q₀ y) (d y u) →
                fderiv ℝ (obs i γ) y u +
                  bracket (∑ j : Fin 4, u.ofLp j • r j y) (obs i γ y) = obs i δ y := every_lifted_section_reads_the_native_derivative_in_both_raw_charts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLiftedSectionReadsTheNativeDerivativeInBothRawCharts
