import KnotHolonomy.ProofExecution20261113.OriginalTheSameAffinePhysicalReferenceHasTheLiteralQuaternionCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatEndErasesTheReferenceCurvatureOnEveryRegularLift
import KnotHolonomy.ProofExecution20261113.OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow matrixRead)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalTheSameAffinePhysicalReferenceHasTheLiteralQuaternionCurvature
open OriginalTheActualFlatEndErasesTheReferenceCurvatureOnEveryRegularLift
open OriginalOneMeasureAndOneRegularOrbitCoverBothKindsOfPhysicalCenters
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalThatVeryFlatReferenceIsSmoothAcrossTheWholeNormalizedRegularAndBranchedBall

universe u

theorem that_very_flat_reference_is_smooth_across_the_whole_normalized_regular_and_branched_ball :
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
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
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
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        (∀ n, ∃ h : H, Phys (x n) h ∧ ∀ z ∈ W, ∀ j,
          A n j z = r j z + read i h z (fun _ => e j)) ∧
        ∀ U : Set X, IsOpen U → ∀ L : X ≃L[ℝ] X,
          let α := fun z => c + L z
          α '' U ⊆ W →
          (∀ z ∈ U, ∀ q : P, above i (α z) q →
            ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
              1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
          ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
            (∀ A : Matrix2, ψ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let Q := fun i j => (L (e j)).ofLp i
          let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
          let B := fun j z => ψ (matrixRead (Rc j z))
          let d := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (e j)
          (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
            ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
          ∀ z ∈ U, ∀ j k,
            d j (B k) z - d k (B j) z + B j z * B k z - B k z * B j z = 0 := by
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
  intro μ g b A₀ D₀ k V X I C χ ctr valid e H Phys read above hG hflat hν x i R A c W hrows
  obtain ⟨hR, hvalid, r, hsmooth, hconn, hphys, hcurv⟩ :=
    the_actual_flat_end_erases_the_reference_curvature_on_every_regular_lift
      S hG hflat x i R A hrows
  refine ⟨hR, hvalid, r, hsmooth, hconn, hphys, ?_⟩
  let D : Set X := Sum.elim (fun a : P => (χ a).target)
    (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
  have hD : ∀ᵐ y ∂(volume : Measure X).restrict W, y ∈ D :=
    (one_measure_and_one_regular_orbit_cover_both_kinds_of_physical_centers
      S hG hν i R hR hvalid).2.2.2.1
  have hpoint : ∀ y ∈ D, ∃ q : P, above i y q := by
    intro y hy
    cases i with
    | inl a =>
      exact ⟨(χ a).symm y, rfl⟩
    | inr s =>
      have hoff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := hy
      exact ⟨ASDAdjoint.coverPoint ν (C s).chart ⟨y, hoff⟩, hoff, rfl⟩
  intro U hU L α hsub hend ρ ψ hρ hψ Q Rc B d
  have hm : MapsTo α U W := fun z hz => hsub (mem_image_of_mem α hz)
  have ho : IsOpen (α '' U) :=
    (L.toHomeomorph.trans (Homeomorph.addLeft c)).isOpenMap U hU
  have hae : ∀ᵐ y ∂(volume : Measure X).restrict (α '' U), ∀ j k,
      curvatureRow (fun j => r j y) (fun j k => fderiv ℝ (r k) y (e j)) j k = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hD,
      ae_restrict_mem ho.measurableSet] with y hy him
    obtain ⟨q, hq⟩ := hpoint y hy
    obtain ⟨z, hz, rfl⟩ := him
    exact hcurv (α z) (hm hz) q hq (hend z hz q hq)
  obtain ⟨hread, _, hflatU⟩ :=
    the_same_affine_physical_reference_has_the_literal_quaternion_curvature
      ρ ψ hρ hψ W U Metric.isOpen_ball hU c L r hm hsmooth
  exact ⟨hread, hflatU hae⟩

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
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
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
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        (∀ n, ∃ h : H, Phys (x n) h ∧ ∀ z ∈ W, ∀ j,
          A n j z = r j z + read i h z (fun _ => e j)) ∧
        ∀ U : Set X, IsOpen U → ∀ L : X ≃L[ℝ] X,
          let α := fun z => c + L z
          α '' U ⊆ W →
          (∀ z ∈ U, ∀ q : P, above i (α z) q →
            ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
              1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
          ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
            (∀ A : Matrix2, ψ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          let Q := fun i j => (L (e j)).ofLp i
          let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
          let B := fun j z => ψ (matrixRead (Rc j z))
          let d := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (e j)
          (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
            ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
          ∀ z ∈ U, ∀ j k,
            d j (B k) z - d k (B j) z + B j z * B k z - B k z * B j z = 0 := that_very_flat_reference_is_smooth_across_the_whole_normalized_regular_and_branched_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThatVeryFlatReferenceIsSmoothAcrossTheWholeNormalizedRegularAndBranchedBall
