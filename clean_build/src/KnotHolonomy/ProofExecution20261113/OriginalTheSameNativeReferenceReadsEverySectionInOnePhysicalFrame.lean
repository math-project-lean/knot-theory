import KnotHolonomy.ProofExecution20261113.OriginalOneFlatReferenceKeepsTheNativeConnectionAndEveryAffineRead
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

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
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
set_option linter.style.haveILetI false
open OriginalOneFlatReferenceKeepsTheNativeConnectionAndEveryAffineRead
open private ordinary_frame centered_frame from KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame

universe u

theorem the_same_native_reference_reads_every_section_in_one_physical_frame :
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
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      ∀ (U : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv c Pscale
        IsOpen U → α '' U ⊆ W →
        (∀ a j : Fin 4, (Pscale (e j)).ofLp a = t * (L (e j)).ofLp a) →
        (∀ z ∈ U, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)) →
      (∀ z ∈ U, ∀ p : P, above i (α z) p →
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A) ∧
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        let Q := fun i j => (Pscale (e j)).ofLp i
        let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
        let B := fun j z => φ (matrixRead (Rc j z))
        let d := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (e j)
        (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
          ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
        (∀ z ∈ U, ∀ j k,
          d j (B k) z - d k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
        ∀ n, ∃ h : H, Phys (x n) h ∧
          (∀ y ∈ W, ∀ j, A n j y = r j y + read i h y (fun _ => e j)) ∧
          ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = Rc j z + read i h (α z) (fun _ => Pscale (e j)) ∧
            φ (matrixRead (F₀ n j z)) =
              B j z + φ (matrixRead (read i h (α z) (fun _ => Pscale (e j)))) := by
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
  intro μ g b A₀ D₀ k V X I C χ ctr valid e H Phys read above T obs Frame hG hflat hν x i R A c W hrows
    U L Pscale t α hopen hU hentries hend ρ φ hρ hφ F₀ hF₀
  refine ⟨?_, one_flat_reference_keeps_the_native_connection_and_every_affine_read
    S hG hflat hν x i R A hrows U L Pscale t hopen hU hentries hend ρ φ hρ hφ F₀ hF₀⟩
  have hframe : ∀ i' : I, SameOriginalChartRows S x i' R A →
      ∀ y ∈ Metric.ball (ctr i') R, ∀ p : P, above i' y p →
        ∃ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i' y p D := by
    intro i' hr y hy p hp
    cases i' with
    | inl a =>
      change (χ a).symm y = p at hp
      exact ordinary_frame S x a R A hr y hy p (congrArg Subtype.val hp)
    | inr s =>
      change ∃ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        ASDAdjoint.coverPoint ν (C s).chart ⟨y, h⟩ = p at hp
      obtain ⟨_, heq⟩ := hp
      exact centered_frame S x s R A hr y hy p (congrArg Subtype.val heq)
  intro z hz p hp
  exact hframe i hrows (α z) (hU ⟨z, hz, rfl⟩) p hp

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
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      ∀ (U : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv c Pscale
        IsOpen U → α '' U ⊆ W →
        (∀ a j : Fin 4, (Pscale (e j)).ofLp a = t * (L (e j)).ofLp a) →
        (∀ z ∈ U, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)) →
      (∀ z ∈ U, ∀ p : P, above i (α z) p →
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A) ∧
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        let Q := fun i j => (Pscale (e j)).ofLp i
        let Rc := fun j z => ∑ k : Fin 4, Q k j • r k (α z)
        let B := fun j z => φ (matrixRead (Rc j z))
        let d := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (e j)
        (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
          ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
        (∀ z ∈ U, ∀ j k,
          d j (B k) z - d k (B j) z + B j z * B k z - B k z * B j z = 0) ∧
        ∀ n, ∃ h : H, Phys (x n) h ∧
          (∀ y ∈ W, ∀ j, A n j y = r j y + read i h y (fun _ => e j)) ∧
          ∀ᵐ z ∂(volume.restrict U), ∀ j,
            F₀ n j z = Rc j z + read i h (α z) (fun _ => Pscale (e j)) ∧
            φ (matrixRead (F₀ n j z)) =
              B j z + φ (matrixRead (read i h (α z) (fun _ => Pscale (e j)))) := the_same_native_reference_reads_every_section_in_one_physical_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame
