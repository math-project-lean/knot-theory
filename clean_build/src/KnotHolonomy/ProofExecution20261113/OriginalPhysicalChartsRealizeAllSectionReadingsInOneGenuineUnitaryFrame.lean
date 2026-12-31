import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxHeartbeats 46000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

universe u

private theorem ordinary_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    ∀ (x : ℕ → S.Configuration) (a : P) (R : ℝ)
      (A₀ : ℕ → Fin 4 → Model 4 → V),
      let i : I := Sum.inl a
      let Ω := Metric.ball (ctr i) R
      SameOriginalChartRows S x i R A₀ →
      ∀ z ∈ Ω, ∀ p : P, proj i z = p.val →
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
            ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ z) (A v) =
              A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs x a R A₀ i Ω hrows z hz p hp
  obtain ⟨_, hclosed, _⟩ := hrows
  let q : P := (χ a).symm z
  have hq : q ∈ (T a).baseSet :=
    (hclosed (Metric.ball_subset_closedBall hz)).2
  have heq : p = q := Subtype.ext hp.symm
  subst p
  let A := J.unitaryFrame a q hq
  let e := (T a).continuousLinearEquivAt ℝ q hq
  refine ⟨A, ?_⟩
  intro γ v
  have hread : obs i γ z = e (γ q) :=
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq (T a) hq) (γ q)).symm
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (e (γ q)) =
      ASDAdjoint.conjugateInFrame E q A (γ q) :=
    J.frame_conjugation a q hq (γ q)
  rw [hread, hconj]
  change A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (γ q) (A.symm (A v))) = _
  rw [A.symm_apply_apply]

private theorem centered_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    ∀ (x : ℕ → S.Configuration) (s : Completion.Surface disk) (R : ℝ)
      (A₀ : ℕ → Fin 4 → Model 4 → V),
      let i : I := Sum.inr s
      let Ω := Metric.ball (ctr i) R
      SameOriginalChartRows S x i R A₀ →
      ∀ z ∈ Ω, ∀ p : P, proj i z = p.val →
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
            ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ z) (A v) =
              A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs x s R A₀ i Ω hrows z hz p hp
  obtain ⟨_, _, hclosed, _⟩ := hrows
  let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
  have hsource : z ∈ ASDGeometry.uniformizingSource G ν (C s).chart :=
    hclosed (Metric.ball_subset_closedBall hz)
  have hoff : proj i z ∉ range (Completion.surfaceMap disk) := by
    rw [hp]
    exact p.property
  have hd : z ∈ D := ⟨hsource, hoff⟩
  let w : ↥D := ⟨z, hd⟩
  let f := ASDAdjoint.coverPoint ν (C s).chart
  let q : P := f w
  have heq : p = q := Subtype.ext hp.symm
  subst p
  let A := (C s).unitaryFrame w
  let e := (C s).fiberIsometry w
  refine ⟨A, ?_⟩
  intro γ v
  have hread : obs i γ z = e (γ q) := by
    change (if h : z ∈ D then
      (C s).fiberIsometry ⟨z,h⟩ (γ (f ⟨z,h⟩)) else 0) = e (γ q)
    rw [dite_eq_left hd]
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (e (γ q)) =
      ASDAdjoint.conjugateInFrame E q A (γ q) :=
    (C s).frame_conjugation w (γ q)
  rw [hread, hconj]
  change A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (γ q) (A.symm (A v))) = _
  rw [A.symm_apply_apply]

private theorem normalized_point_mem_window
    (c : Model 4) (R : ℝ) (α : Model 4 ≃ₜ Model 4)
    (himage : α '' ClosedBall ⊆ Metric.ball c R)
    (y : Model 4) (hy : y ∈ Metric.ball (0 : Model 4) (1 / 8 : ℝ)) :
    α y ∈ Metric.ball c R := by
  have hsmall : Metric.ball (0 : Model 4) (1 / 8 : ℝ) ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hclosed : y ∈ ClosedBall :=
    Metric.ball_subset_closedBall (hsmall hy)
  exact himage ⟨y, hclosed, rfl⟩

private theorem singleton_lift
    {M : Type*} [TopologicalSpace M]
    (q : Model 4 → M) (O : Set M) (B : Set (Model 4))
    (lifts : Set M → Set (Model 4))
    (hsupply : ∀ K : Set M, IsCompact K → K ⊆ closure O →
      lifts K ⊆ B ∧ q '' lifts K = K)
    (p : M) (hp : p ∈ closure O) :
    ∃ y ∈ B, q y = p := by
  have hsub : ({p} : Set M) ⊆ closure O :=
    singleton_subset_iff.mpr hp
  obtain ⟨hsmall, honto⟩ := hsupply {p} isCompact_singleton hsub
  have hmem : p ∈ q '' lifts {p} := by
    rw [honto]
    exact mem_singleton p
  obtain ⟨y, hy, heq⟩ := hmem
  exact ⟨y, hsmall hy, heq⟩

theorem actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) (O : Set M),
      let q := proj i ∘ α
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      (∀ y ∈ B₂, ∀ p : P, q y = p.val →
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α y) p A) ∧
      (∀ p : P, p.val ∈ closure O →
        ∃ y ∈ B₂, q y = p.val ∧
          ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α y) p A) ∧
      ∀ X : Set (Model 4), IsOpen X → X ⊆ B₂ →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∃ p : P, q z = p.val ∧
            ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ Frame
  intro hG x i R A₀ L t α O q lifts hrows ht hα himage hsupply
  let Ω := Metric.ball (ctr i) R
  have hphysical : ∀ z ∈ Ω, ∀ p : P, proj i z = p.val →
      ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i z p A := by
    clear hsupply himage hα
    dsimp only [Ω]
    cases i with
    | inl a => exact ordinary_frame S x a R A₀ hrows
    | inr s => exact centered_frame S x s R A₀ hrows
  have hnormalized : ∀ y ∈ B₂, ∀ p : P, q y = p.val →
      ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α y) p A := by
    intro y hy p hp
    have hmem : α y ∈ Ω :=
      normalized_point_mem_window (ctr i) R α himage y hy
    exact hphysical (α y) hmem p hp
  refine ⟨hnormalized, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, heq⟩ :=
      singleton_lift q O B₂ lifts hsupply p.val hp
    exact ⟨y, hy, heq, hnormalized y hy p heq⟩
  · intro X hX hsub
    obtain ⟨_, _, _, _, hevent⟩ :=
      the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
        S hG x i R A₀ hrows L t α ht hα himage
    filter_upwards [ae_restrict_mem hX.measurableSet, hevent X hsub] with z hz hgood
    have hoff : q z ∉ range (Completion.surfaceMap disk) := hgood.1
    let p : P := ⟨q z, hoff⟩
    have heq : q z = p.val := rfl
    exact ⟨p, heq, hnormalized z (hsub hz) p heq⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
