import KnotHolonomy.ProofExecution20261113.OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
open OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open scoped Classical
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch

open OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxHeartbeats 577000000
set_option maxRecDepth 146000
set_option synthInstance.maxHeartbeats 4800000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading

universe u

private theorem normalized_sheet_is_in_the_chart_ball
    (c : Model 4) (R : ℝ) (α : Model 4 ≃ₜ Model 4)
    (X : Set (Model 4))
    (small : X ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ))
    (image : α '' ClosedBall ⊆ Metric.ball c R) :
    MapsTo α X (Metric.ball c R) := by
  intro z hz
  have unit : z ∈ Metric.ball (0 : Model 4) 1 :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) (small hz)
  have closed : z ∈ ClosedBall := Metric.ball_subset_closedBall unit
  exact image ⟨z, closed, rfl⟩

private theorem evaluation_on_a_physical_lift
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (proj : Model 4 → Completion.Ambient disk)
    (obs : ASDAdjoint.Section S.bundle → Model 4 → V)
    (Ω : Set (Model 4)) (α : Model 4 ≃ₜ Model 4) (X : Set (Model 4))
    (inside : MapsTo α X Ω)
    (read : ∀ w ∈ Ω, proj w ∉ range (Completion.surfaceMap disk) →
      Function.Surjective (fun γ => obs γ w)) :
    ∀ z ∈ X, ∀ p : ASDGeometry.Complement S.completion, (proj ∘ α) z = p.val →
      Function.Surjective (fun γ => obs γ (α z)) := by
  intro z hz p hq
  have physical : proj (α z) = p.val := hq
  have off_axis : proj (α z) ∉ range (Completion.surfaceMap disk) := by
    rw [physical]
    exact p.property
  exact read (α z) (inside hz) off_axis

private theorem open_physical_part_of_the_same_window
    {P : Type*} [TopologicalSpace P]
    (χ : P → E4) (ψ : E4 → P) (source : Set P) (a : P) (D : Set E4) (W : Set P)
    (hs : IsOpen source) (ha : a ∈ source)
    (hc : ContinuousOn χ source) (left : ∀ p ∈ source, ψ (χ p) = p)
    (hD : IsOpen D) (haD : χ a ∈ D) (hw : MapsTo ψ D W) :
    IsOpen (source ∩ χ ⁻¹' D) ∧ a ∈ source ∩ χ ⁻¹' D ∧
      source ∩ χ ⁻¹' D ⊆ W := by
  refine ⟨hc.isOpen_inter_preimage hs hD, ⟨ha, haD⟩, ?_⟩
  intro p hp
  have hχ : χ p ∈ D := hp.2
  have hψ : ψ (χ p) ∈ W := hw hχ
  rw [left p hp.1] at hψ
  exact hψ

theorem one_local_coulomb_gauge_supplies_the_actual_normalized_action_and_the_same_unapproximated_and_limit_equations :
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
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → InjOn q X → y ∈ X → q y = a.val →
      ∀ (A : ℕ → Fin 4 → Model 4 → V),
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
    ∀ (Z : Atom S) (W : Set P) (θ : P → ℝ),
    IsOpen W → a ∈ W → W ⊆ complementFrameDomain E Z.frameChart →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E Z.frameChart θ j)) →
    (∀ p ∈ W, θ =ᶠ[𝓝 p] (fun _ => 1)) →
      ∃ (D : Set E4) (H : E4 → E4) (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
        (D₀ : ℝ),
        let ψ := (χ a).symm
        let R₁ := restrictedFrame E Z.frameChart
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧ MapsTo ψ D W ∧
          IsOpen ((χ a).source ∩ (χ a) ⁻¹' D) ∧ a ∈ (χ a).source ∩ (χ a) ⁻¹' D ∧
          (χ a).source ∩ (χ a) ⁻¹' D ⊆ W ∧
          0 ≤ D₀ ∧ H (χ a a) = y ∧ ContDiffOn ℝ ∞ H D ∧ MapsTo H D X ∧
          (∀ z ∈ D, q (H z) = (ψ z).val) ∧
          ContDiffOn ℝ ∞ P₀ (D ×ˢ Set.univ) ∧
          (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (U : Set Y) (φ : Y → E4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
            ContDiffOn ℝ ∞ (H ∘ φ) U ∧
            ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
              (P₀ (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (U ×ˢ Set.univ)) ∧
        ∀ (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V),
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        let Q := fun n z => (u₀ n z : Matrix2)
        (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
          fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
            matrixRead (B n z j) * Q n z) →
        ∃ g : ℕ → P → SU2,
          (∀ z ∈ X, ∀ p : P, q z = p.val → ∀ F₀ : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
            Frame i (α z) p F₀ →
            let D₁ := op.symm ((F₀.symm.trans (R₁ p)).toContinuousLinearEquiv.toContinuousLinearMap)
            D₁ * star D₁ = 1 ∧ star D₁ * D₁ = 1 ∧
              ∀ n, (g n p : Matrix2) = D₁ * Q n z * star D₁) ∧
        let G₀ := fun n z => (g n (ψ z) : Matrix2)
        ∀ n, ∀ z ∈ D, DifferentiableAt ℝ (G₀ n) z ∧
        ∀ v : E4,
          let p := ψ z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ M₀ : Matrix2,
            fderiv ℝ (G₀ n) z v = G₀ n z * M₀ - P₀ (z, B n (H z)) v * G₀ n z ∧
            (∀ (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
              A₁.val.val = coreConnection S b →
              ‖cutColumnMatrix E Z.frameChart θ A₁ p u - M₀‖ ≤
                D₀ * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n)) ∧
            ∀ (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
              (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
              Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
              let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p u
              Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame hG
    x i R A₀ L t α O X y a R' A' q B₂ lifts
    hi hj ht hα himage hlifts hX hsmall inj hy hbase
    A e hA hae Z W θ hW ha hdomain hcols hone
  have inside : MapsTo α X (Metric.ball (ctr i) R) :=
    normalized_sheet_is_in_the_chart_ball (ctr i) R α X hsmall himage
  obtain ⟨section_read, _⟩ :=
    the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A₀ hi L t α ht hα himage
  have onto := evaluation_on_a_physical_lift S (proj i) (obs i)
    (Metric.ball (ctr i) R) α X inside section_read
  obtain ⟨frames, _⟩ :=
    actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG x i R A₀ L t α O hi ht hα himage hlifts
  let evaluation := fun (z : E4) (γ : ASDAdjoint.Section E) => obs i γ (α z)
  have supply : ∀ z ∈ X, ∀ p : P, q z = p.val →
      Function.Surjective (evaluation z) ∧
      ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F := by
    intro z hz p hq
    exact ⟨onto z hz p hq, frames z (hsmall hz) p hq⟩
  obtain ⟨D, H, P₀, D₀, hD, haD, htarget, hDW, hD₀, hcenter, hH, hmap,
      hproj, hP₀, hpull, solve⟩ :=
    the_prescribed_atom_has_one_ordinary_lift_and_a_smooth_operator_for_the_actual_gauge_and_all_core_errors
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts
      hX hsmall hy hbase A hA hae Z W θ hW ha hdomain hcols hone
  obtain ⟨hopen, hmem, hsub⟩ :=
    open_physical_part_of_the_same_window (χ a) (χ a).symm (χ a).source a D W
      (isOpen_extChartAt_source a) (mem_extChartAt_source a)
      (continuousOn_extChartAt a) (fun _ hp => (χ a).left_inv hp) hD haD hDW
  refine ⟨D, H, P₀, D₀, hD, haD, htarget, hDW, hopen, hmem, hsub,
    hD₀, hcenter, hH, hmap, hproj, hP₀, hpull, ?_⟩
  intro u₀ B op Q hrow
  obtain ⟨f, g, hermitian, determinant, action, normalized, conjugation⟩ :=
    the_actual_gauge_on_an_injective_sheet_acts_in_all_its_unitary_frames_and_in_the_fixed_atom_normalization
      S Z X q evaluation inj supply u₀
  refine ⟨g, conjugation, ?_⟩
  exact solve f g u₀ B hermitian determinant action normalized hrow

end KnotHolonomy.ProofExecution20261113.OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading
