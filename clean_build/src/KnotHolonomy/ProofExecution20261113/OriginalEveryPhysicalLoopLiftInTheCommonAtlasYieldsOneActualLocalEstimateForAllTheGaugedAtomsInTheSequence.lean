import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint
import KnotHolonomy.ProofExecution20261113.OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen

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
open OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 136000
set_option synthInstance.maxHeartbeats 5400000
open OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen
set_option maxHeartbeats 703000000
set_option maxRecDepth 154000
set_option synthInstance.maxHeartbeats 5510000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence

universe u

private theorem open_cover_from_all_centres
    {P : Type*} {Λ : Type u} [TopologicalSpace P]
    (K W : Set P) (a : Λ → P) (U : Λ → Set P)
    (hcentres : ∀ p ∈ K, ∃ j, p = a j)
    (hpatch : ∀ j, IsOpen (U j) ∧ a j ∈ U j ∧ U j ⊆ W) :
    (∀ j, IsOpen (U j) ∧ U j ⊆ W) ∧
    (∀ p ∈ K, ∃ j, p ∈ U j) := by
  constructor
  · intro j
    exact ⟨(hpatch j).1, (hpatch j).2.2⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := hcentres p hp
    exact ⟨j, (hpatch j).2.1⟩

private theorem base_reading_in_its_support_patch
    {P : Type u} [TopologicalSpace P]
    (ζ : P → ℝ) (a : P) (U : Set P) (ρ : E4 → P) (y : E4)
    (ha : a ∈ U) (hs : a ∈ tsupport ζ) (hρ : ρ y = a) :
    ρ y ∈ U ∧ ρ y ∈ tsupport ζ := by
  rw [hρ]
  exact ⟨ha, hs⟩

private theorem actual_core_distance_controls
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (b : ℕ → ℕ → ActualCore S)
    (hdist : ∀ n, Tendsto (fun m => dist (actualCoreOf S (b n m)) (x n)) atTop (𝓝 0)) :
    let δ := fun n m => dist (actualCoreOf S (b n m)) (x n)
    ∀ n, (∀ m, 0 ≤ δ n m) ∧ Tendsto (δ n) atTop (𝓝 0) := by
  intro δ n
  exact ⟨fun _ => dist_nonneg, hdist n⟩

private theorem physical_limit_in_the_actual_frame
    (Ω : Set E4) (y : E4) (r : ℝ) (hr : Metric.closedBall y r ⊆ Ω)
    (J : E4 → Matrix2 →L[ℝ] V) (g u₀ : E4 → SU2)
    (N R : ℕ → E4 → V) (f : E4 → V)
    (hobs : ∀ z ∈ Ω, ∀ m,
      J z ((g z : Matrix2) * matrixRead (N m z) * ((g z)⁻¹ : SU2)) =
        actualAd (u₀ z) (R m z))
    (hlimit : ∀ z ∈ Metric.ball y r, Tendsto (fun m =>
      J z ((g z : Matrix2) * ASDAdjoint.modelMatrix (N m z) * ((g z)⁻¹ : SU2)))
      atTop (𝓝 (f z))) :
    ∀ z ∈ Metric.ball y r, Tendsto (fun m => actualAd (u₀ z) (R m z))
      atTop (𝓝 (f z)) := by
  intro z hz
  have hzΩ : z ∈ Ω := hr (Metric.ball_subset_closedBall hz)
  exact (hlimit z hz).congr' (Filter.Eventually.of_forall (hobs z hzΩ))

theorem one_lift_at_each_point_of_the_whole_loop_image_gives_uniform_local_limits_for_every_actual_gauged_entry_in_the_sequence :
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
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    S.GeometryConditions →
    ∀ (Z : Atom S) (x : ℕ → S.Configuration) {Λ : Type u}
      (i : Λ → I) (R : Λ → ℝ) (A₀ : Λ → ℕ → Fin 4 → E4 → V)
      (L : Λ → E4 ≃L[ℝ] E4) (t : Λ → ℝ) (α : Λ → E4 ≃ₜ E4)
      (O : Λ → Set M) (X : Λ → Set E4) (y : Λ → E4) (a : Λ → P)
      (R' : Λ → ℝ) (A' : Λ → ℕ → Fin 4 → E4 → V)
      (A : Λ → ℕ → Fin 4 → E4 → V) (u₀ : Λ → ℕ → E4 → SU2)
      (B : Λ → ℕ → E4 → Fin 4 → V),
      let q := fun j => proj (i j) ∘ α j
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let e := S4StereographicMetric.basis
      (∀ j, a j ∈ originalWholeLoopImage S Z) →
      (∀ p ∈ originalWholeLoopImage S Z, ∃ j, p = a j) →
      (∀ j,
        let lifts := fun K : Set M => ((α j) ⁻¹' valid (i j)) ∩ (q j) ⁻¹' K
        let Q := fun n z => (u₀ j n z : Matrix2)
        SameOriginalChartRows S x (i j) (R j) (A₀ j) ∧
        SameOriginalChartRows S x (.inl (a j)) (R' j) (A' j) ∧
        0 < t j ∧ (∀ z, α j z = L j ((L j).symm (ctr (i j)) + t j • z)) ∧
        (α j) '' ClosedBall ⊆ Metric.ball (ctr (i j)) (R j) ∧
        (∀ K : Set M, IsCompact K → K ⊆ closure (O j) →
          lifts K ⊆ B₂ ∧ q j '' lifts K = K) ∧
        IsOpen (X j) ∧ X j ⊆ B₂ ∧ y j ∈ X j ∧ q j (y j) = (a j).val ∧
        (∀ n k, ContinuousOn (A j n k) (X j)) ∧
        (∀ᵐ z ∂(volume : Measure E4).restrict (X j),
          ∀ n k, A j n k z = t j • ∑ d : Fin 4, (L j (e k)) d • A₀ j n d (α j z)) ∧
        (∀ n, ContDiffOn ℝ 1 (Q n) (X j) ∧ ∀ z ∈ X j, ∀ k,
          fderiv ℝ (Q n) z (e k) = Q n z * matrixRead (A j n k z) -
            matrixRead (B j n z k) * Q n z)) →
    ∀ (b : ℕ → ℕ → ActualCore S) (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T₁ : ℕ → ℕ → ASDClosedGraph.TwoForm E),
      (∀ n m, (A₁ n m).val.val = coreConnection S (b n m)) →
      (∀ n, Tendsto (fun m => dist (actualCoreOf S (b n m)) (x n)) atTop (𝓝 0)) →
      (∀ n m, fixedPhysicalAtomRead S Z (A₁ n m) (T₁ n m)) →
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (B₀ : ℝ), 0 ≤ B₀ →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ j n, control (X j) B₀ (B j n)) →
    ∀ j₀ : Λ, a j₀ ∈ tsupport Z.ζ → ∀ k l : Fin 4,
      ∃ r C₀ : ℝ, 0 < r ∧ 0 < C₀ ∧ Metric.closedBall (y j₀) r ⊆ X j₀ ∧
        ∀ n, ∃ f : E4 → V,
          (∀ z ∈ Metric.ball (y j₀) r, Tendsto (fun m => actualAd (u₀ j₀ n z)
            (read (i j₀) (T₁ n m) (α j₀ z) k l)) atTop (𝓝 (f z))) ∧
          control (Metric.ball (y j₀) r) C₀ f := by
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
  intro I C χ T ctr proj read valid M hG Z x Λ i R A₀ L t α O X y a R' A' A u₀ B
    q B₂ e hinside hcentres hlifts b A₁ T₁ hcore hdist hactual
    p hp hp1 nextStep B₀ hB₀ control hfields j₀ hsupport k l
  obtain ⟨W, θ, hW, himage, hdomain, hcols, hone, estimate⟩ :=
    the_actual_open_plateau_and_ordinary_gauge_equations_give_one_local_atom_bound_prior_to_every_sequence
      S Z
  have patches : ∀ d : Λ,
      ∃ (D : Set E4) (H : E4 → E4) (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
        (D₀ : ℝ) (g : ℕ → P → SU2),
        let ψ := (χ (a d)).symm
        IsOpen D ∧ χ (a d) (a d) ∈ D ∧ D ⊆ (χ (a d)).target ∧ MapsTo ψ D W ∧
          IsOpen ((χ (a d)).source ∩ (χ (a d)) ⁻¹' D) ∧ (a d) ∈ (χ (a d)).source ∩ (χ (a d)) ⁻¹' D ∧
          (χ (a d)).source ∩ (χ (a d)) ⁻¹' D ⊆ W ∧
          0 ≤ D₀ ∧ H (χ (a d) (a d)) = (y d) ∧ ContDiffOn ℝ ∞ H D ∧ MapsTo H D (X d) ∧
          (∀ z ∈ D, (q d) (H z) = (ψ z).val) ∧
          ContDiffOn ℝ ∞ P₀ (D ×ˢ Set.univ) ∧
          (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (U : Set Y) (φ : Y → E4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
            ContDiffOn ℝ ∞ (H ∘ φ) U ∧
            ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
              (P₀ (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (U ×ˢ Set.univ)) ∧
        (let G₀ := fun n z => (g n (ψ z) : Matrix2)
        ∀ n, ∀ z ∈ D, DifferentiableAt ℝ (G₀ n) z ∧
        ∀ v : E4,
          let p := ψ z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ M₀ : Matrix2,
            fderiv ℝ (G₀ n) z v = G₀ n z * M₀ - P₀ (z, (B d) n (H z)) v * G₀ n z ∧
            let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ n m) p u
            (∀ m, ‖F m - M₀‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) *
              dist (actualCoreOf S (b n m)) (x n)) ∧
            Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀) ∧
        ((a d) ∈ tsupport Z.ζ →
        ∃ (Ω : Set E4) (ρ : E4 → P)
          (v : ∀ z, Fin 4 → TangentSpace (𝓡 4) (ρ z)) (J₀ : E4 → Matrix2 →L[ℝ] V),
          let U₀ := normalizedActualAdjointFrame E Z.frameChart
          IsOpen Ω ∧ (y d) ∈ Ω ∧ Ω ⊆ (X d) ∧ ρ (y d) = (a d) ∧
          MapsTo ρ Ω W ∧ (∀ z ∈ Ω, (q d) z = (ρ z).val) ∧
          ContDiffOn ℝ ∞ J₀ Ω ∧
          ContDiffOn ℝ ∞ (fun z => χ Z.baseChart (ρ z)) Ω ∧
          ContDiffOn ℝ ∞ (fun z => Z.ζ (ρ z)) Ω ∧
          (∀ k l, ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) ![v z k, v z l]) Ω) ∧
          ∀ n, ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
            J₀ z ((g n (ρ z) : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) ![v z k, v z l])) *
              (((g n (ρ z))⁻¹ : SU2) : Matrix2)) = actualAd ((u₀ d) n z) (read (i d) Y ((α d) z) k l)) := by
    intro d
    obtain ⟨hi, hj, ht, hα, hball, hcompact, hX, hsmall, hy, hbase,
        hcontinuous, hae, hgauge⟩ := hlifts d
    have ha : a d ∈ W := himage (hinside d)
    exact on_the_same_injective_lift_the_physical_rows_give_the_velocity_limit_and_the_actual_gauged_atom_reading
      S hG x (i d) (R d) (A₀ d) (L d) (t d) (α d) (O d) (X d) (y d) (a d)
      (R' d) (A' d) hi hj ht hα hball hcompact hX hsmall hy hbase
      (A d) hcontinuous hae Z W θ hW ha hdomain hcols hone
      (u₀ d) (B d) hgauge b A₁ hcore hdist
  choose D H P₀ D₀ g hpatch using patches
  let U := fun j => (χ (a j)).source ∩ (χ (a j)) ⁻¹' D j
  have hopen : ∀ j, IsOpen (U j) ∧ a j ∈ U j ∧ U j ⊆ W := by
    intro j
    obtain ⟨_, _, _, _, hu, ha, hw, _⟩ := hpatch j
    exact ⟨hu, ha, hw⟩
  obtain ⟨hwindows, hcover⟩ :=
    open_cover_from_all_centres (P := P) (Λ := Λ)
      (originalWholeLoopImage S Z) W a U hcentres hopen
  have hdata : ∀ j, IsOpen (D j) ∧ D j ⊆ (χ (a j)).target ∧ 0 ≤ D₀ j ∧
      MapsTo (H j) (D j) (X j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (V₀ : Set F) (φ : F → E4), IsOpen V₀ → ContDiffOn ℝ ∞ φ V₀ → MapsTo φ V₀ (D j) →
        ContDiffOn ℝ ∞ (H j ∘ φ) V₀ ∧
        ContDiffOn ℝ ∞ (fun w : F × (Fin 4 → V) =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (V₀ ×ˢ Set.univ) := by
    intro j
    obtain ⟨hd, _, htarget, _, _, _, _, hd₀, _, _, hmap, _, _, hpull, _⟩ := hpatch j
    exact ⟨hd, htarget, hd₀, hmap, hpull⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, atSupport⟩ := hpatch j₀
  obtain ⟨Ω, ρ, v, J₀, hΩ, hyΩ, hΩX, hρy, _, _, hJ, hχ, hζ, hη, hread⟩ :=
    atSupport hsupport
  obtain ⟨hρU, hρsupport⟩ :=
    base_reading_in_its_support_patch Z.ζ (a j₀) (U j₀) ρ (y j₀)
      (hopen j₀).2.1 hsupport hρy
  let pair : ∀ z, Fin 2 → TangentSpace (𝓡 4) (ρ z) := fun z => ![v z k, v z l]
  obtain ⟨r, C₀, hr, hC₀, hrΩ, hbound⟩ :=
    estimate (H := Fin 4 → V) a D X D₀ H P₀ hdata hwindows hcover
      (G := V) Ω (y j₀) hΩ hyΩ ρ pair J₀ hζ (hη k l) hJ
      j₀ hρU hρsupport hχ p hp hp1 nextStep B₀ hB₀
  refine ⟨r, C₀, hr, hC₀, hrΩ.trans hΩX, ?_⟩
  intro n
  let δ := fun m => dist (actualCoreOf S (b n m)) (x n)
  obtain ⟨hδ, hlim⟩ := actual_core_distance_controls S x b hdist n
  have hb := hbound (fun j => B j n) (fun j => g j n) (A₁ n) (T₁ n) δ
    (fun j => hfields j n) (hactual n) hδ hlim
  have hequations : ∀ j,
      let ψ := (χ (a j)).symm
      let U₁ := fun z => (g j n (ψ z) : Matrix2)
      let velocity := fun z => P₀ j (z, B j n (H j z))
      ∀ z ∈ D j, DifferentiableAt ℝ U₁ z ∧
      ∀ w : E4,
        let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
        ∃ M₀ : Matrix2,
          fderiv ℝ U₁ z w = U₁ z * M₀ - velocity z w * U₁ z ∧
          let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ n m) (ψ z) u
          (∀ m, ‖F m - M₀‖ ≤ D₀ j * (∑ d : Fin 4, ‖w d‖) * δ m) ∧
          Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
    intro j
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hvelocity, _⟩ := hpatch j
    exact hvelocity n
  obtain ⟨f, hf, hc⟩ := hb hequations
  refine ⟨f, ?_, hc⟩
  exact physical_limit_in_the_actual_frame Ω (y j₀) r hrΩ J₀
    (fun z => g j₀ n (ρ z)) (u₀ j₀ n)
    (fun m z => normalizedActualAdjointFrame E Z.frameChart (ρ z) (T₁ n m (ρ z) (pair z)))
    (fun m z => read (i j₀) (T₁ n m) (α j₀ z) k l) f
    (fun z hz m => hread n z hz (T₁ n m) k l) hf

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence
