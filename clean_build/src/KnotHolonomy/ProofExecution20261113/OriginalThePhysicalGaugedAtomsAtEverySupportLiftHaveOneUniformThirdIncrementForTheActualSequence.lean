import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalWeightedAtomHasTheThirdIncrementForOneActualSequenceInEveryBaseGauge
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence
import KnotHolonomy.ProofExecution20261113.OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero
import KnotHolonomy.ProofExecution20261113.OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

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
open OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence

open OriginalThePhysicalWeightedAtomHasTheThirdIncrementForOneActualSequenceInEveryBaseGauge
open private open_cover_from_all_centres base_reading_in_its_support_patch actual_core_distance_controls physical_limit_in_the_actual_frame from KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence
open private select_image_lifts marked_lift_properties zero_ordered_read from KnotHolonomy.ProofExecution20261113.OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple
set_option maxHeartbeats 880000000
set_option maxRecDepth 158000
set_option synthInstance.maxHeartbeats 6150000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugedAtomsAtEverySupportLiftHaveOneUniformThirdIncrementForTheActualSequence

universe u

private theorem third_increment_on_marked_lift :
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
    let triple := fun {T₀ H₀ : Type} [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
        [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
        (L : ℝ) (W : Set T₀) (a : T₀ → H₀) =>
      let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
          (W : Set T₀) (p : ℝ) (a : T₀ → J) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    (∀ j (K : Set E4), IsCompact K → K ⊆ X j →
      ∀ᶠ L₁ : ℝ in atTop, ∀ n, triple L₁ K (B j n)) →
    let diff := fun (f : E4 → V) (x y h : E4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set (E4)) (C : ℝ) (f : E4 → V) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∀ j₀ : Λ, a j₀ ∈ tsupport Z.ζ → ∀ k l : Fin 4,
      ∃ r C₀ : ℝ, 0 < r ∧ 0 < C₀ ∧ Metric.closedBall (y j₀) r ⊆ X j₀ ∧
        ∀ n, ∃ f : E4 → V,
          (∀ z ∈ Metric.ball (y j₀) r, Tendsto (fun m => actualAd (u₀ j₀ n z)
            (read (i j₀) (T₁ n m) (α j₀ z) k l)) atTop (𝓝 (f z))) ∧
          third (Metric.ball (y j₀) r) C₀ f := by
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
    triple hfields diff third j₀ hsupport k l
  obtain ⟨W, θ, hW, himage, hdomain, hcols, hone, estimate⟩ :=
    the_chosen_physical_charts_give_a_single_neighborhood_and_a_translated_increment_for_the_entire_gauged_atom_sequence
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
  let δ := fun n m => dist (actualCoreOf S (b n m)) (x n)
  have hequations : ∀ n j,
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
          (∀ m, ‖F m - M₀‖ ≤ D₀ j * (∑ d : Fin 4, ‖w d‖) * δ n m) ∧
          Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
    intro n j
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hvelocity, _⟩ := hpatch j
    exact hvelocity n
  obtain ⟨r, C₀, hr, hC₀, hrΩ, hbound⟩ :=
    estimate (H := Fin 4 → V) a D X D₀ H P₀ hdata hwindows hcover
      (G := V) Ω (y j₀) hΩ hyΩ ρ pair J₀ hζ (hη k l) hJ
      j₀ hρU hρsupport hχ B hfields (fun n j => g j n) A₁ T₁ δ
      hactual (actual_core_distance_controls S x b hdist) hequations
  refine ⟨r, C₀, hr, hC₀, hrΩ.trans hΩX, ?_⟩
  intro n
  obtain ⟨f, hf, hc⟩ := hbound n
  refine ⟨f, ?_, hc⟩
  exact physical_limit_in_the_actual_frame Ω (y j₀) r hrΩ J₀
    (fun z => g j₀ n (ρ z)) (u₀ j₀ n)
    (fun m z => normalizedActualAdjointFrame E Z.frameChart (ρ z) (T₁ n m (ρ z) (pair z)))
    (fun m z => read (i j₀) (T₁ n m) (α j₀ z) k l) f
    (fun z hz m => hread n z hz (T₁ n m) k l) hf

theorem the_cover_of_the_actual_loop_image_supplies_the_third_increment_on_every_support_lift_for_the_same_gauged_sequence :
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
    ∀ (Z : Atom S) (x : ℕ → S.Configuration) {Λ : Type}
      (i : Λ → I) (R : Λ → ℝ) (A₀ : Λ → ℕ → Fin 4 → E4 → V)
      (L : Λ → E4 ≃L[ℝ] E4) (t : Λ → ℝ) (α : Λ → E4 ≃ₜ E4)
      (O : Λ → Set M) (X : Λ → Set E4)
      (R' : P → ℝ) (A' : P → ℕ → Fin 4 → E4 → V)
      (A : Λ → ℕ → Fin 4 → E4 → V) (u₀ : Λ → ℕ → E4 → SU2)
      (B : Λ → ℕ → E4 → Fin 4 → V),
      let q := fun j => proj (i j) ∘ α j
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let e := S4StereographicMetric.basis
      (∀ a : P, SameOriginalChartRows S x (.inl a) (R' a) (A' a)) →
      (∀ a ∈ originalWholeLoopImage S Z, ∃ j, ∃ y ∈ X j, q j y = a.val) →
      (∀ j,
        let lifts := fun K : Set M => ((α j) ⁻¹' valid (i j)) ∩ (q j) ⁻¹' K
        let Q := fun n z => (u₀ j n z : Matrix2)
        SameOriginalChartRows S x (i j) (R j) (A₀ j) ∧
        0 < t j ∧ (∀ z, α j z = L j ((L j).symm (ctr (i j)) + t j • z)) ∧
        (α j) '' ClosedBall ⊆ Metric.ball (ctr (i j)) (R j) ∧
        (∀ K : Set M, IsCompact K → K ⊆ closure (O j) →
          lifts K ⊆ B₂ ∧ q j '' lifts K = K) ∧
        IsOpen (X j) ∧ X j ⊆ B₂ ∧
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
    let triple := fun {T₀ H₀ : Type} [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
        [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
        (L : ℝ) (W : Set T₀) (a : T₀ → H₀) =>
      let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
          (W : Set T₀) (p : ℝ) (a : T₀ → J) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    (∀ j (K : Set E4), IsCompact K → K ⊆ X j →
      ∀ᶠ L₁ : ℝ in atTop, ∀ n, triple L₁ K (B j n)) →
    let diff := fun (f : E4 → V) (x y h : E4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set (E4)) (C : ℝ) (f : E4 → V) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∀ j₀ : Λ, ∀ y ∈ X j₀, ∀ a ∈ tsupport Z.ζ, q j₀ y = a.val → ∀ k l : Fin 4,
      ∃ r C₀ : ℝ, 0 < r ∧ 0 < C₀ ∧
        ∀ n, ∃ f : E4 → V,
          (∀ z ∈ Metric.ball y r, Tendsto (fun m => actualAd (u₀ j₀ n z)
            (read (i j₀) (T₁ n m) (α j₀ z) k l)) atTop (𝓝 (f z))) ∧
          third (Metric.ball y r) C₀ f := by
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
  intro I C χ T ctr proj read valid M hG Z x Λ i R A₀ L t α O X R' A' A u₀ B
    q B₂ e hrows hcover hlifts b A₁ T₁ hcore hdist hactual
    triple hfields diff third j₀ y hy a ha hq k l
  rcases
    the_actual_equivariant_atom_either_has_all_its_base_points_on_the_loop_image_or_has_identically_zero_readings
      S Z with ⟨_, hsupport⟩ | ⟨_, _, _, hzero⟩
  · let K : Set P := originalWholeLoopImage S Z
    let incl : P → M := fun v => v.val
    have hain : a ∈ K := hsupport ha
    obtain ⟨idx, point, hchosen⟩ :=
      select_image_lifts K incl X q hcover
    let D := ULift.{u} (Option ↥K)
    let index := fun d : D => d.down.elim j₀ idx
    let centre := fun d : D => d.down.elim y point
    let base := fun d : D => d.down.elim a Subtype.val
    let mark : D := ULift.up none
    have hmark : base mark ∈ tsupport Z.ζ := ha
    obtain ⟨hinside, hall, hpoint⟩ :=
      marked_lift_properties.{u} K incl X q idx point hchosen j₀ y a hy hain hq
    -- Only the window-dependent data are pulled back. The ordinary rows
    -- are evaluated at the base point and the approximants are unchanged.
    obtain ⟨r, C₀, hr, hC₀, _, hlimit⟩ :=
      third_increment_on_marked_lift
        S hG Z x (Λ := D)
        (fun d => i (index d))
        (fun d => R (index d))
        (fun d => A₀ (index d))
        (fun d => L (index d))
        (fun d => t (index d))
        (fun d => α (index d))
        (fun d => O (index d))
        (fun d => X (index d))
        centre base
        (fun d => R' (base d))
        (fun d => A' (base d))
        (fun d => A (index d))
        (fun d => u₀ (index d))
        (fun d => B (index d))
        hinside hall
        (by
          intro d
          obtain ⟨hchart, ht, hα, hball, hlift, hopen, hsub, hcont, hae, heqn⟩ :=
            hlifts (index d)
          obtain ⟨hmem, hproj⟩ := hpoint d
          exact ⟨hchart, hrows (base d), ht, hα, hball, hlift, hopen, hsub,
            hmem, hproj, hcont, hae, heqn⟩)
        b A₁ T₁ hcore hdist hactual
        (fun d => hfields (index d))
        mark hmark k l
    exact ⟨r, C₀, hr, hC₀, hlimit⟩
  · have hT (n m : ℕ) : T₁ n m = 0 :=
      hzero (A₁ n m) (T₁ n m) (hactual n m)
    have hread (d : I) (w : Model 4) : read d 0 w k l = 0 := by
      cases d with
      | inl c =>
        change (T c).continuousLinearMapAt ℝ ((χ c).symm w)
          ((0 : ASDClosedGraph.TwoForm E) ((χ c).symm w)
            ![chartFrame c w k, chartFrame c w l]) = 0
        exact map_zero ((T c).continuousLinearMapAt ℝ ((χ c).symm w))
      | inr s =>
        change (if hw : w ∈ atCover S s then
          actualOrdered S s 0 ⟨w, hw⟩ k l else 0) = 0
        split
        · exact zero_ordered_read S s _ k l
        · rfl
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro n
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro z _
      have hfun :
          (fun m => actualAd (u₀ j₀ n z)
            (read (i j₀) (T₁ n m) (α j₀ z) k l)) = (fun _ : ℕ => (0 : V)) := by
        funext m
        rw [hT n m, hread, map_zero]
      rw [hfun]
      exact tendsto_const_nhds
    · intro w _ z _ h v _ _ _ _ _ _ _
      simp only [diff, sub_self, norm_zero]
      positivity

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugedAtomsAtEverySupportLiftHaveOneUniformThirdIncrementForTheActualSequence
