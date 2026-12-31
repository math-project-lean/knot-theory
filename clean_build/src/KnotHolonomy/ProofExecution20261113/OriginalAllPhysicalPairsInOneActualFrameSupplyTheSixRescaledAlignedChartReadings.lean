import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound
import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxRecDepth 49000
set_option maxHeartbeats 131000000
set_option synthInstance.maxSize 4096
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 58000
set_option maxHeartbeats 35000000
set_option synthInstance.maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings

universe u


private theorem linear_aligned_matrix (g : SU2) :
    ∃ F : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2,
      ∀ D, F D = (g : Matrix2) * matrixRead D * star (g : Matrix2) := by
  let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let L : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  let A : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun X => (g : Matrix2) * X * star (g : Matrix2)
      map_add' := by
        intro X Y
        change (g : Matrix2) * (X + Y) * star (g : Matrix2) =
          (g : Matrix2) * X * star (g : Matrix2) +
          (g : Matrix2) * Y * star (g : Matrix2)
        rw [mul_add, add_mul]
      map_smul' := by
        intro r X
        change (g : Matrix2) * (r • X) * star (g : Matrix2) =
          r • ((g : Matrix2) * X * star (g : Matrix2))
        rw [mul_smul_comm, smul_mul_assoc] }
  exact ⟨A.comp L, fun _ => rfl⟩

private theorem weighted_pair_limit
    (U : ℕ → SU2) (D : ℕ → Fin 4 → Fin 4 → ASDAdjoint.AdjointModel)
    (c : Fin 4 → Fin 4 → ℝ) (r : ℝ)
    (hD : ∀ a b, CauchySeq (fun n =>
      (U n : Matrix2) * matrixRead (D n a b) * star (U n : Matrix2))) :
    CauchySeq (fun n => (U n : Matrix2) *
      matrixRead (r • ∑ a : Fin 4, ∑ b : Fin 4, c a b • D n a b) *
        star (U n : Matrix2)) := by
  let Z (a b : Fin 4) (n : ℕ) :=
    (U n : Matrix2) * matrixRead (D n a b) * star (U n : Matrix2)
  have hlim : ∀ a b, ∃ M : Matrix2, Tendsto (Z a b) atTop (𝓝 M) :=
    fun a b => cauchySeq_tendsto_of_complete (hD a b)
  choose M hM using hlim
  have hb (a : Fin 4) :
      Tendsto (fun n => ∑ b : Fin 4, c a b • Z a b n) atTop
        (𝓝 (∑ b : Fin 4, c a b • M a b)) := by
    refine tendsto_finsetSum Finset.univ ?_
    intro b _
    exact tendsto_const_nhds.smul (hM a b)
  have ha :
      Tendsto (fun n => ∑ a : Fin 4, ∑ b : Fin 4, c a b • Z a b n) atTop
        (𝓝 (∑ a : Fin 4, ∑ b : Fin 4, c a b • M a b)) :=
    tendsto_finsetSum Finset.univ (fun a _ => hb a)
  have heq :
      (fun n => (U n : Matrix2) *
        matrixRead (r • ∑ a : Fin 4, ∑ b : Fin 4, c a b • D n a b) *
          star (U n : Matrix2)) =
      (fun n => r • ∑ a : Fin 4, ∑ b : Fin 4, c a b • Z a b n) := by
    funext n
    obtain ⟨F, hF⟩ := linear_aligned_matrix (U n)
    rw [← hF]
    simp only [map_smul, map_sum]
    simp only [hF, Z]
  rw [heq]
  have hr : Tendsto (fun n => r • ∑ a : Fin 4, ∑ b : Fin 4, c a b • Z a b n)
      atTop (𝓝 (r • ∑ a : Fin 4, ∑ b : Fin 4, c a b • M a b)) :=
    tendsto_const_nhds.smul ha
  exact hr.cauchySeq

private theorem section_at_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let obs := fun (u : ASDAdjoint.Section E) (z : Model 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (u (χ.symm z)))
        (fun s => if hz : z ∈ atCover S s then
          (S.atlas.charts s).fiberIsometry ⟨z,hz⟩
            (u (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)) else 0) i
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i

    ∀ (z : Model 4) (q : ASDGeometry.Complement G), above z q →
      ∀ k l : Fin 4, ∃ v : Fin 2 → TangentSpace (𝓡 4) q,
        ∀ Y : ASDClosedGraph.TwoForm E, ∃ u : ASDAdjoint.Section E,
          u q = Y q v ∧ read Y z k l = obs u z := by
  intro Knot disk ν omega S i
  cases i with
  | inl a =>
    intro G
    let _ := G.ambientT2
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    intro E J V
    let _ := J.fiberBundle
    let _ := J.vectorBundle
    let _ := J.smoothBundle
    intro read obs above z q hq k l
    change (extChartAt (𝓡 4) a).symm z = q at hq
    subst q
    let p := (extChartAt (𝓡 4) a).symm z
    let v : Fin 2 → TangentSpace (𝓡 4) p :=
      ![chartFrame a z k, chartFrame a z l]
    refine ⟨v, ?_⟩
    intro Y
    let u : ASDAdjoint.Section E :=
      Function.update (fun x => (0 : ASDAdjoint.Fiber E x)) p (Y p v)
    have hu : u p = Y p v := Function.update_self _ _ _
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    exact ⟨u, hu, congrArg (T.continuousLinearMapAt ℝ p) hu.symm⟩
  | inr s =>
    intro G
    let _ := G.ambientT2
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    intro E J V
    let _ := J.fiberBundle
    let _ := J.vectorBundle
    let _ := J.smoothBundle
    intro read obs above z q hq k l
    change ∃ hz : z ∈ atCover S s,
      ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q at hq
    obtain ⟨hz, rfl⟩ := hq
    let w : ↥(atCover S s) := ⟨z,hz⟩
    let C := S.atlas.charts s
    let p := ASDAdjoint.coverPoint ν C.chart w
    let e := ASDAdjoint.coverTangent ν C.chart w
    let v : Fin 2 → TangentSpace (𝓡 4) p :=
      ![e (EuclideanSpace.single k (1 : ℝ)), e (EuclideanSpace.single l (1 : ℝ))]
    refine ⟨v, ?_⟩
    intro Y
    let u : ASDAdjoint.Section E :=
      Function.update (fun x => (0 : ASDAdjoint.Fiber E x)) p (Y p v)
    have hu : u p = Y p v := Function.update_self _ _ _
    refine ⟨u, hu, ?_⟩
    dsimp only [read, obs, Sum.elim]
    rw [dite_eq_left hz, dite_eq_left hz]
    exact congrArg (C.fiberIsometry w) hu.symm


private theorem one_observed_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (q : ASDGeometry.Complement S.completion)
      (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (obs : ASDAdjoint.Section E → ASDAdjoint.AdjointModel)
      (read : ASDClosedGraph.TwoForm E → ASDAdjoint.AdjointModel),
      (∀ Y : ASDClosedGraph.TwoForm E, ∃ u : ASDAdjoint.Section E,
        u q = Y q v ∧ read Y = obs u) →
      (∀ (u : ASDAdjoint.Section E) (w : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (u q) w)) →
      ∀ (Y : ℕ → ASDClosedGraph.TwoForm E) (U : ℕ → SU2),
        CauchySeq (fun n =>
          (U n : Matrix2) * ASDAdjoint.modelMatrix
            (AdjointUnitaryConjugation.adjointConjugation E q B (Y n q v)) *
              star (U n : Matrix2)) →
        CauchySeq (fun n =>
          (U n : Matrix2) * matrixRead (read (Y n)) * star (U n : Matrix2)) := by
  intro Knot disk ν omega S E q v B obs read hext frame Y U h
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨J, _, _, _, hactual, hframe⟩ :=
    one_family_of_bounded_linear_observations_recovers_all_actual_unitary_matrix_entries_on_a_tangent_pair
      S q v B
  have heq :
      (fun n => (U n : Matrix2) * matrixRead (read (Y n)) * star (U n : Matrix2)) =
      (fun n => (U n : Matrix2) * ASDAdjoint.modelMatrix
        (AdjointUnitaryConjugation.adjointConjugation E q B (Y n q v)) *
          star (U n : Matrix2)) := by
    funext n
    obtain ⟨u, hu, hr⟩ := hext (Y n)
    have hD (w : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd SU2Model (read (Y n)) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (Y n q v) w) := by
      rw [hr, ← hu]
      exact frame u w
    exact (hframe (U n) (Y n) (read (Y n)) hD).symm.trans (hactual (U n) (Y n))
  rw [heq]
  exact h

theorem ordinary_and_centered_six_row_convergence_follows_from_the_actual_observations_on_one_physical_full_measure_set :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : ℕ)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → Model 4 → SU2) (as_ : ℕ → Fin 4 → X),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let dom := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => atCover S s) i
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let obs := fun (u : ASDAdjoint.Section E) (z : Model 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (u (χ.symm z)))
        (fun s => if hz : z ∈ atCover S s then
          (S.atlas.charts s).fiberIsometry ⟨z,hz⟩
            (u (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)) else 0) i
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ Metric.ball ctr R ∧
      ∃ q : ASDGeometry.Complement G, above (α z) q ∧ p q ∧
        ∀ B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (u : ASDAdjoint.Section E) (w : E.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u (α z)) (B w) =
              B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (u q) w)) →
          ∀ (Y : ℕ → ASDClosedGraph.TwoForm E) (U : ℕ → SU2),
          (∀ v : Fin 2 → TangentSpace (𝓡 4) q, CauchySeq (fun n =>
            (U n : Matrix2) * ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation E q B (Y n q v)) *
                star (U n : Matrix2))) →
          ∀ j : Fin 6, CauchySeq (fun n => (U n : Matrix2) *
            matrixRead (t ^ 2 • nativePairRead (FL (Y n) (α z)) j) * star (U n : Matrix2)) := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D
    inst₂ inst₄ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P FL obs above hν hw hgauge p hp
  obtain ⟨_, _, htests⟩ :=
    one_uniform_constant_controls_all_rescaled_components_over_the_original_physical_full_measure_set
      S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hw hgauge
  filter_upwards [htests p hp] with z hz
  obtain ⟨hd, hb, q, hq, hprop, _⟩ := hz
  refine ⟨hd, hb, q, hq, hprop, ?_⟩
  intro B frame Y U hY j
  let D' (n : ℕ) (a b : Fin 4) := read (Y n) (α z) a b
  have hD : ∀ a b, CauchySeq (fun n =>
      (U n : Matrix2) * matrixRead (D' n a b) * star (U n : Matrix2)) := by
    intro a b
    obtain ⟨v, hv⟩ := section_at_pair S i (α z) q hq a b
    exact one_observed_pair S q v B (fun u => obs u (α z))
      (fun H => read H (α z) a b) hv frame Y U (hY v)
  let c (a b : Fin 4) :=
    P a (ASDGeometry.pairFirst j) * P b (ASDGeometry.pairSecond j)
  exact weighted_pair_limit U D' c (t ^ 2) hD

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings
