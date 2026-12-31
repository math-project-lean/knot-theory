import KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualProjectionInEveryPhysicalWindowUsesOneSmoothSignedTable
import KnotHolonomy.ProofExecution20261113.OriginalOneSignedCoefficientFormulaGivesTheActualEndReadingOnTheWholePositiveCollar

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
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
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
open OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows
open OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames
open private physical_hodge_coeff_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
set_option maxHeartbeats 672000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 6900
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSelfDualProjectionInEveryPhysicalWindowUsesOneSmoothSignedTable OriginalOneSignedCoefficientFormulaGivesTheActualEndReadingOnTheWholePositiveCollar
open KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open B2853NativeDeterminantFrame (normalizedActualAdjointFrame)
open KnotHolonomy.Family.KnotComplement
open private endSlice from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
set_option maxHeartbeats 931000000
set_option maxRecDepth 170000
set_option synthInstance.maxHeartbeats 6100000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryProjectedTimedPairIsOneActualThreeVelocityGradientBeforeTheChoiceOfWeights

universe u

private theorem combine_rows {E : Type*} {F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (J : E →ₗ[ℝ] F)
    (a : Fin 6 → ℝ) (t : Fin 6 → Fin 3 → ℝ) (m : Fin 3 → E) :
    (∑ p, a p • J (∑ j, t p j • m j)) =
      J (∑ j, (∑ p, a p * t p j) • m j) := by
  simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem one_smooth_time_space_and_three_velocity_table_reads_each_projected_actual_lift_before_all_weight_choices :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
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
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    ∀ (side : Bool), (ν : ℝ) ≠ 0 →
    let P := ASDGeometry.Complement S.completion
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let U := {p : P | ∃ r : Completion.PositiveTime, ∃ y : Z, p = endSlice S.completion side r y}
    IsOpen U ∧
    ∀ a ∈ U,
      let χ := extChartAt (𝓡 4) a
      let D' := χ.target ∩ χ.symm ⁻¹' U
      IsOpen D' ∧ χ a ∈ D' ∧
      ∀ (X : Set E4) (α d : E4 → E4) (h : Fin 4 → Fin 4 → E4 → ℝ),
        ContDiffOn ℝ ∞ α X → MapsTo α X (Metric.ball ctr R) →
        ContDiffOn ℝ ∞ d X → MapsTo d X D' →
        (∀ k j, ContDiffOn ℝ ∞ (h k j) X) →
        ∀ k l : Fin 4, ∃ (r : E4 → Completion.PositiveTime) (y : E4 → Z) (b : Fin 3 → E4 → ℝ),
          ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ,ℝ) ∞ r X ∧
          ContDiffOn ℝ ∞ (fun z => (r z).val) X ∧
          ContMDiffOn 𝓘(ℝ, E4) (𝓡 3) ∞ y X ∧
          (∀ j, ContDiffOn ℝ ∞ (b j) X) ∧
          ∀ z ∈ X, χ.symm (d z) = endSlice S.completion side (r z) (y z) ∧
            let q := χ.symm (d z)
            let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
            let v := fun k : Fin 4 => ∑ j, h k j z • (chartFrame a (d z) j : E4)
            ∀ (a₀ : P) (T : Matrix2), T ∈ SU2 →
            (∀ w, op T (restrictedFrame E a₀ q w) = ASDReference.endCoefficient E side q w) →
            ∀ (u g g₁ : SU2) (J₀ : Matrix2 →L[ℝ] V), (g₁ : Matrix2) = (g : Matrix2) * star T →
            (∀ (Y : ASDClosedGraph.TwoForm E) (j m : Fin 4),
              J₀ ((g : Matrix2) * matrixRead (normalizedActualAdjointFrame E a₀ q (Y q ![v j, v m])) *
                star (g : Matrix2)) = actualAd u (read Y (α z) j m)) →
            ∀ («Π₀» : FamilyAt Knot) (V₀ : ∀ e, SmoothGradientOutput ν («Π₀» e))
              (path : Bool → ℝ → Perturbation) (a₁ : ActualCore S)
              (R₀ : EndRestrictionOutput S (coreConnection S a₁)) (W : ASDClosedGraph.TwoForm E),
              actualTimedLift S «Π₀» V₀ path (coreConnection S a₁) R₀ W →
              actualAd u (read (ASDClosedGraph.selfDualPart E S.metricData.metric W) (α z) k l) =
              if hr : 1 < (r z).val then
                let B := (V₀ side).gradient (path side (r z).val) (R₀.connection side (r z) hr)
                let L := (g₁ : Matrix2)
                J₀ (∑ j : Fin 3, b j z • (L * B.val (y z)
                  (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 (y z) j) * star L))
              else 0 := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr read hInput side hν P Z U
  obtain ⟨hop, hchart⟩ :=
    one_smooth_coefficient_table_reads_the_true_timed_lift_on_any_pair_in_the_same_corrected_end_frame S side
  refine ⟨hop, ?_⟩
  intro a ha χ D'
  obtain ⟨hD,haD,r,y,c,hr,hrv,hy,hc,hraw⟩ := hchart a ha hν
  refine ⟨hD,haD,?_⟩
  intro X α d h hα hαm hd hdm hh k l
  obtain ⟨w,hw,hproj⟩ :=
    the_same_six_smooth_coefficients_read_every_actual_projected_gauged_pair_even_at_the_axis
      S x F hG i R σ₀ g A D hInput X α hα hαm k l
  let t := fun (p : Fin 6) (j : Fin 3) (z : E4) =>
    ∑ m : Fin 4, ∑ n : Fin 4, h (ASDGeometry.pairFirst p) m z *
      h (ASDGeometry.pairSecond p) n z * c m n j (d z)
  let b := fun (j : Fin 3) (z : E4) => ∑ p : Fin 6, w p z * t p j z
  refine ⟨r ∘ d, y ∘ d, b, hr.comp hd.contMDiffOn hdm, hrv.comp hd hdm,
    hy.comp hd.contMDiffOn hdm, ?_, ?_⟩
  · intro j
    unfold b
    apply ContDiffOn.sum
    intro p _
    apply (hw p).mul
    unfold t
    apply ContDiffOn.sum
    intro m _
    apply ContDiffOn.sum
    intro n _
    exact ((hh _ m).mul (hh _ n)).mul ((hc m n j).comp hd hdm)
  intro z hz
  obtain ⟨he,hread⟩ := hraw (d z) (hdm hz)
  refine ⟨he, ?_⟩
  intro q op v a₀ T hT hframe u g₀ g₁ J₀ hg₁ hpair «Π₀» V₀ path a₁ R₀ W hW
  have H := hread a₀ T hT hframe «Π₀» V₀ path a₁ R₀ W hW g₀
  have Hpair (p : Fin 6) := (hpair W (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p)).symm.trans
    (congrArg J₀ (H (fun m => h (ASDGeometry.pairFirst p) m z)
      (fun n => h (ASDGeometry.pairSecond p) n z)))
  refine (hproj z hz W u).trans ?_
  by_cases ht : 1 < (r (d z)).val
  · rw [dite_eq_left (show 1 < ((r ∘ d) z).val from ht)]
    let B := (V₀ side).gradient (path side (r (d z)).val) (R₀.connection side (r (d z)) ht)
    let L := (g₀ : Matrix2) * star T
    let M := fun j : Fin 3 => L * B.val (y (d z))
      (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 (y (d z)) j) * star L
    rw [hg₁]
    refine Eq.trans ?_ (combine_rows J₀.toLinearMap (fun p => w p z) (fun p j => t p j z) M)
    apply Finset.sum_congr rfl
    intro p _
    have hp := Hpair p
    rw [dite_eq_left ht] at hp
    exact congrArg (fun v : V => w p z • v) hp
  · rw [dite_eq_right (show ¬ 1 < ((r ∘ d) z).val from ht)]
    apply Finset.sum_eq_zero
    intro p _
    have hp := Hpair p
    rw [dite_eq_right ht, map_zero] at hp
    exact (congrArg (fun v : V => w p z • v) hp).trans (smul_zero _)

end KnotHolonomy.ProofExecution20261113.OriginalEveryProjectedTimedPairIsOneActualThreeVelocityGradientBeforeTheChoiceOfWeights
