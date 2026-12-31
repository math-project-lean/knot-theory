import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameReadsThePhysicalHeightExactly
import KnotHolonomy.ProofExecution20261113.OriginalSmoothEndCurrentContractsInTheActualWeakTripleCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalOrientedPhysicalFrameContractsTheRelativeCurrentWithItsFirstVector
open OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
set_option backward.isDefEq.respectTransparency false
open OriginalASDLinearizationToNativeFredholm
open OriginalSignedEndFrameReadsThePhysicalHeightExactly
open OriginalSmoothEndCurrentContractsInTheActualWeakTripleCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalIncomingAndOutgoingPhysicalFramesReadTheWeakThreeFormWithTheirTrueSigns

universe u

theorem the_same_actual_core_has_the_correct_physical_time_sign_on_both_original_ends :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : P => actualCompletedHeight d p.val
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      let q := ASDGeometry.endPoint G side p hp
      let Kb := ASDGeometry.endKnot (K := K) side
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let spatial := fun i : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
          (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame
            Kb (ν : ℝ) 1 b i)
      let w := fun i : Fin 3 => ASDGeometry.endVector G side p hp (spatial i,0)
      metricOrientationSign G q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalWeakNativeMetricTripleRead S a.val.val 0 H 0 (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q =
        ASDGeometry.endTimeSign side * originalWeakNativeRankTransgression S a.val.val 0 H 0 q w := by
  intro K d ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel _
  intro hν hS hflat hbound hframes h a A H hA side p ht hp q Kb b spatial w
  have hheight : h q = p.2.val := actualCompletedHeight_openEnd d side p
  have hq : 1 < h q := by rwa [hheight]
  obtain ⟨_, e, he, hgram, hor, hfirst, htail⟩ :=
    the_actual_height_derivative_has_the_original_incoming_and_outgoing_time_signs
      S hS side p ht hp
  have hw : (fun i : Fin 3 => e (EuclideanSpace.single i.succ (1 : ℝ))) = w := by
    funext i
    exact he i.succ
  rw [← hw]
  exact the_signed_contraction_has_the_same_actual_core_and_the_same_reference_at_each_end_point
    S hν hS hflat hbound hframes a A H hA q hq e (ASDGeometry.endTimeSign side)
    hgram hor hfirst htail

end KnotHolonomy.ProofExecution20261113.OriginalIncomingAndOutgoingPhysicalFramesReadTheWeakThreeFormWithTheirTrueSigns
