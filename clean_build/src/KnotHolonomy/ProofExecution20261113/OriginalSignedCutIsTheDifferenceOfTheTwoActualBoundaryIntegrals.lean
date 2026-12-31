import KnotHolonomy.ProofExecution20261113.OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices
import KnotHolonomy.ProofExecution20261113.OriginalRealEndMatrixPairingIsTheNativeCubicTransgression
import KnotHolonomy.ProofExecution20261113.OriginalIncomingAndOutgoingPhysicalFramesReadTheWeakThreeFormWithTheirTrueSigns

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
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices
open OriginalRealEndMatrixPairingIsTheNativeCubicTransgression
open OriginalIncomingAndOutgoingPhysicalFramesReadTheWeakThreeFormWithTheirTrueSigns

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals

universe u

open private sliceParameter slice_off_axis endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

private theorem signed_normalization (x y : ℝ) :
    -(4 * Real.pi ^ 2) *
      (ASDGeometry.endTimeSign false * ((-2 / (8 * Real.pi ^ 2)) * x) +
       ASDGeometry.endTimeSign true * ((-2 / (8 * Real.pi ^ 2)) * y)) = y - x := by
  rw [show ASDGeometry.endTimeSign false = -1 by simp [ASDGeometry.endTimeSign],
    show ASDGeometry.endTimeSign true = 1 by simp [ASDGeometry.endTimeSign]]
  field_simp [Real.pi_ne_zero]; ring

theorem the_actual_signed_smooth_cut_is_the_outgoing_integral_minus_the_incoming_integral :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (R : EndRestrictionOutput S (coreConnection S a))
        (t : ℝ) (ht : 1 < t),
        let u := a.val.val
        let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalWeakNativeMetricTripleRead S u 0 H 0 (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q
        let Φ := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
        let Z := fun e => R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
        let L := fun (e : Bool) (y : EndBase Knot e) =>
          inner ℝ (formRows ν (Z e) y - formRows ν (S.boundary e) y)
            (spatialRows ν (Z e) y - (1/3 : ℝ) • quadraticRows ν (Z e) (S.boundary e) y)
        (∀ (e : Bool) (y : EndBase Knot e), J (pt e t y) =
          ASDGeometry.endTimeSign e * ((-2 / (8 * Real.pi ^ 2)) * L e y)) ∧
        Φ t = (∫ y, L true y ∂endBaseVolume Knot ν true) -
              (∫ y, L false y ∂endBaseVolume Knot ν false) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hS hflat hbound hframes h c hc pt slice a A H hA R t ht u J Φ Z L
  let G := S.completion
  let r : Completion.PositiveTime := ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩
  have hpoint (e : Bool) (y : EndBase Knot e) :
      J (pt e t y) = ASDGeometry.endTimeSign e * ((-2 / (8 * Real.pi ^ 2)) * L e y) := by
    let p := sliceParameter e r y
    let hp := slice_off_axis G e r y
    let q := endSlice G e r y
    have hq : pt e t y = q := by
      apply Subtype.ext
      refine ((hc e).1 (endTimeCylinder Knot e (t,y))).trans ?_
      simp only [canonicalEndPoint, endTimeCylinder, dite_eq_left ht]
      rfl
    let k := ASDGeometry.endKnot (K := Knot) e
    let cone := patchedConeFrame k (ν : ℝ) 1 y
    let v := fun i : Fin 3 => ASDGeometry.endVector G e p hp
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase Knot e → UnitS3) y (cone i), 0)
    have hsign : J q = ASDGeometry.endTimeSign e *
        originalWeakNativeRankTransgression S u 0 H 0 q v :=
      the_same_actual_core_has_the_correct_physical_time_sign_on_both_original_ends
        S hν hS hflat hbound hframes a A H hA e p ht hp
    obtain ⟨hform, hcurv⟩ :=
      the_same_actual_restriction_reads_both_the_affine_difference_and_the_true_spatial_cartan_rows
        S hS a A H hA R e r ht y
    have hcubic : originalWeakNativeRankTransgression S u 0 H 0 q v =
        (-2 / (8 * Real.pi ^ 2)) * L e y :=
      the_true_commutator_and_the_three_actual_curvature_rows_give_the_exact_cubic_end_value
        S e p hp u H v (Z e) y hform hcurv
    rw [hq, hsign, hcubic]
  have hslice (e : Bool) : slice J e t =
      ASDGeometry.endTimeSign e * ((-2 / (8 * Real.pi ^ 2)) *
        ∫ y, L e y ∂endBaseVolume Knot ν e) := by
    unfold slice
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (hpoint e))
  refine ⟨hpoint, ?_⟩
  unfold Φ
  rw [hslice false, hslice true]
  exact signed_normalization _ _

end KnotHolonomy.ProofExecution20261113.OriginalSignedCutIsTheDifferenceOfTheTwoActualBoundaryIntegrals
