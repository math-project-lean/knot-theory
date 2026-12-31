import KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
import KnotHolonomy.ProofExecution20261113.OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 4096

open Set Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration
open ReferenceConnection FlatCorrespondence HolonomyPerturbation
open SingularAnalysis.NormalCone SingularAnalysis.FixedCone
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021
open SourceActualGeometryBindings SourceOriginalCollarGaugeNormalization
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsIncomingRealPeriodAndActualEscapeLattice
open OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveClass)
open OriginalReferenceRealPreferredLongitudePeriod
open OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest
set_option maxHeartbeats 28400000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedPreferredClockHasItsTwoActualFlatPeriods

local notation "Hcartan" => KnotHolonomy.Analysis.SU2AngularConnection.H
local notation "RI" => 𝓘(ℝ, ℝ)
local notation "LI" => 𝓘(ℝ, CollarLogCoordinates)

private theorem clockLift_contMDiff (n : ℤ) (a : ℝ) :
    ContMDiff RI LI ∞ (outwardClockLift n a) :=
  ((contDiff_const.mul contDiff_id).prodMk
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id))).contMDiff

private theorem clockLift_hasDerivAt (n : ℤ) (a t : ℝ) :
    HasDerivAt (outwardClockLift n a)
      ((2 * Real.pi, (0, (n : ℝ) * (2 * Real.pi))) : CollarLogCoordinates) t :=
  (hasDerivAt_const_mul (2 * Real.pi)).prodMk
    ((hasDerivAt_const t a).prodMk (hasDerivAt_const_mul ((n : ℝ) * (2 * Real.pi))))

private theorem clockLift_velocity (n : ℤ) (a t : ℝ) :
    realCurveTangent LI (outwardClockLift n a) t =
      (NormedSpace.fromTangentSpace (outwardClockLift n a t)).symm
        ((2 * Real.pi, (0, (n : ℝ) * (2 * Real.pi))) : CollarLogCoordinates) := by
  unfold realCurveTangent
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (outwardClockLift n a t)).symm
    (fderiv ℝ (outwardClockLift n a) t (1 : ℝ)) = _
  rw [fderiv_apply_one_eq_deriv, (clockLift_hasDerivAt n a t).deriv]

private theorem sourcePeriodClock_contMDiff :
    ContMDiff RI (𝓡 1) ∞ sourcePeriodClock :=
  contMDiff_circleExp.comp ((contMDiff_const (c := 2 * Real.pi)).mul contMDiff_id)

private theorem actual_circle_density_continuous (β : CircleForm) (hβ : BetaSmooth β) :
    Continuous (fun t : ℝ => β (sourcePeriodClock t)
      (realCurveTangent (𝓡 1) sourcePeriodClock t)) := by
  have huv : ContMDiff RI (𝓘(ℝ, ℝ).tangent) ∞
      (fun t : ℝ => (⟨t, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1⟩ :
        TangentBundle RI ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv := (sourcePeriodClock_contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp huv
  unfold BetaSmooth at hβ
  exact (hβ.comp hv).continuous

private theorem actual_outward_clock_licensed (K : Representative) (n : ℤ) (a t : ℝ) :
    ‖(collarInnerSource K (outwardClockLift n a t)).val.2‖ = outwardClockRadius K a :=
  collarLogPolar_normal_norm (collarRadialReparam (innerRadius K) (outwardClockLift n a t))

private theorem native_outward_curve_derivative (K : Representative) (n : ℤ) (a t : ℝ) :
    let w := outwardClockLift n a t
    let u := realCurveTangent LI (outwardClockLift n a) t
    let x := collarInnerSource K w
    let v := mfderiv LI sourceModel (collarInnerSource K) w u
    nativeTubeSourceDerivativeEquiv K x v = mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u := by
  intro w u x v
  rw [nativeTubeSourceDerivativeEquiv_apply]
  have hin : MDifferentiableAt sourceModel sourceModel
      (fun x : nativeTubeSourceOpen K => (x : Source)) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply w hin
    ((collarInnerSource_contMDiff K).mdifferentiableAt (by simp)) u).symm

private theorem native_outward_curve_base (K : Representative) (n : ℤ) (a t : ℝ) :
    let w := outwardClockLift n a t
    let u := realCurveTangent LI (outwardClockLift n a) t
    (mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u).1 =
      realCurveTangent (𝓡 1) sourcePeriodClock t := by
  intro w u
  have h1 := mfderiv_comp_apply t
    ((collarInnerPolar_contMDiff (innerRadius K) w).mdifferentiableAt (by simp))
    ((clockLift_contMDiff n a).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace t).symm 1)
  have h2 := mfderiv_comp_apply t
    (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, E2))
      (x := collarInnerPolar (innerRadius K) w))
    (((collarInnerPolar_contMDiff (innerRadius K)).comp (clockLift_contMDiff n a)).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace t).symm 1)
  change mfderiv RI (𝓡 1) sourcePeriodClock t ((NormedSpace.fromTangentSpace t).symm 1) =
    mfderiv sourceModel (𝓡 1) Prod.fst (collarInnerPolar (innerRadius K) w)
      (mfderiv RI sourceModel (collarInnerPolar (innerRadius K) ∘ outwardClockLift n a) t
        ((NormedSpace.fromTangentSpace t).symm 1)) at h2
  rw [h1, mfderiv_fst] at h2
  exact h2.symm

private theorem actual_curve_coefficient_eq_native (K : Representative) (n : ℤ) (a t : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    let w := outwardClockLift n a t
    let u := realCurveTangent LI (outwardClockLift n a) t
    let x := collarInnerSource K w
    let v := mfderiv LI sourceModel (collarInnerSource K) w u
    A (outwardClock K n a t) (realCurveTangent (𝓡 3) (outwardClock K n a) t) =
      nativeTubeMatrixPullback K A x v := by
  intro w u x v
  have h1 := mfderiv_comp_apply t
    ((collarComplementCover_contMDiff K).mdifferentiableAt (by simp))
    ((clockLift_contMDiff n a).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace t).symm 1)
  have h2 := mfderiv_comp_apply w
    ((nativeTubeParam_contMDiff K).mdifferentiableAt (by simp))
    ((collarInnerSource_contMDiff K).mdifferentiableAt (by simp)) u
  change A (outwardClock K n a t)
    (mfderiv RI (𝓡 3) (outwardClock K n a) t ((NormedSpace.fromTangentSpace t).symm 1)) =
      A (nativeTubeParam K x) (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x v)
  exact congrArg (A (nativeTubeParam K x)) (h1.trans h2)

private theorem cartan_im_read (s : ℝ) : ((s • Hcartan) 0 0).im = s := by
  change (s • Complex.I).im = s
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]

private theorem actual_outward_scalar (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (outFreq R : ℝ)
    (β : CircleForm) (hc : NativeCollarNormalForm K A outFreq β R)
    (n : ℤ) (a : ℝ) (ha : outwardClockRadius K a < R) (t : ℝ) :
    (A (outwardClock K n a t) (realCurveTangent (𝓡 3) (outwardClock K n a) t) 0 0).im =
      β (sourcePeriodClock t) (realCurveTangent (𝓡 1) sourcePeriodClock t) -
        outFreq * ((n : ℝ) * (2 * Real.pi)) := by
  let w := outwardClockLift n a t
  let u := realCurveTangent LI (outwardClockLift n a) t
  let x := collarInnerSource K w
  let v := mfderiv LI sourceModel (collarInnerSource K) w u
  have hx : ‖x.val.2‖ < R := (actual_outward_clock_licensed K n a t).trans_lt ha
  have h := actual_curve_coefficient_eq_native K n a t A
  change A (outwardClock K n a t) (realCurveTangent (𝓡 3) (outwardClock K n a) t) =
    nativeTubeMatrixPullback K A x v at h
  rw [h, hc x hx v, native_outward_curve_derivative K n a t,
    native_outward_curve_base K n a t]
  have hu : sourceAngularForm (x : Source)
      (mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u) =
        (n : ℝ) * (2 * Real.pi) := by
    dsimp only [u]
    rw [clockLift_velocity]
    exact sourceAngularForm_collarInnerPolar (innerRadius K) w _
  rw [hu, ← add_smul, cartan_im_read]
  change -outFreq * ((n : ℝ) * (2 * Real.pi)) +
    β (sourcePeriodClock t) (realCurveTangent (𝓡 1) sourcePeriodClock t) = _
  ring


private theorem collar_period (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (freq R : ℝ)
    (β : CircleForm) (hβ : BetaSmooth β) (hc : NativeCollarNormalForm K A freq β R)
    (n : ℤ) (a : ℝ) (ha : outwardClockRadius K a < R) :
    outwardRealPeriod K n a A = sourceBetaPeriod β - freq * ((n : ℝ) * (2 * Real.pi)) := by
  have hI := (actual_circle_density_continuous β hβ).intervalIntegrable (μ := volume) 0 1
  unfold outwardRealPeriod sourceBetaPeriod
  calc
    _ = ∫ t in (0 : ℝ)..1,
        (β (sourcePeriodClock t) (realCurveTangent (𝓡 1) sourcePeriodClock t) -
          freq * ((n : ℝ) * (2 * Real.pi))) :=
      intervalIntegral.integral_congr (fun t _ => actual_outward_scalar K A freq R β hc n a ha t)
    _ = _ := by
      rw [intervalIntegral.integral_sub hI
        (intervalIntegrable_const (c := freq * ((n : ℝ) * (2 * Real.pi)))),
        intervalIntegral.integral_const]
      simp

/-- The angular term cancels for every common integer winding. -/
private theorem common_winding_difference
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (j : ℤ) (a : ℝ)
    (ha : outwardClockRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) a < r0 m hm) :
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    outwardRealPeriod K j a (residueB m hm (oldResidue m x)).form -
      outwardRealPeriod K j a (referenceB m hm x.val).form =
      sourceBetaPeriod (sourceBeta m hm x.val
        (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))) -
        sourceBetaPeriod (sourceBeta m hm x.val (targetReferenceBeta m hm x.val)) := by
  intro K
  have hR := collar_period K _ _ _ _ (reference_longitude_smooth m hm x.val)
    (reference_collar m hm x.val) j a ha
  have hF := collar_period K _ _ _ _ (residue_longitude_smooth m hm (oldResidue m x))
    (residue_collar m hm (oldResidue m x)) j a ha
  rw [hF, hR, oldResidue_val, sub_sub_sub_cancel_right]

/-- A single based preferred loop realizes both periods at each small radius. -/
theorem the_signed_preferred_clock_has_its_two_actual_flat_periods :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  let n := -(correctionInteger m)
  let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ r0 m hm ∧
    (∀ a : ℝ, outwardClockRadius K a < ε →
      outwardRealPeriod K n a (referenceB m hm x.val).form = 0 ∧
      outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form = -β) ∧
    ∀ r : ℝ, 0 < r → r < ε →
      ∃ (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1)),
        outwardClockRadius K a = r ∧
        (∀ t : ℝ, outwardClock K n a t = J (sourcePeriodClock t)) ∧
        (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
          (FundamentalGroup.map J 1 positiveClass) = preferredLongitude m ∧
        outwardRealPeriod K n a (referenceB m hm x.val).form = 0 ∧
        outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form = -β := by
  intro m hm x hx ν ell hν hcompat K b n β
  obtain ⟨_, _, _, _, _, _, _, hBeta, _, _, _, ε, _, _, _, hε, hεr, hRead⟩ :=
    the_same_actual_boundary_has_real_zero_preferred_longitude_and_signed_beta.{0}
      m hm x hx ν ell hν hcompat
  have both (a : ℝ) (ha : outwardClockRadius K a < ε) :
      outwardRealPeriod K n a (referenceB m hm x.val).form = 0 ∧
      outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form = -β := by
    have hsmall := ha.trans_le hεr
    have hR : outwardRealPeriod K n a (referenceB m hm x.val).form = 0 := by
      rw [collar_period K _ _ _ _ (reference_longitude_smooth m hm x.val)
        (reference_collar m hm x.val) n a hsmall, hBeta]
      dsimp only [n]
      rw [Int.cast_neg]
      ring
    have hd : outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form -
        outwardRealPeriod K n a (referenceB m hm x.val).form = -β :=
      (common_winding_difference m hm x n a hsmall).trans
        ((the_actual_two_periods_are_the_real_phase_on_the_closed_interval_and_give_the_original_native_action_test
          m hm).2.1 x)
    rw [hR, sub_zero] at hd
    exact ⟨hR, hd⟩
  refine ⟨ε, hε, hεr, both, ?_⟩
  intro r hr hsmall
  obtain ⟨a, ha, _, hLoops⟩ := hRead r hr hsmall
  obtain ⟨J, w, _, hClock, _, hGroup, _, _⟩ := hLoops (correctionInteger m)
  exact ⟨a, J, w, ha, hClock, hGroup, both a (ha.trans_lt hsmall)⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  let n := -(correctionInteger m)
  let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ r0 m hm ∧
    (∀ a : ℝ, outwardClockRadius K a < ε →
      outwardRealPeriod K n a (referenceB m hm x.val).form = 0 ∧
      outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form = -β) ∧
    ∀ r : ℝ, 0 < r → r < ε →
      ∃ (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1)),
        outwardClockRadius K a = r ∧
        (∀ t : ℝ, outwardClock K n a t = J (sourcePeriodClock t)) ∧
        (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
          (FundamentalGroup.map J 1 positiveClass) = preferredLongitude m ∧
        outwardRealPeriod K n a (referenceB m hm x.val).form = 0 ∧
        outwardRealPeriod K n a (residueB m hm (oldResidue m x)).form = -β := the_signed_preferred_clock_has_its_two_actual_flat_periods

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedPreferredClockHasItsTwoActualFlatPeriods
