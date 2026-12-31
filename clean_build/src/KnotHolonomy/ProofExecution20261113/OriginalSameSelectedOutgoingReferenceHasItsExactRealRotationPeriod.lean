import KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsIncomingRealPeriodAndActualEscapeLattice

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod

/-- Actual argument lift of the positive source clock and the integer-rotated
normal ray. The logarithmic radius is kept constant, without replacing the
punctured domain by a cover of the knot axis. -/
def outwardClockLift (n : ℤ) (a t : ℝ) : CollarLogCoordinates :=
  (2 * Real.pi * t, (a, ((n : ℝ) * (2 * Real.pi)) * t))

def outwardClockRadius (K : Representative) (a : ℝ) : ℝ :=
  Real.exp (collarRadialCoordinate (innerRadius K) a)

def outwardClock (K : Representative) (n : ℤ) (a : ℝ) : ℝ → Complement K :=
  collarComplementCover K ∘ outwardClockLift n a

/-- The ordinary, signed, real (00)-Cartan integral, NOT exponential holonomy. -/
def outwardRealPeriod (K : Representative) (n : ℤ) (a : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (A (outwardClock K n a t) (realCurveTangent (𝓡 3) (outwardClock K n a) t) 0 0).im

/-- The unwrapped base clock; this is the same clock used by the original
normalized-source longitude period. -/
def sourcePeriodClock (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

def sourceBetaPeriod (β : CircleForm) : ℝ :=
  ∫ t in (0 : ℝ)..1, β (sourcePeriodClock t) (realCurveTangent (𝓡 1) sourcePeriodClock t)

end KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod

open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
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
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsIncomingRealPeriodAndActualEscapeLattice

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod

universe u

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

/-- Same raw physical path as the radial tube of the integer phase.
This also fixes the winding's sign: the normal argument is +n times the
positive base clock, not the inverse or an arbitrary parameterization. -/
theorem actual_source_rotation_clock_is_the_radial_tube
    (K : Representative) (n : ℤ) (a t : ℝ) :
    (outwardClock K n a t : S3) =
      tubeMap K (sourcePeriodClock t,
        outwardClockRadius K a • circleCoordinates ((sourcePeriodClock t) ^ n)) := by
  change (collarComplementCover K (outwardClockLift n a t) : S3) = _
  rw [collarComplementCover_coe]
  change tubeMap K (sourcePeriodClock t,
    polarPoint (outwardClockRadius K a, ((n : ℝ) * (2 * Real.pi)) * t)) = _
  unfold polarPoint
  have hangle : ((n : ℝ) * (2 * Real.pi)) * t = n • (2 * Real.pi * t) := by
    rw [zsmul_eq_mul, mul_assoc]
  simp only [hangle, Circle.exp_zsmul, sourcePeriodClock, circlePoint]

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

/-- Consume the *existing* source normal form of the literal normalized
reference. Its β still includes the actual transition Maurer term, the clock
pullback and the Weyl minus sign; none is discarded by calling an abelian
holonomy or choosing an alternate reference. -/
private theorem the_actual_source_reference_reads_its_signed_real_integer_rotation_period :
  ∀ (m : ℕ) (hm : 2 ≤ m) (outFreq : ℝ) (n : ℤ) (a : ℝ),
    outwardClockRadius (KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m) a < r0 m hm →
    outwardRealPeriod (KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m) n a (referenceB m hm outFreq).form =
      sourceBetaPeriod (sourceBeta m hm outFreq (targetReferenceBeta m hm outFreq)) -
        outFreq * ((n : ℝ) * (2 * Real.pi)) := by
  intro m hm outFreq n a ha
  let β := sourceBeta m hm outFreq (targetReferenceBeta m hm outFreq)
  have hβ : BetaSmooth β := reference_longitude_smooth m hm outFreq
  have hI := (actual_circle_density_continuous β hβ).intervalIntegrable (μ := volume) 0 1
  unfold outwardRealPeriod sourceBetaPeriod
  calc
    _ = ∫ t in (0 : ℝ)..1,
        (β (sourcePeriodClock t) (realCurveTangent (𝓡 1) sourcePeriodClock t) -
          outFreq * ((n : ℝ) * (2 * Real.pi))) :=
      intervalIntegral.integral_congr (fun t _ =>
        actual_outward_scalar (KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m) (referenceB m hm outFreq).form outFreq
          (r0 m hm) β (reference_collar m hm outFreq) n a ha t)
    _ = _ := by
      rw [intervalIntegral.integral_sub hI (intervalIntegrable_const (c := outFreq * ((n : ℝ) * (2 * Real.pi)))),
        intervalIntegral.integral_const]
      simp [β]

private theorem actual_clock_realizes_small_radius (K : Representative) (r : ℝ)
    (hr : 0 < r) (hi : r < innerRadius K) :
    ∃ a : ℝ, outwardClockRadius K a = r := by
  have hh := Real.strictMonoOn_log (show r ∈ Ioi (0 : ℝ) from hr)
    (show innerRadius K ∈ Ioi (0 : ℝ) from innerRadius_pos K) hi
  refine ⟨collarRadialInverse (innerRadius K) (Real.log r), ?_⟩
  rw [outwardClockRadius, collarRadialCoordinate_inverse hh, Real.exp_log hr]

/-- At every actual admissible physical radius, realize the exact rotated
source tube and compute its integral on the literal output reference. -/
private theorem the_actual_outgoing_source_tube_at_each_small_radius_has_its_exact_signed_real_period :
  ∀ (m : ℕ) (hm : 2 ≤ m) (outFreq r : ℝ),
    0 < r → r < r0 m hm →
    let K := KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m
    ∃ a : ℝ, outwardClockRadius K a = r ∧
      ∀ n : ℤ,
        (∀ t : ℝ, (outwardClock K n a t : S3) =
          tubeMap K (sourcePeriodClock t, r • circleCoordinates ((sourcePeriodClock t) ^ n))) ∧
        outwardRealPeriod K n a (referenceB m hm outFreq).form =
          sourceBetaPeriod (sourceBeta m hm outFreq (targetReferenceBeta m hm outFreq)) -
            outFreq * ((n : ℝ) * (2 * Real.pi)) := by
  intro m hm outFreq r hr hR K
  have hrs : r0 m hm < innerRadius K := by
    have hh := radius_spec m hm
    change sourceRadius m hm / 16 <
      tubeRadius (KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m) / 4
    linarith [hh.2.2.2.2, tubeRadius_pos (KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment.sourceRepresentative m)]
  obtain ⟨a, ha⟩ := actual_clock_realizes_small_radius K r hr (hR.trans hrs)
  refine ⟨a, ha, ?_⟩
  intro n
  refine ⟨?_, ?_⟩
  · intro t
    simpa only [ha] using actual_source_rotation_clock_is_the_radial_tube K n a t
  · exact the_actual_source_reference_reads_its_signed_real_integer_rotation_period
      m hm outFreq n a (ha.trans_lt hR)


theorem the_same_two_end_boundary_has_the_literal_outgoing_period_at_each_integer_rotation :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ r : ℝ, 0 < r → r < r0 m hm →
        ∃ a : ℝ, outwardClockRadius K a = r ∧
          ∀ n : ℤ,
            (∀ t : ℝ, (outwardClock K n a t : S3) =
              tubeMap K (sourcePeriodClock t, r • circleCoordinates ((sourcePeriodClock t) ^ n))) ∧
            outwardRealPeriod K n a (bd true).val =
              sourceBetaPeriod (sourceBeta m hm x.val (targetReferenceBeta m hm x.val)) -
                x.val * ((n : ℝ) * (2 * Real.pi))) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ)) := by
  intro m hm x hx ν ell hν hcompat K
  obtain ⟨B, hR, hN, hdiag, hin, hflat, hcubic⟩ :=
    the_one_actual_two_end_boundary_has_both_diagonal_ends_its_incoming_real_zero_and_the_original_cubic_lattice.{u}
      m hm x hx ν ell hν hcompat
  refine ⟨B, hR, hN, hdiag, hin, ?_, hflat, hcubic⟩
  intro r hr hsmall
  obtain ⟨a, ha, hrot⟩ :=
    the_actual_outgoing_source_tube_at_each_small_radius_has_its_exact_signed_real_period
      m hm x.val r hr hsmall
  refine ⟨a, ha, ?_⟩
  intro n
  obtain ⟨hphys, hperiod⟩ := hrot n
  refine ⟨hphys, ?_⟩
  change outwardRealPeriod K n a (B true).val.val = _
  simpa only [hR] using hperiod

end KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
