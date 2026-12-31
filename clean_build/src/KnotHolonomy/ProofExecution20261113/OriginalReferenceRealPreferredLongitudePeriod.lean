import KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
import KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open scoped unitInterval

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod

universe u

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

local notation "LI" => 𝓘(ℝ, CollarLogCoordinates)
local notation "RI" => 𝓘(ℝ, ℝ)
local notation "τ" => FundamentalGroup.fundamentalGroupMulEquivOfPath

private def actualRealClosedRestriction (K : Representative) (A : FlatConnection K)
    (hA : ∀ y (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, A.val.val y v = c • BoundaryModel.generator) :
    complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K) := by
  let α : ComplementOriginalSmoothOneForms K :=
    ⟨tangentFormToSU2 (𝓡 3) A.val.val A.val.property.1,
      tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
        (tangentFormToSU2_evaluation_contMDiff (𝓡 3) A.val.val A.val.property.1 A.val.property.2)⟩
  refine ⟨α, ?_⟩
  change nativeSmoothD1 (nativeAdjointConnection (𝓡 3) (zeroComplementForm K)
    (zeroComplementForm_su2 K)) α = 0
  funext y
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.val_injective
  have hα : su2FormToMatrix (𝓡 3) α = A.val.val :=
    su2FormToMatrix_codRestrict (𝓡 3) A.val.val A.val.property.1
  obtain ⟨c, hc⟩ := hA y v
  obtain ⟨d, hd⟩ := hA y w
  have hcα : (α y v : Matrix2) = c • BoundaryModel.generator := hc
  have hdα : (α y w : Matrix2) = d • BoundaryModel.generator := hd
  have hcomm : (α y v : Matrix2) * α y w - (α y w : Matrix2) * α y v = 0 := by
    rw [hcα, hdα]
    change ⁅c • BoundaryModel.generator, d • BoundaryModel.generator⁆ = 0
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hcurv : complementCurvature K A.val.val y = 0 := A.property y
  have he := complementCurvature_affine_expansion K (zeroComplementForm K)
    (zeroComplementForm_su2 K) (zeroComplementForm_contMDiff K) α 1 y v w
  rw [show zeroComplementForm K + (1 : ℝ) • su2FormToMatrix (𝓡 3) α =
       A.val.val by simpa [zeroComplementForm] using hα,
    hcurv, zeroComplementForm_flat, hcomm] at he
  exact (by simpa using he.symm)

private theorem actualRealClosedRestriction_root (K : Representative) (A : FlatConnection K)
    (hA : ∀ y (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, A.val.val y v = c • BoundaryModel.generator)
    (y : Complement K) (v : TangentSpace (𝓡 3) y) :
    SU2Coordinates.rootProjection ((actualRealClosedRestriction K A hA).val y v) = 0 := by
  change (A.val.val y v) 0 1 = 0
  obtain ⟨c, hc⟩ := hA y v
  rw [hc]
  simp [BoundaryModel.generator]

private def actualScalarCharacter (K : Representative) (b : Complement K)
    (p : (y : Complement K) → Path.Homotopic.Quotient b y)
    (α : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K)) :
    FundamentalGroup (Complement K) b →* Multiplicative ℝ where
  toFun q := Multiplicative.ofAdd
    (SU2Coordinates.diagonalProjection (zeroOriginalClosedFormCocycle K b p α q))
  map_one' := by
    change Multiplicative.ofAdd
      (SU2Coordinates.diagonalProjection (zeroOriginalClosedFormCocycle K b p α 1)) =
      Multiplicative.ofAdd 0
    rw [groupCohomology.cocycles₁_map_one, map_zero]
  map_mul' g h := by
    let C := zeroOriginalClosedFormCocycle K b p α
    have hc := (groupCohomology.mem_cocycles₁_iff C).mp C.property g h
    change C (g * h) = RepresentationDeformation.adjointLinear 1 (C h) + C g at hc
    simp only [RepresentationDeformation.adjointLinear_one, Module.End.one_apply] at hc
    change SU2Coordinates.diagonalProjection (C (g * h)) =
      SU2Coordinates.diagonalProjection (C g) + SU2Coordinates.diagonalProjection (C h)
    rw [hc, map_add, add_comm]

private def logClockSpeed (n : ℤ) : CollarLogCoordinates :=
  (2 * Real.pi, (0, (n : ℝ) * (2 * Real.pi)))

private theorem logClock_hasDerivAt (n : ℤ) (a t : ℝ) :
    HasDerivAt (outwardClockLift n a) (logClockSpeed n) t :=
  (hasDerivAt_const_mul (2 * Real.pi)).prodMk
    ((hasDerivAt_const t a).prodMk (hasDerivAt_const_mul ((n : ℝ) * (2 * Real.pi))))

private theorem logClock_smooth (n : ℤ) (a : ℝ) :
    ContMDiff RI LI ∞ (outwardClockLift n a) :=
  ((contDiff_const.mul contDiff_id).prodMk
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id))).contMDiff

private theorem logClock_tangent (n : ℤ) (a t : ℝ) :
    realCurveTangent LI (outwardClockLift n a) t =
      (NormedSpace.fromTangentSpace (outwardClockLift n a t)).symm (logClockSpeed n) := by
  unfold realCurveTangent
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (outwardClockLift n a t)).symm
    (fderiv ℝ (outwardClockLift n a) t (1 : ℝ)) = _
  rw [fderiv_apply_one_eq_deriv, (logClock_hasDerivAt n a t).deriv]

private def unwrappedClockPath (n : ℤ) (a : ℝ) :
    Path (outwardClockLift n a 0) (outwardClockLift n a 1) where
  toFun t := outwardClockLift n a (t : ℝ)
  continuous_toFun := (logClock_smooth n a).continuous.comp continuous_subtype_val
  source' := rfl
  target' := rfl

private theorem logClock_period_eq_difference (K : Representative) (b : Complement K)
    (p : (y : Complement K) → Path.Homotopic.Quotient b y)
    (A : FlatConnection K)
    (hA : ∀ y (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, A.val.val y v = c • BoundaryModel.generator)
    (n : ℤ) (a : ℝ) :
    let α := actualRealClosedRestriction K A hA
    let φ := collarOriginalScalarPrimitive K α 0
    outwardRealPeriod K n a A.val.val = φ (outwardClockLift n a 1) - φ (outwardClockLift n a 0) := by
  intro α φ
  let F := collarComplementCover K
  let f := outwardClockLift n a
  let ζ := fun t : ℝ => zeroClosedScalarPullback K α F (f t) (logClockSpeed n)
  have hD (t : ℝ) : HasDerivAt (φ ∘ f) (ζ t) t :=
    (collarOriginalScalarPrimitive_hasFDerivAt K b p α 0 (f t)).comp_hasDerivAt t
      (logClock_hasDerivAt n a t)
  have hζ : Continuous ζ :=
    ((zeroClosedScalarPullback_contDiff K b p α F (collarComplementCover_contMDiff K)).continuous.comp
      (logClock_smooth n a).continuous).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hD t) (hζ.intervalIntegrable 0 1)
  unfold outwardRealPeriod
  refine (intervalIntegral.integral_congr (fun t _ => ?_)).trans hFTC
  have hcomp := mfderiv_comp_apply t
    ((collarComplementCover_contMDiff K).mdifferentiableAt (by simp))
    ((logClock_smooth n a).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace t).symm 1)
  change realCurveTangent (𝓡 3) (outwardClock K n a) t =
    mfderiv LI (𝓡 3) F (f t) (realCurveTangent LI f t) at hcomp
  rw [logClock_tangent] at hcomp
  change (A.val.val (F (f t)) (realCurveTangent (𝓡 3) (outwardClock K n a) t) 0 0).im = _
  rw [hcomp]
  rfl

/-- The integration character reads the exact real clock, after the actual radial
access path. It is not a character supplied by a Gauss integral or an exponential. -/
private theorem clock_read_on_based_character (K : Representative) (b : Complement K)
    (p : (y : Complement K) → Path.Homotopic.Quotient b y)
    (A : FlatConnection K)
    (hA : ∀ y (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, A.val.val y v = c • BoundaryModel.generator)
    (n : ℤ) (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1))
    (hJ : ∀ t : ℝ, outwardClock K n a t = J (sourcePeriodClock t)) :
    outwardRealPeriod K n a A.val.val =
      (actualScalarCharacter K b p (actualRealClosedRestriction K A hA)
        ((τ w).symm (FundamentalGroup.map J 1 positiveClass))).toAdd := by
  let α := actualRealClosedRestriction K A hA
  let C := complementSimplyConnectedOpenCover K
  let R := complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
  let q := zeroClosedPrimitive K b p α
  let hq := zeroClosedPrimitive_shift K b p α
  let «σ» := collarOriginalLiePrimitive K α 0
  have hR : R = 1 := complementFlatHolonomy_zero K b
  have hroot := actualRealClosedRestriction_root K A hA
  have hσ : Continuous (trivialPrimitiveCoverPullback C p R q hq (collarComplementCover K) «σ») :=
    collarAdditiveLift_continuous K b p α hroot 0
  let η : Path (J 1) (J 1) := positiveLoop.map J.continuous
  have hwhisk : (τ w).symm (FundamentalGroup.map J 1 positiveClass) =
      Path.Homotopic.Quotient.mk ((w.trans η).trans w.symm) := by
    change Path.Homotopic.Quotient.mk (w.trans (η.trans w.symm)) =
      Path.Homotopic.Quotient.mk ((w.trans η).trans w.symm)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hbase : J 1 = collarComplementCover K (outwardClockLift n a 0) := by
    simpa [outwardClock, sourcePeriodClock] using (hJ 0).symm
  have hincr : primitiveMonodromy C p R q hq (Path.Homotopic.Quotient.mk η) 0 =
      «σ» (outwardClockLift n a 1) - «σ» (outwardClockLift n a 0) := by
    have read {y : Complement K} (he : y = collarComplementCover K (outwardClockLift n a 0))
        (γ : Path y y) (hγ : ∀ t : unitInterval, γ t = outwardClock K n a t) :
        primitiveMonodromy C p R q hq (Path.Homotopic.Quotient.mk γ) 0 =
          «σ» (outwardClockLift n a 1) - «σ» (outwardClockLift n a 0) := by
      subst y
      exact trivialPrimitiveCoverPullback_loop_increment C p R q hq (collarComplementCover K)
        «σ» hR hσ (unwrappedClockPath n a) γ hγ
    exact read hbase η (fun t => (hJ (t : ℝ)).symm)
  rw [logClock_period_eq_difference K b p A hA n a, hwhisk]
  change _ = SU2Coordinates.diagonalProjection
    (zeroOriginalClosedFormCocycle K b p α (Path.Homotopic.Quotient.mk ((w.trans η).trans w.symm)))
  rw [zeroOriginalClosedFormCocycle_apply]
  change _ = SU2Coordinates.diagonalProjection (primitiveMonodromyCocycle C p R q hq
    (Path.Homotopic.Quotient.mk ((w.trans η).trans w.symm)))
  rw [trivialPrimitiveMonodromyCocycle_apply _ _ _ _ _ hR]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [trivialPrimitiveMonodromy_whisker _ _ _ _ _ hR, hincr]
  simp only [map_sub, «σ», collarOriginalLiePrimitive, diagonalProjection_diagonalInjection, α]

theorem the_same_actual_boundary_has_real_zero_preferred_longitude_and_signed_beta :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
    let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
    (B true).val.val = (referenceB m hm x.val).form ∧
    ASDReference.BoundaryNormalForm ν ell bd ∧
    (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
        (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
    (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
      incomingPreferredRealPeriod (bd false).val a = 0) ∧
    (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
      S.boundary = bd → S.BoundaryIsFlat) ∧
    (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
      (∀ e : Bool,
        let k := ASDGeometry.endKnot (K := K) e
        let μ := endBaseVolume K ν e
        let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
        let Q := quadraticRows ν (C e) (bd e)
        MemLp β 2 μ ∧ MemLp Q 2 μ ∧
        Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
        ∃ A : FlatConnection k, A.val = C e) →
      ∃ «σ» z : ℤ, |«σ»| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
          ((«σ» : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
            2 * (z : ℝ) / (ν : ℝ))) ∧
    sourceBetaPeriod (sourceBeta m hm x.val (targetReferenceBeta m hm x.val)) =
      -(x.val * ((correctionInteger m : ℝ) * (2 * Real.pi))) ∧
    ∃ (L : FundamentalGroup (Complement K) b →* Multiplicative ℝ)
      (Lbar : Multiplicative ℤ →* Multiplicative ℝ) (k ε : ℝ),
      (∀ g, L g = Lbar (actualIntegerMap m g)) ∧ L (preferredLongitude m) = 1 ∧
      k ≠ 0 ∧ 0 < ε ∧ ε ≤ r0 m hm ∧
      ∀ r : ℝ, 0 < r → r < ε →
        ∃ a : ℝ, outwardClockRadius K a = r ∧
          (∀ j : ℤ, outwardRealPeriod K j a (bd true).val =
            sourceBetaPeriod (sourceBeta m hm x.val (targetReferenceBeta m hm x.val)) -
              x.val * ((j : ℝ) * (2 * Real.pi))) ∧
          ∀ n : ℤ,
            ∃ (J : C(Circle, Complement K)) (w : Path b (J 1)),
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)) ∧
              (∀ t : ℝ, outwardClock K (-n) a t = J (sourcePeriodClock t)) ∧
              (∀ t : unitInterval, (w t : S3) =
                tubeMap K (1,(r+(1-(t : ℝ))*(tubeRadius K-r)) • circleCoordinates 1)) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
                (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n ∧
              orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3)) =
                k * ((correctionInteger m - n : ℤ) : ℝ) ∧
              outwardRealPeriod K (-n) a (bd true).val =
                (L (correctedComplementLongitude K n)).toAdd := by
  intro m hm x hx ν ell hν hcompat K b
  obtain ⟨B, hB, hNormal, hDiag, hIn, hRot, hFlat, hCubic⟩ :=
    the_one_actual_two_end_boundary_has_its_exact_signed_real_outgoing_rotation_periods.{u}
      m hm x hx ν ell hν hcompat
  let A : FlatConnection K := B true
  have hA (y : Complement K) (v : TangentSpace (𝓡 3) y) :
      ∃ c : ℝ, A.val.val y v = c • BoundaryModel.generator := hDiag true y v
  let p : (y : Complement K) → Path.Homotopic.Quotient b y :=
    fun y => Path.Homotopic.Quotient.mk (KnotHolonomy.Family.KnotComplementPathConnected.path K b y)
  let L := actualScalarCharacter K b p (actualRealClosedRestriction K A hA)
  let Lbar := (Abelianization.lift L).comp (actualAbelianization m).symm.toMonoidHom
  have hFactor (g : FundamentalGroup (Complement K) b) : L g = Lbar (actualIntegerMap m g) := by
    change L g = Abelianization.lift L ((actualAbelianization m).symm (actualIntegerMap m g))
    rw [actualIntegerMap_apply, MulEquiv.symm_apply_apply, Abelianization.lift_apply_of]
  have hPref : L (preferredLongitude m) = 1 := by
    rw [← Abelianization.lift_apply_of L, preferredLongitude_abelianization_zero, map_one]
  have hb (s : Circle) : positiveRepresentative m s ≠ (b : S3) :=
    fun he => point_not_mem_image b ⟨s, he⟩
  obtain ⟨k, hk, δ, hδ, _, hGraph⟩ :=
    actual_integer_phase_graph_gauss_integral_detects_preferred_class m (b : S3) hb
  let ε := min δ (r0 m hm)
  have hε : 0 < ε := lt_min hδ (radius_spec m hm).1
  have hεr : ε ≤ r0 m hm := min_le_right _ _
  let β := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
  have hReads (r : ℝ) (hr : 0 < r) (hrε : r < ε) :
      ∃ a : ℝ, outwardClockRadius K a = r ∧
        (∀ j : ℤ, outwardRealPeriod K j a A.val.val =
          sourceBetaPeriod β - x.val * ((j : ℝ) * (2 * Real.pi))) ∧
        ∀ n : ℤ,
          ∃ (J : C(Circle, Complement K)) (w : Path b (J 1)),
            ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)) ∧
            (∀ t : ℝ, outwardClock K (-n) a t = J (sourcePeriodClock t)) ∧
            (∀ t : unitInterval, (w t : S3) =
              tubeMap K (1,(r+(1-(t : ℝ))*(tubeRadius K-r)) • circleCoordinates 1)) ∧
            (τ w).symm (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n ∧
            orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3)) =
              k * ((correctionInteger m - n : ℤ) : ℝ) ∧
            outwardRealPeriod K (-n) a A.val.val = (L (correctedComplementLongitude K n)).toAdd := by
    obtain ⟨a, ha, _, hZero, hEach⟩ := hRot r hr (hrε.trans_le hεr)
    refine ⟨a, ha, fun j => (hEach j).2.trans ?_, ?_⟩
    · rw [hZero]
    · intro n
      obtain ⟨J, w, hSmooth, hGeom, _, hPath, hGroup, hGauss, _⟩ :=
        hGraph n r hr (hrε.trans_le (min_le_left _ _))
      have hSame (t : ℝ) : outwardClock K (-n) a t = J (sourcePeriodClock t) := by
        apply Subtype.ext
        rw [actual_source_rotation_clock_is_the_radial_tube, ha, hGeom]
      refine ⟨J, w, hSmooth, hSame, hPath, hGroup, hGauss, ?_⟩
      have hRead := clock_read_on_based_character K b p A hA (-n) a J w hSame
      rw [hGroup] at hRead
      exact hRead
  -- A positive radius is constructed, so the signed beta identity does not
  -- follow vacuously from an empty collar. The vanishing uses abelianization.
  have hBeta : sourceBetaPeriod β = -(x.val * ((correctionInteger m : ℝ) * (2 * Real.pi))) := by
    obtain ⟨a, _, hAll, hPeriods⟩ := hReads (ε / 2) (by linarith) (by linarith)
    obtain ⟨_, _, _, _, _, _, _, hPeriod⟩ := hPeriods (correctionInteger m)
    change outwardRealPeriod K (-(correctionInteger m)) a A.val.val =
      (L (preferredLongitude m)).toAdd at hPeriod
    rw [hPref] at hPeriod
    change outwardRealPeriod K (-(correctionInteger m)) a A.val.val = 0 at hPeriod
    rw [hAll, Int.cast_neg] at hPeriod
    linarith
  exact ⟨B, hB, hNormal, hDiag, hIn, hFlat, hCubic, hBeta,
    L, Lbar, k, ε, hFactor, hPref, hk, hε, hεr, hReads⟩

end KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
