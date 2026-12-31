import KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod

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

open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent

universe u

private theorem sourceBeta_scales_at_nonzero (m : ℕ) (hm : 2 ≤ m)
    (x «ω» : ℝ) (hx : x ≠ 0) :
    sourceBeta m hm «ω» (targetReferenceBeta m hm «ω») =
      («ω» / x) • sourceBeta m hm x (targetReferenceBeta m hm x) := by
  funext s
  apply ContinuousLinearMap.ext
  intro v
  let a : ℝ := birthReferenceFrequency m
  have ha : a ≠ 0 := (birthReferenceFrequency_pos m hm).ne'
  simp only [sourceBeta, targetReferenceBeta, flatAbelianReferenceBeta,
    Pi.smul_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  change _ = _
  field_simp [ha, hx]

private theorem sourceBetaPeriod_smul_real (c : ℝ) (β : CircleForm) :
    sourceBetaPeriod (c • β) = c * sourceBetaPeriod β := by
  unfold sourceBetaPeriod
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]

theorem the_same_boundary_reads_gauss_ratio_and_all_signed_source_beta_periods :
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
    (∀ «ω» : ℝ, sourceBetaPeriod (sourceBeta m hm «ω» (targetReferenceBeta m hm «ω»)) =
      -(«ω» * ((correctionInteger m : ℝ) * (2 * Real.pi)))) ∧
    ∃ (k ε : ℝ), k ≠ 0 ∧ 0 < ε ∧ ε ≤ r0 m hm ∧
      ∀ r : ℝ, 0 < r → r < ε →
        ∃ a : ℝ, outwardClockRadius K a = r ∧
          outwardRealPeriod K (-(correctionInteger m)) a (bd true).val = 0 ∧
          ∀ n : ℤ,
            ∃ (J : C(Circle, Complement K)) (w : Path b (J 1)),
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)) ∧
              (∀ t : ℝ, outwardClock K (-n) a t = J (sourcePeriodClock t)) ∧
              (∀ t : unitInterval, (w t : S3) =
                tubeMap K (1,(r+(1-(t : ℝ))*(tubeRadius K-r)) • circleCoordinates 1)) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
                (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n ∧
              let g := orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3))
              outwardRealPeriod K (-n) a (bd true).val =
                (-(x.val * (2 * Real.pi)) / k) * g ∧
              (outwardRealPeriod K (-n) a (bd true).val = 0 ↔ n = correctionInteger m) := by
  intro m hm x hx ν ell hν hcompat K b
  obtain ⟨B, hB, hN, hDiag, hIn, hFlat, hCubic, hBeta,
    L, _, k, ε, _, hPref, hk, hε, hεr, hRead⟩ :=
    the_same_actual_boundary_has_real_zero_preferred_longitude_and_signed_beta.{u}
      m hm x hx ν ell hν hcompat
  have hxpos : 0 < x.val := (parameterHolonomy m hm x).property.1
  refine ⟨B, hB, hN, hDiag, hIn, hFlat, hCubic, ?_, k, ε, hk, hε, hεr, ?_⟩
  · intro «ω»
    rw [sourceBeta_scales_at_nonzero m hm x.val «ω» hxpos.ne', sourceBetaPeriod_smul_real, hBeta]
    field_simp [hxpos.ne']
  · intro r hr hrε
    obtain ⟨a, ha, hRot, hGraphs⟩ := hRead r hr hrε
    obtain ⟨_, _, _, _, _, _, _, hActualPref⟩ := hGraphs (correctionInteger m)
    change outwardRealPeriod K (-(correctionInteger m)) a (B true).val.val =
      (L (preferredLongitude m)).toAdd at hActualPref
    rw [hPref] at hActualPref
    change outwardRealPeriod K (-(correctionInteger m)) a (B true).val.val = 0 at hActualPref
    refine ⟨a, ha, hActualPref, ?_⟩
    intro n
    obtain ⟨J, w, hJ, hSame, hRadial, hClass, hGauss, _⟩ := hGraphs n
    refine ⟨J, w, hJ, hSame, hRadial, hClass, ?_, ?_⟩
    · rw [hRot, hBeta, Int.cast_neg, hGauss, Int.cast_sub]
      field_simp [hk]
      ring
    · rw [hRot, hBeta, Int.cast_neg]
      have he : -(x.val * ((correctionInteger m : ℝ) * (2 * Real.pi))) -
          x.val * (-(n : ℝ) * (2 * Real.pi)) =
          (x.val * (2 * Real.pi)) * ((n : ℝ) - (correctionInteger m : ℝ)) := by ring
      rw [he, mul_eq_zero, or_iff_right (mul_ne_zero hxpos.ne' (by positivity)), sub_eq_zero]
      constructor
      · intro h
        exact_mod_cast h
      · intro h
        exact_mod_cast h

end KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
