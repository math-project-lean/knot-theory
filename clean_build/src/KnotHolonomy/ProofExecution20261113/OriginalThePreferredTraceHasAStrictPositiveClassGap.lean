import KnotHolonomy.ProofExecution20261113.OriginalTheSignedPreferredClockHasItsTwoActualFlatPeriods
import KnotHolonomy.ProofExecution20261113.OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase
import KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes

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

open KnotHolonomy.Dots.V2
open OriginalTheSignedPreferredClockHasItsTwoActualFlatPeriods
open OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase

namespace KnotHolonomy.ProofExecution20261113.OriginalThePreferredTraceHasAStrictPositiveClassGap

/-- Strict birth is sufficient on the whole spectral interval. -/
private theorem actual_angle
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    let t := 2 * Real.pi * x.val
    let u := KnotHolonomy.diagonalParameter m hm t
    let c := Real.tan (u / (2 * (m : ℝ))) * Real.tan u * Real.cos t / Real.sin t
    let β := (KnotHolonomy.concretePhaseModel m hm).beta t
    0 < c ∧ β = -2 * Real.arctan c ∧ β ∈ Ioo (-Real.pi) 0 := by
  intro t u c β
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hu : 0 < u := SU2Representation.diagonalParameter_pos_open m hm t
    (RepresentationInput.angle_mem_strict_birth m hm x hx)
  have hu' := KnotHolonomy.smallPhase_parameter_bounds hm2
    (KnotHolonomy.diagonalParameter_mem m hm t)
  have ht : 0 < t ∧ t < Real.pi / 2 := KnotHolonomy.smallPhase_angle_bounds hm2
    (RepresentationInput.angle_mem_closed m hm x)
  have ht1 : 0 < Real.tan (u / (2 * (m : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos hu (by positivity)) hu'.2.2
  have ht2 : 0 < Real.tan u := Real.tan_pos_of_pos_of_lt_pi_div_two hu hu'.1
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
    (ht.2.trans (half_lt_self Real.pi_pos))
  have hp : 0 < c := div_pos (mul_pos (mul_pos ht1 ht2) hc) hs
  have hb : β = -2 * Real.arctan c := by
    unfold β
    rw [KnotHolonomy.concretePhaseModel_beta]
    rfl
  refine ⟨hp, hb, ?_⟩
  rw [hb]
  constructor <;> linarith [Real.arctan_pos.mpr hp, Real.arctan_lt_pi_div_two c]

private theorem gap_positive (β : ℝ) (hb : β ∈ Ioo (-Real.pi) 0) :
    0 < 2 - 2 * Real.cos β := by
  have h : Real.cos (-β) < Real.cos 0 := Real.strictAntiOn_cos
    (left_mem_Icc.mpr Real.pi_pos.le)
    (show -β ∈ Icc (0 : ℝ) Real.pi from
      ⟨by linarith [hb.2], by linarith [hb.1]⟩) (by linarith [hb.2])
  rw [Real.cos_neg, Real.cos_zero] at h
  linarith

/-- Eliminate the two coordinates without choosing a preferred nonzero
component of the eigenvector. -/
private theorem eigen_trace_equation
    (A : Matrix2) (v : Fin 2 → ℂ) (z : ℂ)
    (hdet : A.det = 1) (hv : v ≠ 0) (he : A.mulVec v = z • v) :
    A.trace * z = z ^ 2 + 1 := by
  have e₀ : A 0 0 * v 0 + A 0 1 * v 1 = z * v 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      using congrFun he 0
  have e₁ : A 1 0 * v 0 + A 1 1 * v 1 = z * v 1 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      using congrFun he 1
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two]
  by_cases h : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro h'
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact h'
    apply mul_right_cancel₀ h₁
    linear_combination A 1 0 * e₀ + (z - A 0 0) * e₁ + v 1 * hdet
  · apply mul_right_cancel₀ h
    linear_combination (z - A 1 1) * e₀ + A 0 1 * e₁ + v 0 * hdet

private theorem eigen_trace (U : SU2) (v : Fin 2 → ℂ) (β : ℝ)
    (hv : v ≠ 0)
    (he : (U : Matrix2).mulVec v = Complex.exp ((β : ℂ) * Complex.I) • v) :
    (U : Matrix2).trace = ((2 * Real.cos β : ℝ) : ℂ) := by
  let z := Complex.exp ((β : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have h : (U : Matrix2).trace * z = z ^ 2 + 1 :=
    eigen_trace_equation _ v z (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2 hv he
  have heq : (U : Matrix2).trace = z + z⁻¹ := by
    apply mul_right_cancel₀ hz
    rw [h, add_mul, inv_mul_cancel₀ hz, pow_two]
  rw [heq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
    neg_mul, Complex.exp_neg]
  unfold z
  ring

private theorem trace_based_conjugation (q U : SU2) :
    ((q * U * q⁻¹ : SU2) : Matrix2).trace = (U : Matrix2).trace := by
  change (((q * U : SU2) : Matrix2) * ((q⁻¹ : SU2) : Matrix2)).trace = _
  rw [Matrix.trace_mul_comm]
  change ((q⁻¹ * (q * U) : SU2) : Matrix2).trace = _
  rw [inv_mul_cancel_left]

/-- Use the original preferred eigenline at the source basepoint, and
independent conjugators for the two physical connections. -/
private theorem actual_holonomies
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let L := preferredLongitude m
    let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)
    ∃ R F : FlatConnection K,
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      holonomy R b L = 1 ∧
      (holonomy R b L : Matrix2).trace = 2 ∧
      (holonomy F b L : Matrix2).trace = ((2 * Real.cos β : ℝ) : ℂ) := by
  intro K b L β
  obtain ⟨R, F, hR, hF, ⟨qR, hr⟩, ⟨qF, hf⟩, _⟩ :=
    the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes
      m hm (oldResidue m x)
  have hL : sourceReferenceModel m hm (oldResidue m x) L = 1 :=
    (the_actual_preferred_eigenline_cancels_the_same_integer_framing_and_uses_two_independent_based_frames
      m hm x hx).1
  have hrL : holonomy R b L = 1 := by
    rw [hr L, hL, mul_one, mul_inv_cancel]
  refine ⟨R, F, hR, hF, hrL, ?_, ?_⟩
  · rw [hrL]
    change (1 : Matrix2).trace = 2
    rw [Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_eq, one_add_one_eq_two]
  · obtain ⟨hv, _, he⟩ :=
      SourceExistingFamilyTransport.source_actual_preferred_eigenphases m hm x hx
    rw [old_sourceRepresentation_eq_full] at he
    rw [hf L, trace_based_conjugation]
    exact eigen_trace _ (SourceExistingFamilyTransport.sourceEigenvector m hm x hx) β hv he

/-- The same positive number separates both based traces after any
independent frame changes and at every sufficiently small physical sample. -/
theorem the_preferred_trace_has_a_strict_positive_class_gap :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let L := preferredLongitude m
  let n := -(correctionInteger m)
  let t := 2 * Real.pi * x.val
  let β := (KnotHolonomy.concretePhaseModel m hm).beta t
  let Δ := 2 - 2 * Real.cos β
  (∃ c : ℝ, 0 < c ∧ β = -2 * Real.arctan c) ∧
  β ∈ Ioo (-Real.pi) 0 ∧ 0 < Δ ∧
  ∃ (R F : FlatConnection K) (ε : ℝ),
    R.val.val = (referenceB m hm x.val).form ∧
    F.val.val = (residueB m hm (oldResidue m x)).form ∧
    holonomy R b L = 1 ∧
    (holonomy R b L : Matrix2).trace = 2 ∧
    (holonomy F b L : Matrix2).trace = ((2 * Real.cos β : ℝ) : ℂ) ∧
    (∀ q p : SU2,
      ((q * holonomy R b L * q⁻¹ : SU2) : Matrix2).trace -
        ((p * holonomy F b L * p⁻¹ : SU2) : Matrix2).trace = (Δ : ℂ)) ∧
    0 < ε ∧ ε ≤ r0 m hm ∧
    (∀ a : ℝ, outwardClockRadius K a < ε →
      let P := outwardRealPeriod K n a R.val.val
      let Q := outwardRealPeriod K n a F.val.val
      P = 0 ∧ Q = -β ∧
      (holonomy R b L : Matrix2).trace = ((2 * Real.cos P : ℝ) : ℂ) ∧
      (holonomy F b L : Matrix2).trace = ((2 * Real.cos Q : ℝ) : ℂ) ∧
      2 * Real.cos P - 2 * Real.cos Q = Δ) ∧
    ∀ r : ℝ, 0 < r → r < ε →
      ∃ (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1)),
        outwardClockRadius K a = r ∧
        (∀ s : ℝ, outwardClock K n a s = J (sourcePeriodClock s)) ∧
        (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
          (FundamentalGroup.map J 1 positiveClass) = L ∧
        2 * Real.cos (outwardRealPeriod K n a R.val.val) -
          2 * Real.cos (outwardRealPeriod K n a F.val.val) = Δ := by
  intro m hm x hx ν ell hν hcompat K b L n t β Δ
  obtain ⟨hc, heq, hb⟩ := actual_angle m hm x hx
  obtain ⟨R, F, hR, hF, hr, htr, htf⟩ := actual_holonomies m hm x hx
  obtain ⟨ε, hε, hεr, hperiod, hloop⟩ :=
    the_signed_preferred_clock_has_its_two_actual_flat_periods m hm x hx ν ell hν hcompat
  refine ⟨⟨_, hc, heq⟩, hb, gap_positive β hb, R, F, ε, hR, hF, hr, htr, htf,
    ?_, hε, hεr, ?_, ?_⟩
  · intro q p
    rw [trace_based_conjugation, trace_based_conjugation, htr, htf]
    unfold Δ
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
  · intro a ha P Q
    have hP : P = 0 := by
      unfold P
      rw [hR]
      exact (hperiod a ha).1
    have hQ : Q = -β := by
      unfold Q
      rw [hF]
      exact (hperiod a ha).2
    refine ⟨hP, hQ, ?_, ?_, ?_⟩
    · rw [hP, Real.cos_zero, mul_one, Complex.ofReal_ofNat, htr]
    · rw [hQ, Real.cos_neg]
      exact htf
    · rw [hP, hQ, Real.cos_zero, mul_one, Real.cos_neg]
  · intro r hradius hsmall
    obtain ⟨a, J, w, ha, hclock, hgroup, hP, hQ⟩ := hloop r hradius hsmall
    refine ⟨a, J, w, ha, hclock, hgroup, ?_⟩
    rw [hR, hF, hP, hQ, Real.cos_zero, mul_one, Real.cos_neg]

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let L := preferredLongitude m
  let n := -(correctionInteger m)
  let t := 2 * Real.pi * x.val
  let β := (KnotHolonomy.concretePhaseModel m hm).beta t
  let Δ := 2 - 2 * Real.cos β
  (∃ c : ℝ, 0 < c ∧ β = -2 * Real.arctan c) ∧
  β ∈ Ioo (-Real.pi) 0 ∧ 0 < Δ ∧
  ∃ (R F : FlatConnection K) (ε : ℝ),
    R.val.val = (referenceB m hm x.val).form ∧
    F.val.val = (residueB m hm (oldResidue m x)).form ∧
    holonomy R b L = 1 ∧
    (holonomy R b L : Matrix2).trace = 2 ∧
    (holonomy F b L : Matrix2).trace = ((2 * Real.cos β : ℝ) : ℂ) ∧
    (∀ q p : SU2,
      ((q * holonomy R b L * q⁻¹ : SU2) : Matrix2).trace -
        ((p * holonomy F b L * p⁻¹ : SU2) : Matrix2).trace = (Δ : ℂ)) ∧
    0 < ε ∧ ε ≤ r0 m hm ∧
    (∀ a : ℝ, outwardClockRadius K a < ε →
      let P := outwardRealPeriod K n a R.val.val
      let Q := outwardRealPeriod K n a F.val.val
      P = 0 ∧ Q = -β ∧
      (holonomy R b L : Matrix2).trace = ((2 * Real.cos P : ℝ) : ℂ) ∧
      (holonomy F b L : Matrix2).trace = ((2 * Real.cos Q : ℝ) : ℂ) ∧
      2 * Real.cos P - 2 * Real.cos Q = Δ) ∧
    ∀ r : ℝ, 0 < r → r < ε →
      ∃ (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1)),
        outwardClockRadius K a = r ∧
        (∀ s : ℝ, outwardClock K n a s = J (sourcePeriodClock s)) ∧
        (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
          (FundamentalGroup.map J 1 positiveClass) = L ∧
        2 * Real.cos (outwardRealPeriod K n a R.val.val) -
          2 * Real.cos (outwardRealPeriod K n a F.val.val) = Δ := the_preferred_trace_has_a_strict_positive_class_gap

end KnotHolonomy.ProofExecution20261113.OriginalThePreferredTraceHasAStrictPositiveClassGap
