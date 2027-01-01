import KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorTailEnergy
import KnotHolonomy.ContractRevision20261030.ActualOriginalTargetTimeL2Bound
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Remove only the far cutoff from the SAME actual annihilator end field.
The remaining derivative of timeTailCutoff 0 is controlled by the two
original target zero jets on C4 = {actualAttachedTime <= 4}.  The C4 norm
is their literal WithLp 2 product norm; the exact physical norm-square
identity gives coefficient one, with no dimension comparison constant.

Epsilon and the fixed derivative bound B precede delta and every Regular
profile.  The positive c(delta) precedes phi, D0, y, side and anchor.
No compactness, regularity, rough time derivative or graph-domain premise
is added.  Compactness of these same two C4 readouts on the annihilator
is a separate local-PDE consumer and is not imported here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorCollarEstimate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeProductEndSmoothOneForm
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceHilbert NativeConeHilbertSeparable ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualReferenceCorePhysicalPairing ActualEndTargetDualCoordinates
open ActualEndAuxiliaryTargetL2 ActualEndAnnihilatorHilbertTime
open ActualEndAnnihilatorTailEnergy ActualElectricCutoffTime
open ActualOriginalTargetTimeL2Bound TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The same two genuine target components, restricted to the whole C4
middle.  This definition makes no assertion of compactness. -/
def actualAuxiliaryTargetC4Norm (y : actualAuxiliaryTarget S) : ℝ :=
  ‖WithLp.toLp 2
    (actualPhysicalJetRestrict S 0 0 0 (actualBracketInterior S 4)
      (actualLowerTargetScalarH0Map S y),
     actualPhysicalJetRestrict S 2 0 0 (actualBracketInterior S 4)
      (actualLowerTargetTwoH0Map S y))‖

include hS in
private theorem actualAnnihilator_nearCutoff_target_middle_bound
    (B : ℝ) (hB : 0 ≤ B)
    (hderiv : ∀ t : ℝ, |deriv (timeTailCutoff 0) t| ≤ B)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S) :
    (eLpNorm (fun t : Completion.PositiveTime =>
      deriv (timeTailCutoff 0) t.val • actualAuxiliaryTargetEndTime S z0 side anchor y t)
      2 nativeEndTailTimeMeasure).toReal ≤ B * actualAuxiliaryTargetC4Norm S y := by
  classical
  letI := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let C := actualBracketInterior S 4
  let A : ASDGeometry.Complement S.completion →
      WithLp 2 (ActualEndCoefficient 0 × ActualEndCoefficient 2) :=
    fun q => WithLp.toLp 2 (y.val.ofLp.1 q,y.val.ofLp.2 q)
  let g := C.indicator (fun q => ‖A q‖)
  let gp := fun p : NativeEndProduct K side => g (nativeProductEndPoint S.completion side p)
  let f := actualAuxiliaryTargetEndReadout S z0 side anchor y
  let wf := fun p : NativeEndProduct K side => deriv (timeTailCutoff 0) p.2.val • f p
  have hC : MeasurableSet C := actualBracketInterior_measurable S 4
  have hA : MemLp A 2 S.measure := by
    apply memLp_prodLp_iff.mpr
    constructor
    · change MemLp (y.val.ofLp.1 : ASDGeometry.Complement S.completion →
        ActualEndCoefficient 0) 2 S.measure
      exact Lp.memLp y.val.ofLp.1
    · change MemLp (y.val.ofLp.2 : ASDGeometry.Complement S.completion →
        ActualEndCoefficient 2) 2 S.measure
      exact Lp.memLp y.val.ofLp.2
  have hg : MemLp g 2 S.measure := hA.norm.indicator hC
  have hgp : MemLp gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualWeakEnd_memLp S hS z0 side g 2 hg
  have hf : MemLp f 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualAuxiliaryTargetEndReadout_memLp S hS hS.metric.1 z0 side anchor y
  have hread : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖f p‖ = ‖A (nativeProductEndPoint S.completion side p)‖ := by
    filter_upwards [actualAuxiliaryTargetEndReadout_norm_sq_ae S hS z0 side anchor y]
      with p hp
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact hp.trans (WithLp.prod_norm_sq_eq_of_L2
      (A (nativeProductEndPoint S.completion side p))).symm
  have hm : AEStronglyMeasurable wf (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    (((timeTailCutoff_contDiff 0).continuous_deriv (by simp)).comp
      (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
  have hdom : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖wf p‖ ≤ (B • gp) p := by
    filter_upwards [hread] with p hpread
    have hnonneg : 0 ≤ gp p := indicator_nonneg (fun q _ => norm_nonneg (A q)) _
    by_cases hp : p.2.val ≤ 4
    · have hq : nativeProductEndPoint S.completion side p ∈ C := by
        change actualAttachedTime d
          (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)) ≤ (4 : ℝ)
        rw [actualAttachedTime_openEnd_all]
        exact hp
      change ‖deriv (timeTailCutoff 0) p.2.val • f p‖ ≤ B*g _
      rw [norm_smul,Real.norm_eq_abs,hpread]
      change _ ≤ B*C.indicator (fun q => ‖A q‖) _
      rw [indicator_of_mem hq]
      exact mul_le_mul_of_nonneg_right (hderiv p.2.val) (norm_nonneg _)
    · have hz : deriv (timeTailCutoff 0) p.2.val = 0 :=
        timeTailCutoff_deriv_zero_high 0 p.2.val
          (by simpa using (le_of_lt (lt_of_not_ge hp)))
      change ‖deriv (timeTailCutoff 0) p.2.val • f p‖ ≤ B*gp p
      rw [hz,zero_smul,norm_zero]
      exact mul_nonneg hB hnonneg
  have hw : MemLp wf 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    apply (hgp.const_smul B).of_le hm
    filter_upwards [hdom] with p hp
    exact hp.trans (le_abs_self _)
  have hproduct : (eLpNorm wf 2 (nativeProductEndTailMeasure K (nu : ℝ) side)).toReal ≤
      B*lpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    calc
      _ ≤ (eLpNorm (B • gp) 2 (nativeProductEndTailMeasure K (nu : ℝ) side)).toReal :=
        ENNReal.toReal_mono (hgp.const_smul B).eLpNorm_ne_top
          (eLpNorm_mono_ae_real hm hdom)
      _ = _ := by
        rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hB,ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hB]
        rfl
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hend : lpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) ≤
      lpNorm g 2 S.measure := by
    apply ENNReal.toReal_mono hg.eLpNorm_ne_top
    calc
      eLpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) =
          eLpNorm g 2 (S.measure.restrict (nativeProductEndPoint S.completion side ''
            nativeProductEndTail K side)) :=
        eLpNorm_comp_measurePreserving hg.aestronglyMeasurable.restrict hmp
      _ ≤ eLpNorm g 2 S.measure := eLpNorm_mono_measure _ Measure.restrict_le_self
  let J0 := actualPhysicalJetRestrict S 0 0 0 C (actualLowerTargetScalarH0Map S y)
  let J2 := actualPhysicalJetRestrict S 2 0 0 C (actualLowerTargetTwoH0Map S y)
  have hJ0ae : (J0 : ASDGeometry.Complement S.completion → ActualEndCoefficient 0)
      =ᵐ[S.measure.restrict C] y.val.ofLp.1 := by
    have h := actualPhysicalJetRestrict_ae S 0 0 0 C (actualLowerTargetScalarH0Map S y)
    rw [(actualLowerTargetH0Map_zeroJets S y).1] at h
    exact h
  have hJ2ae : (J2 : ASDGeometry.Complement S.completion → ActualEndCoefficient 2)
      =ᵐ[S.measure.restrict C] y.val.ofLp.2 := by
    have h := actualPhysicalJetRestrict_ae S 2 0 0 C (actualLowerTargetTwoH0Map S y)
    rw [(actualLowerTargetH0Map_zeroJets S y).2] at h
    exact h
  have hJ0sq : ‖J0‖^2 =
      ∫ q, ‖y.val.ofLp.1 q‖^2 ∂S.measure.restrict C := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ0ae] with q hq
    rw [hq,real_inner_self_eq_norm_sq]
  have hJ2sq : ‖J2‖^2 =
      ∫ q, ‖y.val.ofLp.2 q‖^2 ∂S.measure.restrict C := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ2ae] with q hq
    rw [hq,real_inner_self_eq_norm_sq]
  have hAC := hA.restrict C
  have hAsq : (eLpNorm A 2 (S.measure.restrict C)).toReal^2 =
      ∫ q, ‖A q‖^2 ∂S.measure.restrict C := by
    rw [← Lp.norm_toLp A hAC,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hAC] with q hq
    rw [hq,real_inner_self_eq_norm_sq]
  have hpair : (eLpNorm A 2 (S.measure.restrict C)).toReal =
      actualAuxiliaryTargetC4Norm S y := by
    change _ = ‖WithLp.toLp 2 (J0,J2)‖
    apply (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
    calc
      _ = ∫ q, ‖A q‖^2 ∂S.measure.restrict C := hAsq
      _ = ∫ q, (‖y.val.ofLp.1 q‖^2+‖y.val.ofLp.2 q‖^2)
          ∂S.measure.restrict C := by
        apply integral_congr_ae
        filter_upwards with q
        exact WithLp.prod_norm_sq_eq_of_L2 (A q)
      _ = (∫ q, ‖y.val.ofLp.1 q‖^2 ∂S.measure.restrict C) +
          (∫ q, ‖y.val.ofLp.2 q‖^2 ∂S.measure.restrict C) :=
        integral_add ((Lp.memLp y.val.ofLp.1).restrict C).norm.integrable_sq
          ((Lp.memLp y.val.ofLp.2).restrict C).norm.integrable_sq
      _ = ‖J0‖^2+‖J2‖^2 := by rw [hJ0sq,hJ2sq]
      _ = _ := (WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (J0,J2))).symm
  have hmiddle : lpNorm g 2 S.measure = actualAuxiliaryTargetC4Norm S y := by
    change (eLpNorm (C.indicator (fun q => ‖A q‖)) 2 S.measure).toReal = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hC,
      eLpNorm_norm A hAC.aestronglyMeasurable]
    exact hpair
  change (eLpNorm (fun t : Completion.PositiveTime => deriv (timeTailCutoff 0) t.val •
    productL2Slice _ f t) 2 nativeEndTailTimeMeasure).toReal ≤ _
  rw [productL2Slice_time_smul_eLpNorm_two _ _ hf
    (fun t : Completion.PositiveTime => deriv (timeTailCutoff 0) t.val) hw]
  exact hproduct.trans (by simpa only [hmiddle] using mul_le_mul_of_nonneg_left hend hB)

include hS in
/-- A fixed physical C4 observation controls the SAME annihilator tail.
The geometry epsilon and B precede delta; c(delta) precedes every profile,
reference realization, annihilator vector, end and anchor. -/
theorem exists_actualEndAnnihilatorCollarEstimate (z0 : Circle) :
    ∃ epsilon B : ℝ, 0 < epsilon ∧ 0 ≤ B ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            ∀ (y : actualAuxiliaryTarget S),
              actualReferenceCoreOutputAnnihilator (withWeight S delta phi) D0 y →
              ∀ (side : Bool) (anchor : physicalEndOpen S.completion side),
                c side * (eLpNorm (fun t : Completion.PositiveTime =>
                  timeTailCutoff 0 t.val • actualAuxiliaryTargetEndTime S z0 side anchor y t)
                    2 nativeEndTailTimeMeasure).toReal ≤
                  B * actualAuxiliaryTargetC4Norm S y := by
  obtain ⟨epsilon,hepsilon,henergy⟩ := exists_actualEndAnnihilatorCutoffEnergy S hS z0
  obtain ⟨B,hB,hderiv,hcompact⟩ := exists_timeTailCutoff_deriv_bounds
  refine ⟨epsilon,B,hepsilon,hB,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hprofiles⟩ := henergy delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi D0 hD0 y hy side anchor
  let U := actualAuxiliaryTargetEndTime S z0 side anchor y
  have hU : MemLp U 2 nativeEndTailTimeMeasure :=
    actualAuxiliaryTargetEndTime_memLp S hS z0 side anchor y
  have hcut (n : ℕ) :
      c side * (eLpNorm (fun t : Completion.PositiveTime =>
        compactTimeTailCutoff 0 n t.val • U t) 2 nativeEndTailTimeMeasure).toReal ≤
      (eLpNorm (fun t : Completion.PositiveTime =>
        deriv (compactTimeTailCutoff 0 n) t.val • U t) 2 nativeEndTailTimeMeasure).toReal := by
    have h := hprofiles phi hphi D0 hD0 y hy side anchor (compactTimeTailCutoff 0 n)
      (compactTimeTailCutoff_contDiff 0 n) (compactTimeTailCutoff_hasCompactSupport 0 n)
      (compactTimeTailCutoff_tsupport_tail 0 n)
    rw [(originalTimeCutoff_memLp_norm (compactTimeTailCutoff 0 n)
        (compactTimeTailCutoff_contDiff 0 n).continuous
        (compactTimeTailCutoff_hasCompactSupport 0 n) (compactTimeTailCutoff_tsupport_tail 0 n)
        U hU).2,
      (originalTimeCutoff_memLp_norm (deriv (compactTimeTailCutoff 0 n))
        ((compactTimeTailCutoff_contDiff 0 n).continuous_deriv (by simp))
        (compactTimeTailCutoff_hasCompactSupport 0 n).deriv
        (tsupport_deriv_subset.trans (compactTimeTailCutoff_tsupport_tail 0 n)) U hU).2] at h
    exact h
  have hexhaust := positiveTime_tail_energy_of_compact 0 (c side) U (fun _ => 0) hU
    MemLp.zero' (fun n => by
      simpa only [smul_zero,eLpNorm_zero',ENNReal.toReal_zero,zero_add] using hcut n)
  have htail : c side * (eLpNorm (fun t : Completion.PositiveTime =>
      timeTailCutoff 0 t.val • U t) 2 nativeEndTailTimeMeasure).toReal ≤
      (eLpNorm (fun t : Completion.PositiveTime => deriv (timeTailCutoff 0) t.val • U t)
        2 nativeEndTailTimeMeasure).toReal := by
    simpa only [smul_zero,eLpNorm_zero',ENNReal.toReal_zero,zero_add] using hexhaust
  exact htail.trans (actualAnnihilator_nearCutoff_target_middle_bound S hS B hB
    (hderiv 0) z0 side anchor y)

#print axioms actualAuxiliaryTargetC4Norm
#print axioms exists_actualEndAnnihilatorCollarEstimate
end KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorCollarEstimate
end
