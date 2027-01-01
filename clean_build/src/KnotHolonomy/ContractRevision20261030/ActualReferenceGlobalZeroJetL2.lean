import KnotHolonomy.ContractRevision20261030.ActualReferenceGraphTailL2
import KnotHolonomy.ContractRevision20261030.FiniteBandLpBounds

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same original zero jet is split using theta_0 of the actual attached
time. Its near part is supported in the whole compact middle C4; the
far part is covered by the two literal original tails. The existing
finite-cover bound and exact product measure transport are sufficient.

The final estimate retains the actual reference whole-graph operator,
original order-m core and genuine target. It has one geometry epsilon,
then C(delta), then every admitted Regular profile. End anchors are
constructed internally from a nonempty actual tail image; an empty image
has zero restricted norm. No end-nonemptiness input is introduced.

This is a global ZERO-JET L2 estimate with a compact zero-jet remainder.
Original-order H^m coercivity, a first reference Fredholm theorem,
physical/base cokernel identification and numerical index remain open.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroJetL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceHilbert NativeConeHilbertSeparable ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRowBounds
open ActualReferenceGraphTailL2 ActualOriginalTargetTimeL2Bound
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open TimeTailCutoffGeometry FiniteBandLpBounds

private theorem global_zeroJet_arithmetic (A B D M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    M+A*(2*D+B*M) ≤ (1+(2+B)*A)*(D+M) := by
  nlinarith [mul_nonneg hA hM,mul_nonneg (mul_nonneg hA hB) hD]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

abbrev actualReferenceCore :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order

/-- The image of the same literal t>1 product tail. -/
def actualReferenceEndTail (side : Bool) : Set (ASDGeometry.Complement S.completion) :=
  nativeProductEndPoint S.completion side '' nativeProductEndTail K side

/-- Scalar bookkeeping for the norm of the SAME physical zero jet. -/
def actualReferenceFarScalar (b : actualReferenceCore S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  timeTailCutoff 0 (actualAttachedTime d q.val) *
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q‖

def actualReferenceNearScalar (b : actualReferenceCore S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  (1-timeTailCutoff 0 (actualAttachedTime d q.val)) *
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val q‖

theorem actualReferenceEndTail_measurable (side : Bool) :
    MeasurableSet (actualReferenceEndTail S side) :=
  (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding.measurableSet_image.mpr
    (nativeProductEndTail_measurable K side)

private theorem actualReference_coeff_memLp (b : actualReferenceCore S) :
    MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
      S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have h := b.val.property.2 (0 : Fin (S.order+1))
  simpa only [Fin.val_zero,nativeWeightedJet_order_zero] using h

theorem actualReferenceFarScalar_nonneg (b : actualReferenceCore S)
    (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualReferenceFarScalar S b q :=
  mul_nonneg (timeTailCutoff_bounds 0 _).1 (norm_nonneg _)

theorem actualReferenceNearScalar_nonneg (b : actualReferenceCore S)
    (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualReferenceNearScalar S b q :=
  mul_nonneg (sub_nonneg.mpr (timeTailCutoff_bounds 0 _).2) (norm_nonneg _)

theorem actualReference_scalarParts_memLp (b : actualReferenceCore S) :
    MemLp (actualReferenceNearScalar S b) 2 S.measure ∧
      MemLp (actualReferenceFarScalar S b) 2 S.measure := by
  let coeff := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
  have hc : MemLp coeff 2 S.measure := actualReference_coeff_memLp S b
  have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
      timeTailCutoff 0 (actualAttachedTime d q.val)) :=
    (timeTailCutoff_contDiff 0).continuous.comp
      ((actualAttachedTime_continuous d).comp continuous_subtype_val)
  have hn : AEStronglyMeasurable (actualReferenceNearScalar S b) S.measure :=
    (continuous_const.sub ht).aestronglyMeasurable.mul hc.norm.aestronglyMeasurable
  have hf : AEStronglyMeasurable (actualReferenceFarScalar S b) S.measure :=
    ht.aestronglyMeasurable.mul hc.norm.aestronglyMeasurable
  constructor
  · apply hc.norm.of_le hn
    filter_upwards with q
    rw [Real.norm_of_nonneg (actualReferenceNearScalar_nonneg S b q),
      Real.norm_of_nonneg (norm_nonneg _)]
    change (1-timeTailCutoff 0 (actualAttachedTime d q.val))*‖coeff q‖ ≤ ‖coeff q‖
    exact (mul_le_mul_of_nonneg_right
      (sub_le_self (1 : ℝ) (timeTailCutoff_bounds 0 _).1) (norm_nonneg _)).trans_eq
        (one_mul _)
  · apply hc.norm.of_le hf
    filter_upwards with q
    rw [Real.norm_of_nonneg (actualReferenceFarScalar_nonneg S b q),
      Real.norm_of_nonneg (norm_nonneg _)]
    change timeTailCutoff 0 (actualAttachedTime d q.val)*‖coeff q‖ ≤ ‖coeff q‖
    exact (mul_le_mul_of_nonneg_right (timeTailCutoff_bounds 0 _).2
      (norm_nonneg _)).trans_eq (one_mul _)

/-- A support point is in an original end, with its original complement
and time witnesses. This uses the proved exhaustive physical cover. -/
theorem actualReference_far_support_in_ends (b : actualReferenceCore S)
    (q : ASDGeometry.Complement S.completion)
    (hq : actualReferenceFarScalar S b q ≠ 0) :
    ∃ side : Bool, q ∈ actualReferenceEndTail S side := by
  have hcut : timeTailCutoff 0 (actualAttachedTime d q.val) ≠ 0 := by
    intro hz
    exact hq (by simp only [actualReferenceFarScalar,hz,zero_mul])
  rcases nativeComplement_middle_or_exact_tail S.completion q with hnear |
      ⟨side,p,ht,hp,he⟩
  · exact False.elim (hcut (timeTailCutoff_eq_zero 0 _ (by norm_num; linarith)))
  · let pp : NativeEndProduct K side :=
      (⟨p.1,(nativeOpenEnd_offAxis_iff S.completion side p).mp hp⟩,p.2)
    refine ⟨side,pp,ht,?_⟩
    exact Subtype.ext (congrArg Subtype.val he.symm)

theorem actualReference_far_norm_le_sum_ends (b : actualReferenceCore S) :
    lpNorm (actualReferenceFarScalar S b) 2 S.measure ≤
      ∑ side : Bool, lpNorm (actualReferenceFarScalar S b) 2
        (S.measure.restrict (actualReferenceEndTail S side)) := by
  classical
  have hf := (actualReference_scalarParts_memLp S b).2
  simpa only [one_mul] using lpNorm_le_mul_sum_restrict S.measure
    (actualReferenceFarScalar S b) hf (actualReferenceFarScalar S b)
    (actualReferenceEndTail S) Finset.univ (fun side _ => actualReferenceEndTail_measurable S side)
    1 zero_le_one (by
      intro q
      have hn (side : Bool) : 0 ≤ (actualReferenceEndTail S side).indicator
          (fun q => ‖actualReferenceFarScalar S b q‖) q :=
        indicator_nonneg (fun _ _ => norm_nonneg _) _
      by_cases hz : actualReferenceFarScalar S b q = 0
      · rw [hz,norm_zero,one_mul]
        exact Finset.sum_nonneg (fun side _ => hn side)
      · obtain ⟨side,hside⟩ := actualReference_far_support_in_ends S b q hz
        simpa only [one_mul,indicator_of_mem hside] using
          (Finset.single_le_sum (fun side _ => hn side) (Finset.mem_univ side)))

theorem actualReference_near_norm_le_middle (b : actualReferenceCore S) :
    lpNorm (actualReferenceNearScalar S b) 2 S.measure ≤
      lpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
        (S.measure.restrict (actualBracketInterior S 4)) := by
  classical
  let coeff := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
  let C := actualBracketInterior S 4
  have hc : MemLp coeff 2 S.measure := actualReference_coeff_memLp S b
  have hC : MeasurableSet C := actualBracketInterior_measurable S 4
  calc
    _ ≤ lpNorm (C.indicator (fun q => ‖coeff q‖)) 2 S.measure := by
      apply lpNorm_mono_real (hc.norm.indicator hC)
      intro q
      rw [Real.norm_of_nonneg (actualReferenceNearScalar_nonneg S b q)]
      by_cases hq : q ∈ C
      · rw [indicator_of_mem hq]
        change (1-timeTailCutoff 0 (actualAttachedTime d q.val))*‖coeff q‖ ≤ ‖coeff q‖
        exact (mul_le_mul_of_nonneg_right
          (sub_le_self (1 : ℝ) (timeTailCutoff_bounds 0 _).1) (norm_nonneg _)).trans_eq
            (one_mul _)
      · have ht : 4 < actualAttachedTime d q.val := lt_of_not_ge hq
        have hcut : timeTailCutoff 0 (actualAttachedTime d q.val) = 1 :=
          timeTailCutoff_eq_one 0 _ (by norm_num; linarith)
        simp only [actualReferenceNearScalar,hcut,sub_self,zero_mul,indicator_of_notMem hq]
        exact le_rfl
    _ = _ := by
      change (eLpNorm _ 2 S.measure).toReal = (eLpNorm coeff 2 (S.measure.restrict C)).toReal
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hC,
        eLpNorm_norm coeff hc.aestronglyMeasurable.restrict]

/-- The same physical global L2 norm is controlled by its actual compact
middle norm and its two original end contributions. -/
theorem actualReference_global_zeroJet_cover_bound (b : actualReferenceCore S) :
    lpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2 S.measure ≤
      lpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
        (S.measure.restrict (actualBracketInterior S 4)) +
      ∑ side : Bool, lpNorm (actualReferenceFarScalar S b) 2
        (S.measure.restrict (actualReferenceEndTail S side)) := by
  let coeff := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
  have hc : MemLp coeff 2 S.measure := actualReference_coeff_memLp S b
  have he : (fun q => ‖coeff q‖) =
      actualReferenceNearScalar S b+actualReferenceFarScalar S b := by
    funext q
    change ‖coeff q‖ = (1-timeTailCutoff 0 (actualAttachedTime d q.val))*‖coeff q‖+
      timeTailCutoff 0 (actualAttachedTime d q.val)*‖coeff q‖
    ring
  calc
    _ = lpNorm (fun q => ‖coeff q‖) 2 S.measure :=
      congrArg ENNReal.toReal (eLpNorm_norm coeff hc.aestronglyMeasurable).symm
    _ = lpNorm (actualReferenceNearScalar S b+actualReferenceFarScalar S b) 2 S.measure :=
      congrArg (fun f : ASDGeometry.Complement S.completion → ℝ => lpNorm f 2 S.measure) he
    _ ≤ lpNorm (actualReferenceNearScalar S b) 2 S.measure+
        lpNorm (actualReferenceFarScalar S b) 2 S.measure :=
      lpNorm_add_le (actualReference_scalarParts_memLp S b).1 (by norm_num)
    _ ≤ _ := add_le_add (actualReference_near_norm_le_middle S b)
      (actualReference_far_norm_le_sum_ends S b)

include hS in
/-- Exact end measure and norm readout identify the SAME far part. -/
theorem actualReference_far_end_norm_eq_time (b : actualReferenceCore S)
    (z0 : Circle) (side : Bool) :
    lpNorm (actualReferenceFarScalar S b) 2
        (S.measure.restrict (actualReferenceEndTail S side)) =
      (eLpNorm (fun t : Completion.PositiveTime =>
        timeTailCutoff 0 t.val • actualCoreVariationHilbert S S.order b z0 side t) 2
        nativeEndTailTimeMeasure).toReal := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let g := actualReferenceFarScalar S b
  let f := actualCoreVariationReadout S S.order b z0 side
  let wf := fun p : NativeEndProduct K side => timeTailCutoff 0 p.2.val • f p
  let gp := fun p : NativeEndProduct K side => g (nativeProductEndPoint S.completion side p)
  have hg : MemLp g 2 S.measure := (actualReference_scalarParts_memLp S b).2
  have hgp : MemLp gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualWeakEnd_memLp S hS z0 side g 2 hg
  have hf : MemLp f 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualCoreVariationReadout_memLp_two S hS S.order b z0 side
  have hwm : AEStronglyMeasurable wf (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    ((timeTailCutoff_contDiff 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
  have hw : MemLp wf 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    apply hf.of_le hwm
    filter_upwards with p
    change ‖timeTailCutoff 0 p.2.val • f p‖ ≤ ‖f p‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (timeTailCutoff_bounds 0 p.2.val).1]
    exact (mul_le_mul_of_nonneg_right (timeTailCutoff_bounds 0 p.2.val).2
      (norm_nonneg _)).trans_eq (one_mul _)
  have he : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, ‖gp p‖ = ‖wf p‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one] with p hp
    change ‖actualReferenceFarScalar S b (nativeProductEndPoint S.completion side p)‖ =
      ‖timeTailCutoff 0 p.2.val • f p‖
    rw [Real.norm_of_nonneg (actualReferenceFarScalar_nonneg S b _),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (timeTailCutoff_bounds 0 p.2.val).1]
    change timeTailCutoff 0 (actualAttachedTime d
      (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)))*
        ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
          (nativeProductEndPoint S.completion side p)‖ =
      timeTailCutoff 0 p.2.val * ‖actualCoreVariationReadout S S.order b z0 side p‖
    rw [actualAttachedTime_openEnd_all,
      actualCoreVariationReadout_norm_eq S hS S.order b z0 side p hp]
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hmeasure : eLpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) =
      eLpNorm g 2 (S.measure.restrict (actualReferenceEndTail S side)) :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable.restrict hmp
  have hnorm := eLpNorm_congr_norm_ae (p := 2)
    hgp.aestronglyMeasurable hw.aestronglyMeasurable he
  have htime := productL2Slice_time_smul_eLpNorm_two _ _ hf
    (fun t : Completion.PositiveTime => timeTailCutoff 0 t.val) hw
  exact congrArg ENNReal.toReal (hmeasure.symm.trans (hnorm.trans htime.symm))

include hS in
/-- Global original zero-jet estimate with the SAME genuine D0 target and
the existing compact C4 restriction. All constants precede every Regular
profile, and D0 precedes every original core variation. -/
theorem exists_actualRegularUniformReferenceGlobalZeroJetL2 (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi),
            ∃ D0 : actualGraphSource S →L[ℝ] actualGraphTarget S,
              actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 ∧
              ∀ b : actualReferenceCore S,
                (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val)
                  2 S.measure).toReal ≤
                C*(‖D0 (actualBracketCoreElement S 1 S.order b)‖+
                  ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)
                    (actualBracketCoreElement S 1 S.order b)‖) := by
  classical
  obtain ⟨epsilon,B,hepsilon,hB,htail⟩ :=
    exists_actualRegularUniformReferenceGraphTailL2 S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hprofiles⟩ := htail delta hdelta
  let A : ℝ := ∑ side : Bool, (c side)⁻¹
  have hA : 0 ≤ A := Finset.sum_nonneg (fun side _ => inv_nonneg.mpr (hc side).le)
  refine ⟨1+(2+B)*A,by positivity,?_⟩
  intro phi hphi
  obtain ⟨D0,hD0,henergy⟩ := hprofiles phi hphi
  refine ⟨D0,hD0,?_⟩
  intro b
  let D : ℝ := ‖D0 (actualBracketCoreElement S 1 S.order b)‖
  let M : ℝ := lpNorm
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
    (S.measure.restrict (actualBracketInterior S 4))
  let F : Bool → ℝ := fun side => lpNorm (actualReferenceFarScalar S b) 2
    (S.measure.restrict (actualReferenceEndTail S side))
  have hD : 0 ≤ D := norm_nonneg _
  have hM : 0 ≤ M := lpNorm_nonneg
  have hside (side : Bool) : F side ≤ (2*D+B*M)/(c side) := by
    by_cases hnonempty : (actualReferenceEndTail S side).Nonempty
    · obtain ⟨q,p,hp,rfl⟩ := hnonempty
      let anchor : physicalEndOpen S.completion side :=
        ⟨nativeProductEndPoint S.completion side p,by
          change ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∈
            range (ASDGeometry.openEndMap (d := d) side)
          exact ⟨(p.1.val,p.2),rfl⟩⟩
      have h := henergy b side anchor
      have hn := actualReference_far_end_norm_eq_time S hS b z0 side
      have hcf : c side*F side ≤ 2*D+B*M := by
        change c side*lpNorm (actualReferenceFarScalar S b) 2
          (S.measure.restrict (actualReferenceEndTail S side)) ≤ _
        rw [hn]
        exact h
      apply (le_div_iff₀ (hc side)).mpr
      exact (mul_comm (F side) (c side)).trans_le hcf
    · have hempty : actualReferenceEndTail S side = ∅ := Set.not_nonempty_iff_eq_empty.mp hnonempty
      have hz : F side = 0 := by
        simp only [F,hempty,Measure.restrict_empty,lpNorm_measure_zero]
      rw [hz]
      exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) hD) (mul_nonneg hB hM))
        (hc side).le
  have hsum : (∑ side : Bool, F side) ≤ A*(2*D+B*M) := by
    calc
      _ ≤ ∑ side : Bool, (2*D+B*M)/(c side) := Finset.sum_le_sum (fun side _ => hside side)
      _ = (2*D+B*M)*A := by simp only [A,div_eq_mul_inv,Finset.mul_sum]
      _ = _ := mul_comm _ _
  have hcover := actualReference_global_zeroJet_cover_bound S b
  have hglobal : lpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2 S.measure ≤
      (1+(2+B)*A)*(D+M) := by
    exact (hcover.trans (add_le_add le_rfl hsum)).trans
      (global_zeroJet_arithmetic A B D M hA hB hD hM)
  rw [actualReference_middle_zeroJet_norm S b]
  exact hglobal

#print axioms actualReferenceEndTail_measurable
#print axioms actualReferenceFarScalar_nonneg
#print axioms actualReferenceNearScalar_nonneg
#print axioms actualReference_scalarParts_memLp
#print axioms actualReference_far_support_in_ends
#print axioms actualReference_far_norm_le_sum_ends
#print axioms actualReference_near_norm_le_middle
#print axioms actualReference_global_zeroJet_cover_bound
#print axioms actualReference_far_end_norm_eq_time
#print axioms exists_actualRegularUniformReferenceGlobalZeroJetL2
end KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroJetL2
end
