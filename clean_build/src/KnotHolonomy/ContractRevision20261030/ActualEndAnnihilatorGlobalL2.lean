import KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorCollarEstimate
import KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroJetL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original complement is covered by C4 and the portions of its two
literal ends outside C4.  Each of the SAME two genuine target L2
components is bounded on those end portions by the SAME cutoff end
readout.  Only triangle inequalities for WithLp 2 are used globally.

The positive C(delta) is 1 + 2*B*sum_side (c(side))^(-1), and is selected
before every admitted Regular profile, reference realization and target
annihilator.  Empty end portions have zero restricted norm; a nonempty
portion supplies its own original physical-end anchor internally.

No higher regularity, whole adjoint-domain identification, compactness,
finite cokernel, Fredholmness or numerical index conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorGlobalL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm PositiveWeightSupply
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
open ActualOriginalTargetTimeL2Bound ActualReferenceGlobalZeroJetL2
open ActualEndAnnihilatorCollarEstimate TimeTailCutoffGeometry FiniteBandLpBounds

private theorem pair_norm_le_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖+‖b‖ := by
  have h : WithLp.toLp 2 (a,b) =
      WithLp.toLp 2 (a,(0 : B)) + WithLp.toLp 2 ((0 : A),b) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [h]
  exact (norm_add_le _ _).trans_eq
    (by rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd])

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The same scalar and ordered-two C4 observations as in the PASS
collar estimate, with only the sum of their individual norms. -/
def actualAuxiliaryTargetC4SumNorm (y : actualAuxiliaryTarget S) : ℝ :=
  ‖actualPhysicalJetRestrict S 0 0 0 (actualBracketInterior S 4)
    (actualLowerTargetScalarH0Map S y)‖ +
  ‖actualPhysicalJetRestrict S 2 0 0 (actualBracketInterior S 4)
    (actualLowerTargetTwoH0Map S y)‖

private def actualAnnihilatorFarEnd (side : Bool) :
    Set (ASDGeometry.Complement S.completion) :=
  actualReferenceEndTail S side \ actualBracketInterior S 4

/-- The only global cover used below: C4 and the two original tail
portions outside C4.  The field itself only needs its existing L2 norm. -/
private theorem actualTarget_three_set_cover
    {E : Type*} [NormedAddCommGroup E]
    (f : ASDGeometry.Complement S.completion → E) (hf : MemLp f 2 S.measure) :
    lpNorm f 2 S.measure ≤
      lpNorm f 2 (S.measure.restrict (actualBracketInterior S 4)) +
      ∑ side : Bool, lpNorm f 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) := by
  classical
  let W : Option Bool → Set (ASDGeometry.Complement S.completion)
    | none => actualBracketInterior S 4
    | some side => actualAnnihilatorFarEnd S side
  let J : Finset (Option Bool) := insert none (Finset.univ.image Option.some)
  have hW (i : Option Bool) : MeasurableSet (W i) := by
    cases i with
    | none => exact actualBracketInterior_measurable S 4
    | some side =>
        exact (actualReferenceEndTail_measurable S side).diff
          (actualBracketInterior_measurable S 4)
  have hcover : ∀ q ∈ (Set.univ : Set (ASDGeometry.Complement S.completion)),
      ∃ i ∈ J, q ∈ W i := by
    intro q _
    by_cases hq : q ∈ actualBracketInterior S 4
    · exact ⟨none,Finset.mem_insert_self _ _,hq⟩
    · rcases nativeComplement_middle_or_exact_tail S.completion q with hnear |
        ⟨side,p,ht,hp,he⟩
      · exfalso
        apply hq
        change actualAttachedTime d q.val ≤ (4 : ℝ)
        linarith
      · let pp : NativeEndProduct K side :=
          (⟨p.1,(nativeOpenEnd_offAxis_iff S.completion side p).mp hp⟩,p.2)
        have htail : q ∈ actualReferenceEndTail S side := by
          refine ⟨pp,ht,?_⟩
          exact Subtype.ext (congrArg Subtype.val he.symm)
        refine ⟨some side,Finset.mem_insert_of_mem ?_,htail,hq⟩
        exact Finset.mem_image.mpr ⟨side,Finset.mem_univ _,rfl⟩
  have hb := lpNorm_restrict_le_sum S.measure f hf Set.univ MeasurableSet.univ
    W J (fun i _ => hW i) hcover
  have hnone : (none : Option Bool) ∉ Finset.univ.image Option.some := by simp
  have hsum : (∑ i ∈ J, lpNorm f 2 (S.measure.restrict (W i))) =
      lpNorm f 2 (S.measure.restrict (actualBracketInterior S 4)) +
      ∑ side : Bool, lpNorm f 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) := by
    dsimp only [J]
    rw [Finset.sum_insert hnone,Finset.sum_image (by
      intro a _ b _ hab
      exact Option.some.inj hab)]
  simpa only [Measure.restrict_univ,hsum] using hb

include hS in
/-- Only the needed component-norm direction of the already established
same-target end norm-square identity.  The actual final caller supplies
the AE inequality for each of its two original components. -/
private theorem actualTarget_far_component_bound
    {E : Type*} [NormedAddCommGroup E]
    (f : ASDGeometry.Complement S.completion → E) (hf : MemLp f 2 S.measure)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S)
    (hpoint : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖f (nativeProductEndPoint S.completion side p)‖ ≤
        ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖) :
    lpNorm f 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) ≤
      (eLpNorm (fun t : Completion.PositiveTime =>
        timeTailCutoff 0 t.val • actualAuxiliaryTargetEndTime S z0 side anchor y t)
        2 nativeEndTailTimeMeasure).toReal := by
  classical
  letI := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let C := actualBracketInterior S 4
  let T := actualReferenceEndTail S side
  let g := Cᶜ.indicator f
  let gp := fun p : NativeEndProduct K side => g (nativeProductEndPoint S.completion side p)
  let F := actualAuxiliaryTargetEndReadout S z0 side anchor y
  let wF := fun p : NativeEndProduct K side => timeTailCutoff 0 p.2.val • F p
  have hC : MeasurableSet C := actualBracketInterior_measurable S 4
  have hg : MemLp g 2 S.measure := hf.indicator hC.compl
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hgp : MemLp gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    (hg.restrict T).comp_measurePreserving hmp
  have hF : MemLp F 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualAuxiliaryTargetEndReadout_memLp S hS hS.metric.1 z0 side anchor y
  have hwF : MemLp wF 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    apply hF.of_le
      (((timeTailCutoff_contDiff 0).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable.smul
          hF.aestronglyMeasurable)
    filter_upwards with p
    change ‖timeTailCutoff 0 p.2.val • F p‖ ≤ ‖F p‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (timeTailCutoff_bounds 0 _).1]
    exact (mul_le_mul_of_nonneg_right (timeTailCutoff_bounds 0 _).2
      (norm_nonneg _)).trans_eq (one_mul _)
  have hdom : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖gp p‖ ≤ ‖wF p‖ := by
    filter_upwards [hpoint] with p hp
    by_cases hq : nativeProductEndPoint S.completion side p ∈ C
    · change ‖Cᶜ.indicator f (nativeProductEndPoint S.completion side p)‖ ≤ ‖wF p‖
      rw [indicator_of_notMem (by simpa only [Set.mem_compl_iff,not_not] using hq),norm_zero]
      exact norm_nonneg _
    · have ht : 4 < p.2.val := by
        have ht : 4 < actualAttachedTime d (nativeProductEndPoint S.completion side p).val :=
          lt_of_not_ge hq
        change 4 < actualAttachedTime d
          (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)) at ht
        rwa [actualAttachedTime_openEnd_all] at ht
      have hcut : timeTailCutoff 0 p.2.val = 1 :=
        timeTailCutoff_eq_one 0 _ (by norm_num; linarith)
      change ‖Cᶜ.indicator f (nativeProductEndPoint S.completion side p)‖ ≤
        ‖timeTailCutoff 0 p.2.val • F p‖
      rw [indicator_of_mem hq,hcut,one_smul]
      exact hp
  have hphysical : eLpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) =
      eLpNorm f 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) := by
    calc
      _ = eLpNorm g 2 (S.measure.restrict T) :=
        eLpNorm_comp_measurePreserving hg.aestronglyMeasurable.restrict hmp
      _ = eLpNorm f 2 ((S.measure.restrict T).restrict Cᶜ) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hC.compl
      _ = _ := by
        rw [Measure.restrict_restrict hC.compl]
        have hset : Cᶜ ∩ T = actualAnnihilatorFarEnd S side := by
          ext q
          simp only [C,T,actualAnnihilatorFarEnd,Set.mem_inter_iff,Set.mem_compl_iff,
            Set.mem_diff,and_comm]
        rw [hset]
  have htime := productL2Slice_time_smul_eLpNorm_two _ _ hF
    (fun t : Completion.PositiveTime => timeTailCutoff 0 t.val) hwF
  calc
    _ = (eLpNorm gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side)).toReal :=
      congrArg ENNReal.toReal hphysical.symm
    _ ≤ (eLpNorm wF 2 (nativeProductEndTailMeasure K (nu : ℝ) side)).toReal :=
      ENNReal.toReal_mono hwF.eLpNorm_ne_top
        (eLpNorm_mono_ae hgp.aestronglyMeasurable hdom)
    _ = _ := congrArg ENNReal.toReal htime.symm

include hS in
/-- The full norm of the original genuine zero-jet target closure is
controlled by the same two C4 observations. Epsilon precedes delta and all Regular profiles;
C(delta) precedes phi, D0 and every annihilator y. -/
theorem exists_actualEndAnnihilatorGlobalL2 (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ Cdelta : ℝ, 0 < Cdelta ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
            ∀ (y : actualAuxiliaryTarget S),
              actualReferenceCoreOutputAnnihilator (withWeight S delta phi) D0 y →
                ‖y‖ ≤ Cdelta * actualAuxiliaryTargetC4SumNorm S y := by
  classical
  obtain ⟨epsilon,B,hepsilon,hB,hwindow⟩ := exists_actualEndAnnihilatorCollarEstimate S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hprofiles⟩ := hwindow delta hdelta
  let A : ℝ := ∑ side : Bool, (c side)⁻¹
  have hA : 0 ≤ A := Finset.sum_nonneg (fun side _ => inv_nonneg.mpr (hc side).le)
  refine ⟨1+2*B*A,by positivity,?_⟩
  intro phi hphi D0 hD0 y hy
  let M := actualAuxiliaryTargetC4SumNorm S y
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hM4 : actualAuxiliaryTargetC4Norm S y ≤ M := pair_norm_le_sum _ _
  let y0 : ASDGeometry.Complement S.completion → ActualEndCoefficient 0 := y.val.ofLp.1
  let y2 : ASDGeometry.Complement S.completion → ActualEndCoefficient 2 := y.val.ofLp.2
  have hy0 : MemLp y0 2 S.measure := Lp.memLp y.val.ofLp.1
  have hy2 : MemLp y2 2 S.measure := Lp.memLp y.val.ofLp.2
  have hside (side : Bool) :
      lpNorm y0 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) ≤ B*M/(c side) ∧
      lpNorm y2 2 (S.measure.restrict (actualAnnihilatorFarEnd S side)) ≤ B*M/(c side) := by
    by_cases hnonempty : (actualAnnihilatorFarEnd S side).Nonempty
    · obtain ⟨q,hq⟩ := hnonempty
      obtain ⟨p,hp,hpq⟩ := hq.1
      let anchor : physicalEndOpen S.completion side :=
        ⟨nativeProductEndPoint S.completion side p,by
          change ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∈
            range (ASDGeometry.openEndMap (d := d) side)
          exact ⟨(p.1.val,p.2),rfl⟩⟩
      have ht := hprofiles phi hphi D0 hD0 y hy side anchor
      have htail : (eLpNorm (fun t : Completion.PositiveTime =>
          timeTailCutoff 0 t.val • actualAuxiliaryTargetEndTime S z0 side anchor y t)
          2 nativeEndTailTimeMeasure).toReal ≤ B*M/(c side) := by
        apply (le_div_iff₀ (hc side)).mpr
        calc
          _ = c side * (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff 0 t.val • actualAuxiliaryTargetEndTime S z0 side anchor y t)
              2 nativeEndTailTimeMeasure).toReal := mul_comm _ _
          _ ≤ B*actualAuxiliaryTargetC4Norm S y := ht
          _ ≤ B*M := mul_le_mul_of_nonneg_left hM4 hB
      have hpoint : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
          ‖y0 (nativeProductEndPoint S.completion side p)‖ ≤
            ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖ ∧
          ‖y2 (nativeProductEndPoint S.completion side p)‖ ≤
            ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖ := by
        filter_upwards [actualAuxiliaryTargetEndReadout_norm_sq_ae S hS z0 side anchor y]
          with p hp
        have h0 := norm_nonneg (y0 (nativeProductEndPoint S.completion side p))
        have h2 := norm_nonneg (y2 (nativeProductEndPoint S.completion side p))
        have hF := norm_nonneg (actualAuxiliaryTargetEndReadout S z0 side anchor y p)
        change ‖actualAuxiliaryTargetEndReadout S z0 side anchor y p‖^2 =
          ‖y0 (nativeProductEndPoint S.completion side p)‖^2 +
          ‖y2 (nativeProductEndPoint S.completion side p)‖^2 at hp
        constructor <;> nlinarith [sq_nonneg ‖y0 (nativeProductEndPoint S.completion side p)‖,
          sq_nonneg ‖y2 (nativeProductEndPoint S.completion side p)‖]
      exact ⟨(actualTarget_far_component_bound S hS y0 hy0 z0 side anchor y
          (hpoint.mono (fun p hp => hp.1))).trans htail,
        (actualTarget_far_component_bound S hS y2 hy2 z0 side anchor y
          (hpoint.mono (fun p hp => hp.2))).trans htail⟩
    · have hempty : actualAnnihilatorFarEnd S side = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hnonempty
      have hnonneg : 0 ≤ B*M/(c side) :=
        div_nonneg (mul_nonneg hB hM) (hc side).le
      simpa only [hempty,Measure.restrict_empty,lpNorm_measure_zero] using
        And.intro hnonneg hnonneg
  have hsum0 : (∑ side : Bool,
      lpNorm y0 2 (S.measure.restrict (actualAnnihilatorFarEnd S side))) ≤ B*M*A := by
    calc
      _ ≤ ∑ side : Bool, B*M/(c side) := Finset.sum_le_sum (fun side _ => (hside side).1)
      _ = _ := by simp only [A,div_eq_mul_inv,Finset.mul_sum]
  have hsum2 : (∑ side : Bool,
      lpNorm y2 2 (S.measure.restrict (actualAnnihilatorFarEnd S side))) ≤ B*M*A := by
    calc
      _ ≤ ∑ side : Bool, B*M/(c side) := Finset.sum_le_sum (fun side _ => (hside side).2)
      _ = _ := by simp only [A,div_eq_mul_inv,Finset.mul_sum]
  have hcover0 := actualTarget_three_set_cover S y0 hy0
  have hcover2 := actualTarget_three_set_cover S y2 hy2
  have hnorm0 : lpNorm y0 2 S.measure = ‖y.val.ofLp.1‖ := (Lp.norm_def _).symm
  have hnorm2 : lpNorm y2 2 S.measure = ‖y.val.ofLp.2‖ := (Lp.norm_def _).symm
  rw [hnorm0] at hcover0
  rw [hnorm2] at hcover2
  have hmid0 : lpNorm y0 2 (S.measure.restrict (actualBracketInterior S 4)) =
      ‖actualPhysicalJetRestrict S 0 0 0 (actualBracketInterior S 4)
        (actualLowerTargetScalarH0Map S y)‖ := by
    rw [actualPhysicalJetRestrict_norm,(actualLowerTargetH0Map_zeroJets S y).1]
    rfl
  have hmid2 : lpNorm y2 2 (S.measure.restrict (actualBracketInterior S 4)) =
      ‖actualPhysicalJetRestrict S 2 0 0 (actualBracketInterior S 4)
        (actualLowerTargetTwoH0Map S y)‖ := by
    rw [actualPhysicalJetRestrict_norm,(actualLowerTargetH0Map_zeroJets S y).2]
    rfl
  have hmiddles : lpNorm y0 2 (S.measure.restrict (actualBracketInterior S 4)) +
      lpNorm y2 2 (S.measure.restrict (actualBracketInterior S 4)) = M := by
    rw [hmid0,hmid2]
    rfl
  have htarget : ‖y‖ ≤ ‖y.val.ofLp.1‖+‖y.val.ofLp.2‖ :=
    pair_norm_le_sum y.val.ofLp.1 y.val.ofLp.2
  calc
    ‖y‖ ≤ ‖y.val.ofLp.1‖+‖y.val.ofLp.2‖ := htarget
    _ ≤ (lpNorm y0 2 (S.measure.restrict (actualBracketInterior S 4)) +
          ∑ side : Bool, lpNorm y0 2 (S.measure.restrict (actualAnnihilatorFarEnd S side))) +
        (lpNorm y2 2 (S.measure.restrict (actualBracketInterior S 4)) +
          ∑ side : Bool, lpNorm y2 2 (S.measure.restrict (actualAnnihilatorFarEnd S side))) :=
      add_le_add hcover0 hcover2
    _ ≤ (lpNorm y0 2 (S.measure.restrict (actualBracketInterior S 4)) + B*M*A) +
        (lpNorm y2 2 (S.measure.restrict (actualBracketInterior S 4)) + B*M*A) :=
      add_le_add (add_le_add le_rfl hsum0) (add_le_add le_rfl hsum2)
    _ = (lpNorm y0 2 (S.measure.restrict (actualBracketInterior S 4)) +
        lpNorm y2 2 (S.measure.restrict (actualBracketInterior S 4))) + 2*(B*M*A) := by ring
    _ = M+2*(B*M*A) := by rw [hmiddles]
    _ = (1+2*B*A)*M := by ring

#print axioms actualAuxiliaryTargetC4SumNorm
#print axioms exists_actualEndAnnihilatorGlobalL2
end KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorGlobalL2
end
