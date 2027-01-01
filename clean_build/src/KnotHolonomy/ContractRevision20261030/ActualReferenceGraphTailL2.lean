import KnotHolonomy.ContractRevision20261030.ActualOriginalTargetTimeL2Bound
import KnotHolonomy.ContractRevision20261030.ActualRegularUniformReferenceTailEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: pending elaboration and kernel verification.

The first reference tail estimate on the SAME original core now has the
norm of its SAME scalar plus self-dual whole-graph output on the right.
The near cutoff error is bounded by the physical L2 norm on the compact
ambient time sublevel C4, whose zero-jet restriction is already compact.

Epsilon and the cutoff constant precede delta and all Regular profiles;
the positive two-end constants depend on delta and precede every profile.
No assertion that the zero background solves the nonlinear equation is
used. This is the weakest needed zeroth-order tail estimate. An original
H^m global Peetre estimate and actual finite cokernel/index remain OPEN.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceGraphTailL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeProductEndSmoothOneForm
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceHilbert NativeConeHilbertSeparable ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualRegularWholeGraph
open ActualPhysicalJetRestriction ActualCompactSlabRellich
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRowBounds ActualOriginalCorePhysicalOutput
open ActualRegularUniformPhysicalTailEnergy ActualRegularUniformReferenceTailEnergy
open ActualOriginalTargetTimeL2Bound ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- C4 is the entire ambient compact middle, not the moving slab [4,5]. -/
theorem actualReference_middle_zeroJet_isCompact :
    IsCompactOperator
      (actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)) := by
  apply actualPhysicalJet_ambientCompact_isCompact S hS _
    (nativeAttachedTime_sublevel_isCompact d (4 : ℝ)) 1 S.order 0
  have horder := hS.order_admissible
  simp only [Fin.val_zero]
  omega

/-- The compact zero-jet restriction has exactly the displayed physical
L2 norm on this original core, with the original restricted measure. -/
theorem actualReference_middle_zeroJet_norm
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)
      (actualBracketCoreElement S 1 S.order b)‖ =
      (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
        (S.measure.restrict (actualBracketInterior S 4))).toReal := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hc : ((actualBracketCoreElement S 1 S.order b).val 0 :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val := by
    have h : ((actualBracketCoreElement S 1 S.order b).val 0 :
        ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel S.metricData.metric
          S.nativeAdjoint.val coefficientBasis (fun _ => 1) b.val.val 0 :=
      (b.val.property.2 (0 : Fin (S.order+1))).coeFn_toLp
    simpa only [Fin.val_zero,nativeWeightedJet_order_zero] using h
  rw [actualPhysicalJetRestrict_norm]
  rw [eLpNorm_congr_ae (hc.filter_mono ae_restrict_le)]

include hS in
/-- The actual derivative cutoff at R=0 is supported in the SAME compact
middle. No restriction of a completed jet is claimed to be a Sobolev jet. -/
theorem actualReference_nearCutoff_physical_middle_bound
    (B : ℝ) (hB : 0 ≤ B)
    (hderiv : ∀ t : ℝ, |deriv (timeTailCutoff 0) t| ≤ B)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) :
    (eLpNorm (fun t : Completion.PositiveTime =>
      deriv (timeTailCutoff 0) t.val • actualCoreVariationHilbert S S.order b z0 side t) 2
      nativeEndTailTimeMeasure).toReal ≤
      B * (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val) 2
        (S.measure.restrict (actualBracketInterior S 4))).toReal := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let coeff := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b.val.val
  let C := actualBracketInterior S 4
  let g := C.indicator (fun q => ‖coeff q‖)
  let gp := fun p : NativeEndProduct K side => g (nativeProductEndPoint S.completion side p)
  let f := actualCoreVariationReadout S S.order b z0 side
  let wf := fun p : NativeEndProduct K side => deriv (timeTailCutoff 0) p.2.val • f p
  have hC : MeasurableSet C := actualBracketInterior_measurable S 4
  have hc : MemLp coeff 2 S.measure := by
    have h := b.val.property.2 (0 : Fin (S.order+1))
    simpa only [Fin.val_zero,nativeWeightedJet_order_zero] using h
  have hg : MemLp g 2 S.measure := hc.norm.indicator hC
  have hgp : MemLp gp 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualWeakEnd_memLp S hS z0 side g 2 hg
  have hf : MemLp f 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    actualCoreVariationReadout_memLp_two S hS S.order b z0 side
  have hm : AEStronglyMeasurable wf (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    (((timeTailCutoff_contDiff 0).continuous_deriv (by simp)).comp
      (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
  have hdom : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖wf p‖ ≤ (B • gp) p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one] with p ht
    have hnonneg : 0 ≤ gp p := by
      exact indicator_nonneg (fun q _ => norm_nonneg (coeff q)) _
    by_cases hp : p.2.val ≤ 4
    · have hq : nativeProductEndPoint S.completion side p ∈ C := by
        change actualAttachedTime d (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)) ≤ (4 : ℝ)
        rw [actualAttachedTime_openEnd_all]
        exact hp
      change ‖deriv (timeTailCutoff 0) p.2.val • f p‖ ≤ B*g _
      rw [norm_smul,Real.norm_eq_abs]
      change _ ≤ B*C.indicator (fun q => ‖coeff q‖) _
      rw [indicator_of_mem hq]
      rw [actualCoreVariationReadout_norm_eq S hS S.order b z0 side p ht]
      exact mul_le_mul_of_nonneg_right (hderiv p.2.val) (norm_nonneg _)
    · have hz : deriv (timeTailCutoff 0) p.2.val = 0 :=
        timeTailCutoff_deriv_zero_high 0 p.2.val (by simpa using (le_of_lt (lt_of_not_ge hp)))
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
  have hmiddle : lpNorm g 2 S.measure = (eLpNorm coeff 2 (S.measure.restrict C)).toReal := by
    change (eLpNorm (C.indicator (fun q => ‖coeff q‖)) 2 S.measure).toReal = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hC,
      eLpNorm_norm coeff (hc.restrict C).aestronglyMeasurable]
  change (eLpNorm (fun t : Completion.PositiveTime => deriv (timeTailCutoff 0) t.val •
    productL2Slice _ f t) 2 nativeEndTailTimeMeasure).toReal ≤ _
  rw [productL2Slice_time_smul_eLpNorm_two _ _ hf
    (fun t : Completion.PositiveTime => deriv (timeTailCutoff 0) t.val) hw]
  exact hproduct.trans (by simpa only [hmiddle] using mul_le_mul_of_nonneg_left hend hB)

include hS in
/-- The original-order core, the SAME genuine D0 output, and only a
compact-middle physical L2 remainder. The profile-independent epsilon is
selected once, before every delta and admitted Regular profile. -/
theorem exists_actualRegularUniformReferenceGraphTailL2 (z0 : Circle) :
    ∃ epsilon B : ℝ, 0 < epsilon ∧ 0 ≤ B ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi),
            ∃ D0 : actualGraphSource S →L[ℝ] actualGraphTarget S,
              actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 ∧
              ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
                  S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                  S.reference S.nativeAdjoint S.order)
                (side : Bool) (anchor : physicalEndOpen S.completion side),
                c side * (eLpNorm (fun t : Completion.PositiveTime =>
                  timeTailCutoff 0 t.val • actualCoreVariationHilbert S S.order b z0 side t)
                  2 nativeEndTailTimeMeasure).toReal ≤
                2*‖D0 (actualBracketCoreElement S 1 S.order b)‖ +
                  B*(eLpNorm (nativeTensorCoefficient S.bundle S.adjoint
                    S.metricData.metric b.val.val) 2
                    (S.measure.restrict (actualBracketInterior S 4))).toReal := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨epsilon,hepsilon,htail⟩ := exists_actualRegularUniformReferenceTailEnergy S hS z0
  obtain ⟨B,hB,hderiv,hcompact⟩ := exists_timeTailCutoff_deriv_bounds
  refine ⟨epsilon,B,hepsilon,hB,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,henergy⟩ := htail delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi
  let P := withWeight S delta phi
  have hP : P.GeometryConditions := actualGeometryConditions_withWeight S hS delta phi
  have hzero : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      P.bundle P.adjoint P.atlas P.metricData.metric P.measure
      P.reference P.nativeAdjoint P.order
      (0 : OriginalTensorSobolevModule P 1 (P.order-1)) (fun _ => 0) :=
    revisedPhysicalRealization_zero P.bundle P.atlas P.adjoint P.metricData.metric
      P.measure P.reference.val.val P.nativeAdjoint 1 (P.order-1) (fun _ => 1)
  obtain ⟨C0,C1,hC0,hC1,hwhole⟩ := actualRegular_wholeGraph_realizes P hP hphi
  obtain ⟨D0,hD0,hD0bound⟩ := hwhole
    (0 : OriginalTensorSobolevModule P 1 (P.order-1)) (fun _ => 0) hzero
  refine ⟨D0,hD0,?_⟩
  intro b side anchor
  have hout := actualReference_graph_timeOutput_bound P hP hphi D0 hD0 b z0 side
  let output := actualOriginalCorePhysicalOutputHilbert P b (fun _ => 0) z0 side
  have hcut : MemLp (fun t : Completion.PositiveTime => timeTailCutoff 0 t.val • output t)
      2 nativeEndTailTimeMeasure :=
    positiveTime_memLp_scalar_mul output hout.1 (timeTailCutoff 0)
      (timeTailCutoff_contDiff 0).continuous 1 zero_le_one (fun t => by
        rw [abs_of_nonneg (timeTailCutoff_bounds 0 t).1]
        exact (timeTailCutoff_bounds 0 t).2)
  have hcutnorm : (eLpNorm (fun t : Completion.PositiveTime =>
      timeTailCutoff 0 t.val • output t) 2 nativeEndTailTimeMeasure).toReal ≤
      (eLpNorm output 2 nativeEndTailTimeMeasure).toReal := by
    apply ENNReal.toReal_mono hout.1.eLpNorm_ne_top
    apply eLpNorm_mono_ae hcut.aestronglyMeasurable
    filter_upwards with t
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (timeTailCutoff_bounds 0 t.val).1]
    exact (mul_le_mul_of_nonneg_right (timeTailCutoff_bounds 0 t.val).2
      (norm_nonneg (output t))).trans_eq (one_mul _)
  exact (henergy phi hphi b side anchor 0).trans (add_le_add (hcutnorm.trans hout.2)
    (actualReference_nearCutoff_physical_middle_bound S hS B hB (hderiv 0) b z0 side))

#print axioms actualReference_middle_zeroJet_isCompact
#print axioms actualReference_middle_zeroJet_norm
#print axioms actualReference_nearCutoff_physical_middle_bound
#print axioms exists_actualRegularUniformReferenceGraphTailL2
end KnotHolonomy.ContractRevision20261030.ActualReferenceGraphTailL2
end
