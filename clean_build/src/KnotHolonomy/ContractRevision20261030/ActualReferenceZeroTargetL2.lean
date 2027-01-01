import KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroJetL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The SAME genuine scalar/self-dual output controls its original end
time-L2 norm by the norm of its literal two zero jets. No positive-order
target norm or full covariant derivative is used in this bound. This is
the precise target norm needed by the auxiliary original-core H1-to-L2
map. The existing PASS whole-target estimates remain unchanged.

The final original tail estimate holds for every realization of the
same background-zero graph. Epsilon, B, and c(delta) still precede every
admitted Regular profile. No Solution-zero hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceZeroTargetL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualWeakEndProductEnergy ActualWeakEndBandTime
open ProductL2SliceHilbert ProductL2SliceNorm NativeConeHilbertSeparable
open ActualRegularWholeGraph
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRows ActualOriginalCorePhysicalOutput ActualRegularBackgroundDifference
open ActualBackgroundBracketInterior ActualOriginalTargetTimeL2Bound
open ActualRegularUniformPhysicalTailEnergy ActualRegularUniformReferenceTailEnergy
open ActualReferenceGraphTailL2 TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The literal scalar/rank-two zero-jet pair of the SAME genuine
target. Definitionally this is the norm of actualTargetZeroJetReadout. -/
def actualReferenceTargetZeroJetNorm (y : actualGraphTarget S) : ℝ :=
  ‖WithLp.toLp 2 (y.val.ofLp.1 0,y.val.ofLp.2 0)‖

include hS in
theorem originalPhysical_end_coefficient_lpNorm_le_zeroJet (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T)
    (z0 : Circle) (side : Bool) :
    lpNorm (fun p : NativeEndProduct K side =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
        (nativeProductEndPoint S.completion side p)‖) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ ‖v.val 0‖ := by
  have hf := originalPhysical_coefficient_memLp_two S r k v T hT
  have ha : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T =ᵐ[S.measure]
      (v.val 0 : ASDGeometry.Complement S.completion → _) := by
    filter_upwards [hT] with q hq
    simpa only [nativeTensorCoefficient,zeroJet,one_smul] using hq
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have hle : eLpNorm (fun p : NativeEndProduct K side =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
        (nativeProductEndPoint S.completion side p)‖) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤
      eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure := by
    calc
      _ = eLpNorm (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint
          S.metricData.metric T q‖) 2
          (S.measure.restrict (nativeProductEndPoint S.completion side ''
            nativeProductEndTail K side)) :=
        eLpNorm_comp_measurePreserving hf.norm.aestronglyMeasurable.restrict hmp
      _ ≤ eLpNorm (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint
          S.metricData.metric T q‖) 2 S.measure :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := eLpNorm_norm _ hf.aestronglyMeasurable
  calc
    _ ≤ (eLpNorm (nativeTensorCoefficient S.bundle S.adjoint
        S.metricData.metric T) 2 S.measure).toReal :=
      ENNReal.toReal_mono hf.eLpNorm_ne_top hle
    _ = ‖v.val 0‖ := by rw [eLpNorm_congr_ae ha,← Lp.norm_def]

include hS in
theorem actualTargetReadout_product_lpNorm_le_zeroJet (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 2) (hy : actualTargetReadout S y T)
    (z0 : Circle) (side : Bool) :
    lpNorm (actualEndTensorPhysicalRows S T z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤
      2*actualReferenceTargetZeroJetNorm S y := by
  obtain ⟨v0,v2,hdec,h0,h2⟩ := hy
  let g0 := fun p : NativeEndProduct K side =>
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) (nativeProductEndPoint S.completion side p)‖
  let g2 := fun p : NativeEndProduct K side =>
    ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)
      (nativeProductEndPoint S.completion side p)‖
  have hg0 := actualWeakEnd_memLp S hS z0 side _ 2
    (originalPhysical_coefficient_memLp_two S 0 (S.order-1) v0 _ h0).norm
  have hg2 := actualWeakEnd_memLp S hS z0 side _ 2
    (originalPhysical_coefficient_memLp_two S 2 (S.order-1) v2 _ h2).norm
  have hrows := actualTargetReadout_rows_memLp_two S hS y T ⟨v0,v2,hdec,h0,h2⟩ z0 side
  have hpoint : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      ‖actualEndTensorPhysicalRows S T z0 side p‖ ≤ (g0+g2) p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one] with p hp
    exact actualTargetRows_norm_le S hS T z0 side p hp
  have hnorm : actualReferenceTargetZeroJetNorm S y =
      ‖WithLp.toLp 2 (v0.val 0,v2.val 0)‖ := by
    unfold actualReferenceTargetZeroJetNorm
    rw [hdec]
  have h0y : ‖v0.val 0‖ ≤ actualReferenceTargetZeroJetNorm S y := by
    rw [hnorm]
    exact WithLp.norm_fst_le _ (WithLp.toLp 2 (v0.val 0,v2.val 0))
  have h2y : ‖v2.val 0‖ ≤ actualReferenceTargetZeroJetNorm S y := by
    rw [hnorm]
    exact WithLp.norm_snd_le _ (WithLp.toLp 2 (v0.val 0,v2.val 0))
  calc
    _ ≤ lpNorm (g0+g2) 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
      ENNReal.toReal_mono (hg0.add hg2).eLpNorm_ne_top
        (eLpNorm_mono_ae_real hrows.aestronglyMeasurable hpoint)
    _ ≤ lpNorm g0 2 (nativeProductEndTailMeasure K (nu : ℝ) side) +
        lpNorm g2 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
      lpNorm_add_le hg0 (by norm_num)
    _ ≤ ‖v0.val 0‖+‖v2.val 0‖ := add_le_add
      (originalPhysical_end_coefficient_lpNorm_le_zeroJet S hS 0 (S.order-1) v0 _ h0 z0 side)
      (originalPhysical_end_coefficient_lpNorm_le_zeroJet S hS 2 (S.order-1) v2 _ h2 z0 side)
    _ ≤ 2*actualReferenceTargetZeroJetNorm S y := by linarith only [h0y,h2y]

include hS in
theorem actualTargetReadout_time_memLp_zeroJet_bound (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 2) (hy : actualTargetReadout S y T)
    (z0 : Circle) (side : Bool) :
    let output := productL2Slice
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
      (actualEndTensorPhysicalRows S T z0 side)
    MemLp output 2 nativeEndTailTimeMeasure ∧
      (eLpNorm output 2 nativeEndTailTimeMeasure).toReal ≤
        2*actualReferenceTargetZeroJetNorm S y := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hf := actualTargetReadout_rows_memLp_two S hS y T hy z0 side
  refine ⟨productL2Slice_memLp_two _ hf,?_⟩
  rw [productL2Slice_eLpNorm_two _ _ hf]
  exact actualTargetReadout_product_lpNorm_le_zeroJet S hS y T hy z0 side

include hS in
theorem actualReference_graph_timeOutput_zeroJet_bound
    {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta S.weight)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) :
    MemLp (actualOriginalCorePhysicalOutputHilbert S b (fun _ => 0) z0 side) 2
      nativeEndTailTimeMeasure ∧
    (eLpNorm (actualOriginalCorePhysicalOutputHilbert S b (fun _ => 0) z0 side) 2
      nativeEndTailTimeMeasure).toReal ≤
      2*actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order
      (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0) :=
    revisedPhysicalRealization_zero S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1) (fun _ => 1)
  obtain ⟨C0,C1,hC0,hC1,hfirst⟩ := actualConjugatedFirstTensor_boundedMap S hS hphi
  obtain ⟨Lfirst,hphysical,hnorm⟩ := hfirst
    (0 : OriginalTensorSobolevModule S 1 (S.order-1)) (fun _ => 0) hzero
  obtain ⟨C,hC,hread⟩ := actualTargetReadout_exists_bound S hS
  obtain ⟨y,hy,hybound⟩ := hread
    (Lfirst (actualBracketCoreElement S 1 S.order b)) _ (hphysical b).1
  have hcore := actualTargetReadout_nativeCoreGraph S hphi (fun _ => 0) b y hy
  have hvalue := actualGraphRealizes_core_value S (fun _ => 0) D0 hD0 b y hcore
  have h := actualTargetReadout_time_memLp_zeroJet_bound S hS y _ hy z0 side
  simpa only [actualOriginalCorePhysicalOutputHilbert,actualOriginalCorePhysicalRows,
    hvalue] using h

include hS in
/-- The same small-weight tail, now with the exact target zero-jet norm.
Every actual D0 is allowed after the same profile-independent constants. -/
theorem exists_actualRegularUniformReferenceZeroTargetTailL2 (z0 : Circle) :
    ∃ epsilon B : ℝ, 0 < epsilon ∧ 0 ≤ B ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
              ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
                  S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                  S.reference S.nativeAdjoint S.order)
                (side : Bool) (anchor : physicalEndOpen S.completion side),
                c side * (eLpNorm (fun t : Completion.PositiveTime =>
                  timeTailCutoff 0 t.val • actualCoreVariationHilbert S S.order b z0 side t)
                  2 nativeEndTailTimeMeasure).toReal ≤
                2*actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b)) +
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
  intro phi hphi D0 hD0
  let P := withWeight S delta phi
  have hP : P.GeometryConditions := actualGeometryConditions_withWeight S hS delta phi
  intro b side anchor
  have hout := actualReference_graph_timeOutput_zeroJet_bound P hP hphi D0 hD0 b z0 side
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

#print axioms originalPhysical_end_coefficient_lpNorm_le_zeroJet
#print axioms actualTargetReadout_product_lpNorm_le_zeroJet
#print axioms actualTargetReadout_time_memLp_zeroJet_bound
#print axioms actualReference_graph_timeOutput_zeroJet_bound
#print axioms exists_actualRegularUniformReferenceZeroTargetTailL2
end KnotHolonomy.ContractRevision20261030.ActualReferenceZeroTargetL2
end
