import KnotHolonomy.ContractRevision20261030.ActualOriginalCorePhysicalOutput
import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: pending elaboration and kernel verification.

The SAME original scalar plus self-dual target supplies its end time-L2
readout directly. Its original zero jets and the actual end measure are
used; no estimate by the full covariant derivative is substituted. The
constant two is sufficient and is independent of the Regular profile.

The last theorem identifies the readout with the actual whole-graph
output on the original InputCore at background zero. It does not require
zero to be a nonlinear Solution. This module does not assert an H^m
coercive estimate, physical cokernel identification, Fredholmness or index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualOriginalTargetTimeL2Bound
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeProductEndTangentBasis
open NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261029
open ActualEndSignedL2Readback ActualSelfDualTarget ActualEndTensorReadout
open ActualEndTensorCoreLimit ActualWeakEndProductEnergy ActualWeakEndBandTime
open ProductL2SliceHilbert ProductL2SliceNorm ProductL2SliceConvergence
open NativeConeHilbertSeparable
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRows ActualOriginalCorePhysicalOutput
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior

section SameProduct
variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
  [TopologicalSpace.SeparableSpace (Lp V 2 mu)]

/-- The same Bochner L2 slice, with its original product measure. -/
theorem productL2Slice_eLpNorm_two {f : X × T → V}
    (hf : MemLp f 2 (mu.prod eta)) :
    eLpNorm (productL2Slice mu f) 2 eta = eLpNorm f 2 (mu.prod eta) := by
  have hm := productL2Slice_aestronglyMeasurable mu eta hf
  have he : (fun t => ‖productL2Slice mu f t‖) =ᵐ[eta]
      productSliceL2Norm mu f := by
    filter_upwards [productL2Slice_norm_ae mu eta hf,
      productSliceL2Norm_eq_lpNorm_ae mu eta hf] with t ht hs
    exact ht.trans hs.symm
  calc
    _ = eLpNorm (fun t => ‖productL2Slice mu f t‖) 2 eta :=
      (eLpNorm_norm _ hm).symm
    _ = eLpNorm (productSliceL2Norm mu f) 2 eta := eLpNorm_congr_ae he
    _ = _ := productSliceL2Norm_eLpNorm_two mu eta hf

/-- A scalar depending only on time acts on the SAME slice class.
No new representative of the spatial L2 class is chosen. -/
theorem productL2Slice_time_smul_ae {f : X × T → V}
    (hf : MemLp f 2 (mu.prod eta)) (chi : T → ℝ) :
    productL2Slice mu (fun p => chi p.2 • f p) =ᵐ[eta]
      (fun t => chi t • productL2Slice mu f t) := by
  filter_upwards [product_memLp_two_slices mu eta hf] with t ht
  rw [productL2Slice_eq (f := fun p => chi p.2 • f p) (t := t) mu
    (ht.const_smul (chi t)), productL2Slice_eq (f := f) (t := t) mu ht]
  rfl

theorem productL2Slice_time_smul_eLpNorm_two {f : X × T → V}
    (hf : MemLp f 2 (mu.prod eta)) (chi : T → ℝ)
    (hchi : MemLp (fun p => chi p.2 • f p) 2 (mu.prod eta)) :
    eLpNorm (fun t => chi t • productL2Slice mu f t) 2 eta =
      eLpNorm (fun p => chi p.2 • f p) 2 (mu.prod eta) := by
  rw [← eLpNorm_congr_ae (productL2Slice_time_smul_ae mu eta hf chi)]
  exact productL2Slice_eLpNorm_two mu eta hchi
end SameProduct

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Coordinate zero is precisely the signed original scalar target. -/
theorem actualTargetRows_zero (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) :
    actualEndTensorPhysicalRows S T z0 side p 0 =
      (if side then (1 : ℝ) else -1) • actualEndTensorComponent S
        (nativeTensorTraceLast S.metricData.metric T) z0 side Fin.elim0 p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  change (if side then (1 : ℝ) else -1) •
      H (nativeTensorTraceLast S.metricData.metric T q Fin.elim0) =
    (if side then (1 : ℝ) else -1) •
      H (nativeTensorTraceLast S.metricData.metric T q (fun i => e (Fin.elim0 i)))
  exact congrArg (fun f => (if side then (1 : ℝ) else -1) •
    H (nativeTensorTraceLast S.metricData.metric T q f)) (Subsingleton.elim _ _)

/-- The three other coordinates retain the original factor two in the
electric components of the SAME self-dual tensor. -/
theorem actualTargetRows_succ (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (i : Fin 3) :
    actualEndTensorPhysicalRows S T z0 side p i.succ =
      (2 : ℝ) • actualEndTensorComponent S
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)
        z0 side ![0,i.succ] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let F := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (nativeTensorExteriorOutput S.bundle T)
  change H ((2 : ℝ) • F q ![e 0,e i.succ]) =
    (2 : ℝ) • actualEndTensorJetArray S
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) z0 side p 0 i.succ
  rw [actualEndTensorJetArray_apply]
  exact H.map_smul (2 : ℝ) (F q ![e 0,e i.succ])

include hS in
/-- Actual target normalization, independent of a choice of a tensor
lifting of the target. Only its scalar and self-dual coefficients occur. -/
theorem actualTargetRows_norm_le (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualEndTensorPhysicalRows S T z0 side p‖ ≤
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorTraceLast S.metricData.metric T)
        (nativeProductEndPoint S.completion side p)‖ +
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)
        (nativeProductEndPoint S.completion side p)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let F := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (nativeTensorExteriorOutput S.bundle T)
  have hF : ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q := by
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q
        ((1/2 : ℝ) • (nativeTensorExteriorOutput S.bundle T q +
          ASDGeometry.hodgeAt S.completion S.metricData.metric q
            (nativeTensorExteriorOutput S.bundle T q))) =
      (1/2 : ℝ) • (nativeTensorExteriorOutput S.bundle T q +
        ASDGeometry.hodgeAt S.completion S.metricData.metric q
          (nativeTensorExteriorOutput S.bundle T q))
    rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]
  have hn := actualProductEndTargetCoordinates_norm_sq S.completion nu z0 side
    (p.1.val,p.2) hp S.metricData hS.metric ht S.bundle
    (nativeTensorTraceLast S.metricData.metric T q Fin.elim0) (F q) hF
  have htwo := actualTwoForm_revised_norm_sq_productEnd nu S hS F z0 side
    (p.1.val,p.2) hp ht
  have hsign : (if side then (1 : ℝ) else -1)*(if side then (1 : ℝ) else -1)=1 := by
    cases side <;> norm_num
  have hnorm : ‖actualEndTensorPhysicalRows S T z0 side p‖^2 =
      ‖nativeTensorTraceLast S.metricData.metric T q Fin.elim0‖^2 +
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q‖^2 := by
    change ‖actualScalarSignCoordinates (if side then 1 else -1)
      (actualProductEndTargetCoordinates S.completion nu z0 side (p.1.val,p.2) hp S.bundle
        (nativeTensorTraceLast S.metricData.metric T q Fin.elim0) (F q))‖^2 = _
    rw [actualScalarSignCoordinates_norm _ hsign,hn]
    exact congrArg (fun r =>
      ‖nativeTensorTraceLast S.metricData.metric T q Fin.elim0‖^2+r) htwo.symm
  have hscalar : ‖nativeTensorTraceLast S.metricData.metric T q Fin.elim0‖ ≤
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorTraceLast S.metricData.metric T) q‖ := by
    have h := actualEndTensorComponent_norm_le S hS
      (nativeTensorTraceLast S.metricData.metric T) z0 side Fin.elim0 p ht
    let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    have he : actualEndTensorComponent S (nativeTensorTraceLast S.metricData.metric T)
        z0 side Fin.elim0 p = H (nativeTensorTraceLast S.metricData.metric T q Fin.elim0) := by
      apply congrArg H
      apply congrArg (nativeTensorTraceLast S.metricData.metric T q)
      exact Subsingleton.elim _ _
    rw [he,LinearIsometryEquiv.norm_map] at h
    simpa only [pow_zero,Nat.cast_one,one_mul] using h
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hnorm]
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hscalar
  nlinarith [mul_nonneg
    (norm_nonneg (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q))
    (norm_nonneg (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q))]

include hS in
theorem actualTargetReadout_rows_memLp_two (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 2) (hy : actualTargetReadout S y T)
    (z0 : Circle) (side : Bool) :
    MemLp (actualEndTensorPhysicalRows S T z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨v0,v2,hdec,h0,h2⟩ := hy
  apply memLp_piLp_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp_rw [actualTargetRows_zero]
    have hm := (originalPhysical_endTensorComponent_memLp_two S hS 0 (S.order-1)
      v0 _ h0 z0 side Fin.elim0).const_smul (if side then (1 : ℝ) else -1)
    apply (memLp_congr_ae ?_).mpr hm
    filter_upwards with p
    rfl
  · simp_rw [actualTargetRows_succ]
    exact (originalPhysical_endTensorComponent_memLp_two S hS 2 (S.order-1)
      v2 _ h2 z0 side ![0,j.succ]).const_smul (2 : ℝ)

include hS in
/-- The SAME zero jet in the actual end measure is bounded by its
original completed whole-jet norm. -/
theorem originalPhysical_end_coefficient_lpNorm_le (r k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k)
    (T : CovariantTensor S.bundle r)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T)
    (z0 : Circle) (side : Bool) :
    lpNorm (fun p : NativeEndProduct K side =>
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
        (nativeProductEndPoint S.completion side p)‖) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ ‖v.val‖ := by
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
    _ ≤ ‖v.val‖ := PiLp.norm_apply_le v.val 0

include hS in
/-- Product target normalization and actual measure transport yield
the bound by the genuine target norm, not by a rank-two lifting norm. -/
theorem actualTargetReadout_product_lpNorm_le (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 2) (hy : actualTargetReadout S y T)
    (z0 : Circle) (side : Bool) :
    lpNorm (actualEndTensorPhysicalRows S T z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ 2*‖y‖ := by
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
  have h0y : ‖v0.val‖ ≤ ‖y‖ := by
    change ‖v0.val‖ ≤ ‖y.val‖
    rw [hdec]
    exact WithLp.norm_fst_le _ (WithLp.toLp 2 (v0.val,v2.val))
  have h2y : ‖v2.val‖ ≤ ‖y‖ := by
    change ‖v2.val‖ ≤ ‖y.val‖
    rw [hdec]
    exact WithLp.norm_snd_le _ (WithLp.toLp 2 (v0.val,v2.val))
  calc
    _ ≤ lpNorm (g0+g2) 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
      ENNReal.toReal_mono (hg0.add hg2).eLpNorm_ne_top
        (eLpNorm_mono_ae_real hrows.aestronglyMeasurable hpoint)
    _ ≤ lpNorm g0 2 (nativeProductEndTailMeasure K (nu : ℝ) side) +
        lpNorm g2 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
      lpNorm_add_le hg0 (by norm_num)
    _ ≤ ‖v0.val‖+‖v2.val‖ := add_le_add
      (originalPhysical_end_coefficient_lpNorm_le S hS 0 (S.order-1) v0 _ h0 z0 side)
      (originalPhysical_end_coefficient_lpNorm_le S hS 2 (S.order-1) v2 _ h2 z0 side)
    _ ≤ 2*‖y‖ := by linarith

include hS in
/-- Literal time-L2 of the SAME spatial L2 output, including its
measurability and finiteness. The constant is before every physical target. -/
theorem actualTargetReadout_time_memLp_bound (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 2) (hy : actualTargetReadout S y T)
    (z0 : Circle) (side : Bool) :
    let output := productL2Slice
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
      (actualEndTensorPhysicalRows S T z0 side)
    MemLp output 2 nativeEndTailTimeMeasure ∧
      (eLpNorm output 2 nativeEndTailTimeMeasure).toReal ≤ 2*‖y‖ := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hf := actualTargetReadout_rows_memLp_two S hS y T hy z0 side
  refine ⟨productL2Slice_memLp_two _ hf,?_⟩
  rw [productL2Slice_eLpNorm_two _ _ hf]
  exact actualTargetReadout_product_lpNorm_le S hS y T hy z0 side

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- The original background-zero whole graph supplies exactly this
physical output on the original InputCore. No Solution-zero premise. -/
theorem actualReference_graph_timeOutput_bound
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
      2*‖D0 (actualBracketCoreElement S 1 S.order b)‖ := by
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
  have h := actualTargetReadout_time_memLp_bound S hS y _ hy z0 side
  simpa only [actualOriginalCorePhysicalOutputHilbert,actualOriginalCorePhysicalRows,
    hvalue] using h

#print axioms productL2Slice_eLpNorm_two
#print axioms productL2Slice_time_smul_ae
#print axioms productL2Slice_time_smul_eLpNorm_two
#print axioms actualTargetRows_zero
#print axioms actualTargetRows_succ
#print axioms actualTargetRows_norm_le
#print axioms actualTargetReadout_rows_memLp_two
#print axioms originalPhysical_end_coefficient_lpNorm_le
#print axioms actualTargetReadout_product_lpNorm_le
#print axioms actualTargetReadout_time_memLp_bound
#print axioms actualReference_graph_timeOutput_bound
end KnotHolonomy.ContractRevision20261030.ActualOriginalTargetTimeL2Bound
end
