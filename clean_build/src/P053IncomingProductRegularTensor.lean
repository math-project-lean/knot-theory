import P053IncomingOriginalFullMetricChange
import P053IncomingDeepEndInverseReadback
import P053OriginalDeepEndTensorReadback
import P053SmoothColourTensor

/-! The actual physical core in every regular incoming product chart.
This covers the complement of the axis, including points outside the
chosen root tubes. Smoothness uses the derivative of the actual physical
parameter in every tangent slot and the same original end colour. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingRegularTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053IncomingDeepEnd
open _root_.P053.IncomingOriginalMetricChange
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry

def deepDomain (ia : IncomingChartIndex × ℝ) : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  (incomingCylinderChartE4 ia).target ∩ (incomingCylinderChartE4 ia).symm ⁻¹'
    {p : IncomingBoundary × ℝ | 1 < p.2}

def regularLocus (ia : IncomingChartIndex × ℝ) : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  {z | ((incomingCylinderChartE4 ia).symm z).1 ∉ range unknotRepresentative}

theorem deepDomain_open (ia : IncomingChartIndex × ℝ) : IsOpen (deepDomain ia) :=
  (incomingCylinderChartE4 ia).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (incomingCylinderChartE4 ia).open_target (isOpen_lt continuous_const continuous_snd)

def domain (ia : IncomingChartIndex × ℝ) : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  (incomingCylinderChartE4 ia).target ∩ (incomingCylinderChartE4 ia).symm ⁻¹'
    (regularInclusion.target ∩ {p : IncomingBoundary × ℝ | 1 < p.2})

theorem domain_eq (ia : IncomingChartIndex × ℝ) :
    domain ia = deepDomain ia ∩ regularLocus ia := by
  have htarget : regularInclusion.target =
      (complementOpen unknotRepresentative : Set IncomingBoundary) ×ˢ
        (Completion.positiveTimeOpen : Set ℝ) := by
    simp only [regularInclusion,_root_.P053.OpenSubtypeDiffeomorph.product_target,
      _root_.P053.OpenSubtypeDiffeomorph.inclusion_target]
  unfold domain
  rw [htarget]
  ext z
  change (z ∈ (incomingCylinderChartE4 ia).target ∧
      (((incomingCylinderChartE4 ia).symm z).1 ∉ range unknotRepresentative ∧
        0 < ((incomingCylinderChartE4 ia).symm z).2) ∧
      1 < ((incomingCylinderChartE4 ia).symm z).2) ↔
    (z ∈ (incomingCylinderChartE4 ia).target ∧ 1 < ((incomingCylinderChartE4 ia).symm z).2) ∧
      ((incomingCylinderChartE4 ia).symm z).1 ∉ range unknotRepresentative
  constructor
  · rintro ⟨hz,⟨hy,ht₀⟩,ht⟩
    exact ⟨⟨hz,ht⟩,hy⟩
  · rintro ⟨⟨hz,ht⟩,hy⟩
    exact ⟨hz,⟨hy,lt_trans zero_lt_one ht⟩,ht⟩

theorem domain_open (ia : IncomingChartIndex × ℝ) : IsOpen (domain ia) :=
  (incomingCylinderChartE4 ia).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (incomingCylinderChartE4 ia).open_target
    (regularInclusion.open_target.inter (isOpen_lt continuous_const continuous_snd))

theorem parameter_readback (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) :
    (incomingCylinderChartE4 ia).symm z =
      ((regularParameter ia z).1.val,(regularParameter ia z).2.val) :=
  (regularInclusion.right_inv hz.2.1).symm

theorem parameter_time (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) : 1 < (regularParameter ia z).2.val := by
  exact lt_of_lt_of_eq hz.2.2 (congrArg Prod.snd (parameter_readback ia z hz))

theorem parameter_smoothAt (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) :
    ContMDiffAt 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) SphereTimeModel ∞ (regularParameter ia) z :=
  (regularInclusion.symm.contMDiffOn_toFun.contMDiffAt
    (regularInclusion.open_target.mem_nhds hz.2.1)).comp z
    ((incomingCylinderChartE4 ia).symm.contMDiffOn_toFun.contMDiffAt
      ((incomingCylinderChartE4 ia).open_target.mem_nhds hz.1))

theorem parameter_derivative (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) :
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) SphereTimeModel (regularParameter ia) z =
      mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z := by
  have he : (regularInclusion ∘ regularParameter ia) =ᶠ[𝓝 z]
      (incomingCylinderChartE4 ia).symm := by
    filter_upwards [(domain_open ia).mem_nhds hz] with y hy
    exact (parameter_readback ia y hy).symm
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) (I' := SphereTimeModel)
  have hp := (parameter_smoothAt ia z hz).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt SphereTimeModel SphereTimeModel regularInclusion (regularParameter ia z) :=
    ((contMDiff_subtype_val (I := (𝓡 3)) (n := ∞) (U := complementOpen unknotRepresentative)).prodMap
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞) (U := Completion.positiveTimeOpen))).mdifferentiableAt (x := regularParameter ia z) (by simp)
  rw [mfderiv_comp z hr hp,regularInclusion_derivative] at hd
  change mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) SphereTimeModel (regularParameter ia) z =
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z at hd
  exact hd

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
variable [NeZero n]

def sourcePoint (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) : Complement S.completion :=
  incomingSourcePoint x d n S (regularParameter ia z)

theorem sourcePoint_smooth (ia : IncomingChartIndex × ℝ) :
    ContMDiffOn 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) ∞ (sourcePoint x d n S ia) (domain ia) := by
  intro z hz
  exact ((incomingSourcePoint_smooth x d n S).contMDiffAt.comp z
    (parameter_smoothAt ia z hz)).contMDiffWithinAt

theorem sourcePoint_derivative (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) (v : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n S ia) z v =
      incomingChartTangent x d n S (regularParameter ia z) ia z v := by
  have hp := (parameter_smoothAt ia z hz).mdifferentiableAt (by simp)
  have hs := (incomingSourcePoint_smooth x d n S).mdifferentiableAt
    (x := regularParameter ia z) (by simp)
  change mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4)
    (incomingSourcePoint x d n S ∘ regularParameter ia) z v = _
  rw [mfderiv_comp z hs hp,parameter_derivative ia z hz]
  rfl

def colourField (p : Complement unknotRepresentative × Completion.PositiveTime) :
    AdjointModel →L[ℝ] InitialFibre x d S hS hAb anchor :=
  (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (globalFrame x d n S hn anchor paired hS hAb hR p).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem colourField_readback (p : Complement unknotRepresentative × Completion.PositiveTime)
    (v : AdjointModel) :
    colourField x d n hn S hS hAb anchor paired hR p v =
      P053OriginalEndTensor.incomingColour x d n S hS hn hAb anchor paired hR p v := by
  change initialFrame S hS hAb anchor
    ((globalFrame x d n S hn anchor paired hS hAb hR p).symm v) = _
  exact globalFrame_inverse_apply x d n S hn anchor paired hS hAb hR p v

theorem colourField_smoothAt (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain ia) :
    ContDiffAt ℝ ∞ (fun y => colourField x d n hn S hS hAb anchor paired hR (regularParameter ia y)) z :=
  contDiffAt_const.clm_comp
    (globalFrame_inverse_smoothAt x d n S hn anchor paired hS hAb hR
      (regularParameter ia) z (parameter_smoothAt ia z hz))

def tensor {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  (colourField x d n hn S hS hAb anchor paired hR (regularParameter ia z)).compContinuousMultilinearMap
    (_root_.P053.OriginalRegularTensorPullback.pullback S hS a (sourcePoint x d n S ia) z)

theorem tensor_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) :
    ContDiffOn ℝ ∞ (tensor x d n hn S hS hAb anchor paired hR a ia) (domain ia) := by
  have hp := _root_.P053.OriginalRegularTensorPullback.pullback_smoothOn S hS a
    (sourcePoint x d n S ia) (domain ia) (domain_open ia) (sourcePoint_smooth x d n S ia)
  intro z hz
  exact (_root_.P053.SmoothColourTensor.smoothAt
    (fun y => colourField x d n hn S hS hAb anchor paired hR (regularParameter ia y))
    (_root_.P053.OriginalRegularTensorPullback.pullback S hS a (sourcePoint x d n S ia)) z
    (colourField_smoothAt x d n hn S hS hAb anchor paired hR ia z hz)
    (hp.contDiffAt ((domain_open ia).mem_nhds hz))).contDiffWithinAt

theorem tensor_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : IncomingChartIndex × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ domain ia) :
    tensor x d n hn S hS hAb anchor paired hR a ia z =
      P053OriginalEndTensor.incoming x d n S hS hn hAb anchor paired a hR
        (regularParameter ia z) (parameter_time ia z hz) ia z hz.1 (parameter_readback ia z hz) := by
  apply ContinuousMultilinearMap.ext
  intro v
  change colourField x d n hn S hS hAb anchor paired hR (regularParameter ia z)
    (_root_.P053.OriginalPhysicalTensor.value S hS a (sourcePoint x d n S ia z)
      (fun j => mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n S ia) z (v j))) = _
  rw [colourField_readback]
  simp_rw [sourcePoint_derivative x d n S ia z hz]
  exact (P053OriginalEndTensor.incoming_apply x d n S hS hn hAb anchor paired a hR
    (regularParameter ia z) (parameter_time ia z hz) ia z hz.1
    (parameter_readback ia z hz) v).symm

variable (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (ia : IncomingChartIndex × ℝ)

theorem coordinate_deep_domain (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (_root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
      S.completion (S.atlas.charts c).chart b L ia).source) : z ∈ deepDomain ia := by
  refine ⟨hz.1,?_⟩
  change 1 < ((incomingCylinderChartE4 ia).symm z).2
  rw [_root_.P053.IncomingNativeCoordinateChange.parameter_readback
    n hn circle S.completion (S.atlas.charts c).chart b L ia z hz]
  exact _root_.P053.IncomingNativeCoordinateChange.time_gt_one
    n hn circle S.completion (S.atlas.charts c).chart b L ia z hz

theorem coordinate_regular_iff (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (_root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
      S.completion (S.atlas.charts c).chart b L ia).source) :
    _root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
      S.completion (S.atlas.charts c).chart b L ia z ∈ originalNativeOffAxisSet S (.inl c) ↔
      z ∈ regularLocus ia := by
  let F := _root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
    S.completion (S.atlas.charts c).chart b L ia
  let Q := _root_.P053.IncomingNativeCoordinateChange.parameter n hn circle ia z
  have hread := _root_.P053.IncomingNativeCoordinateChange.parameter_readback
    n hn circle S.completion (S.atlas.charts c).chart b L ia z hz
  have hd : uniformizingMap S.completion n (S.atlas.charts c).chart (F z) ∈
      range (Completion.surfaceMap d.disk) ↔ Q.1.val ∈ range unknotRepresentative := by
    rw [_root_.P053.IncomingNativeCoordinateChange.physical_square
      n hn circle S.completion (S.atlas.charts c).chart b L ia z hz]
    have h := SourceActualCollarIdentification.actualEndDiffeomorph_divisor_iff S.completion false
      (incomingNativeSphereMap n Q.1.val,Q.2)
    rw [SourceActualCollarIdentification.actualEndDiffeomorph_apply_val] at h
    change openEndMap false (incomingNativeSphereMap n Q.1.val,Q.2) ∈
      range (Completion.surfaceMap d.disk) ↔ incomingNativeSphereMap n Q.1.val ∈
        range unknotRepresentative at h
    exact h.trans (KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n _)

  have hy : z ∈ regularLocus ia ↔ Q.1.val ∉ range unknotRepresentative := by
    change ((incomingCylinderChartE4 ia).symm z).1 ∉ range unknotRepresentative ↔ _
    rw [hread]
  constructor
  · intro hoff
    exact hy.mpr (fun h => hoff.2 (hd.mpr h))
  · intro hreg
    refine ⟨L.target_uniform (_root_.P053.IncomingNativeCoordinateChange.image_native
      n hn circle S.completion (S.atlas.charts c).chart b L ia z hz),?_⟩
    exact fun h => (hy.mp hreg) (hd.mp h)

theorem coordinate_regular_domain (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (_root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
      S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff : _root_.P053.IncomingNativeCoordinateChange.coordinateChange n hn circle
      S.completion (S.atlas.charts c).chart b L ia z ∈ originalNativeOffAxisSet S (.inl c)) :
    z ∈ domain ia := by
  rw [domain_eq]
  exact ⟨coordinate_deep_domain x d n hn S c b L circle ia z hz,
    (coordinate_regular_iff x d n hn S c b L circle ia z hz).mp hoff⟩

#print axioms deepDomain_open
#print axioms domain_eq
#print axioms domain_open
#print axioms parameter_derivative
#print axioms sourcePoint_derivative
#print axioms colourField_readback
#print axioms tensor_smooth
#print axioms tensor_readback
#print axioms coordinate_deep_domain
#print axioms coordinate_regular_iff
#print axioms coordinate_regular_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingRegularTensor
