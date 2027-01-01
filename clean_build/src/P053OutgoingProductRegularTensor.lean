import P053OutgoingOriginalFullMetricChange
import P053OutgoingDeepEndInverseReadback
import P053OriginalRegularTensorPullback
import P053OriginalDeepEndTensorReadback
import P053SmoothColourTensor

/-! The actual physical core in every regular outgoing product chart.
This covers the complement of the axis, including points outside the
chosen root tubes. Smoothness uses the derivative of the actual physical
parameter in every tangent slot and the same original end colour. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingRegularTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053OutgoingDeepEnd
open _root_.P053.OutgoingOriginalMetricChange

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

def domain (ia : OutgoingChartIndex x d n hn × ℝ) : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  (outgoingCylinderChartE4 x d n hn ia).target ∩ (outgoingCylinderChartE4 x d n hn ia).symm ⁻¹'
    ((regularInclusion x d n hn R cap a₀ y₀).target ∩ {p : OutgoingBoundary x d n × ℝ | 1 < p.2})

theorem domain_open (ia : OutgoingChartIndex x d n hn × ℝ) : IsOpen (domain x d n hn R cap a₀ y₀ ia) :=
  (outgoingCylinderChartE4 x d n hn ia).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (outgoingCylinderChartE4 x d n hn ia).open_target
    ((regularInclusion x d n hn R cap a₀ y₀).open_target.inter (isOpen_lt continuous_const continuous_snd))

/-- The auxiliary cap/root data choose only the inverse totalizer.
The actual smoothness domain contains every regular original product
chart point with original time greater than one. -/
theorem domain_iff (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    z ∈ domain x d n hn R cap a₀ y₀ ia ↔
      z ∈ (outgoingCylinderChartE4 x d n hn ia).target ∧
      ((outgoingCylinderChartE4 x d n hn ia).symm z).1 ∈ outgoingRegularBoundaryOpen x d n ∧
      1 < ((outgoingCylinderChartE4 x d n hn ia).symm z).2 := by
  have htarget : (regularInclusion x d n hn R cap a₀ y₀).target =
      (outgoingRegularBoundaryOpen x d n : Set (OutgoingBoundary x d n)) ×ˢ
        (Completion.positiveTimeOpen : Set ℝ) := by
    simp only [regularInclusion,_root_.P053.OpenSubtypeDiffeomorph.product_target,
      _root_.P053.OpenSubtypeDiffeomorph.inclusion_target]
  change (z ∈ (outgoingCylinderChartE4 x d n hn ia).target ∧
    (outgoingCylinderChartE4 x d n hn ia).symm z ∈ (regularInclusion x d n hn R cap a₀ y₀).target ∧
    1 < ((outgoingCylinderChartE4 x d n hn ia).symm z).2) ↔ _
  rw [htarget]
  constructor
  · rintro ⟨hz,hy,ht⟩
    exact ⟨hz,hy.1,ht⟩
  · rintro ⟨hz,hy,ht⟩
    refine ⟨hz,⟨hy,?_⟩,ht⟩
    change 0 < ((outgoingCylinderChartE4 x d n hn ia).symm z).2
    exact zero_lt_one.trans ht

theorem domain_of_regular (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (p.1.val,p.2.val))
    (ht : 1 < p.2.val) : z ∈ domain x d n hn R cap a₀ y₀ ia := by
  apply (domain_iff x d n hn R cap a₀ y₀ ia z).mpr
  refine ⟨hz,?_,?_⟩
  · rw [hb]
    exact p.1.property
  · rw [hb]
    exact ht

theorem parameter_readback (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) :
    (outgoingCylinderChartE4 x d n hn ia).symm z =
      ((regularParameter x d n hn R cap a₀ y₀ ia z).1.val,(regularParameter x d n hn R cap a₀ y₀ ia z).2.val) :=
  ((regularInclusion x d n hn R cap a₀ y₀).right_inv hz.2.1).symm

theorem parameter_time (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) : 1 < (regularParameter x d n hn R cap a₀ y₀ ia z).2.val := by
  exact lt_of_lt_of_eq hz.2.2 (congrArg Prod.snd (parameter_readback x d n hn R cap a₀ y₀ ia z hz))

theorem parameter_smoothAt (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) :
    ContMDiffAt 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel ∞ (regularParameter x d n hn R cap a₀ y₀ ia) z :=
  ((regularInclusion x d n hn R cap a₀ y₀).symm.contMDiffOn_toFun.contMDiffAt
    ((regularInclusion x d n hn R cap a₀ y₀).open_target.mem_nhds hz.2.1)).comp z
    ((outgoingCylinderChartE4 x d n hn ia).symm.contMDiffOn_toFun.contMDiffAt
      ((outgoingCylinderChartE4 x d n hn ia).open_target.mem_nhds hz.1))

theorem parameter_derivative (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) :
    mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel (regularParameter x d n hn R cap a₀ y₀ ia) z =
      mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z := by
  have he : ((regularInclusion x d n hn R cap a₀ y₀) ∘ regularParameter x d n hn R cap a₀ y₀ ia) =ᶠ[𝓝 z]
      (outgoingCylinderChartE4 x d n hn ia).symm := by
    filter_upwards [(domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz] with y hy
    exact (parameter_readback x d n hn R cap a₀ y₀ ia y hy).symm
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) (I' := OutgoingNativeProductModel)
  have hp := (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt OutgoingNativeProductModel OutgoingNativeProductModel
      (regularInclusion x d n hn R cap a₀ y₀) (regularParameter x d n hn R cap a₀ y₀ ia z) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,BoundaryCoord)) (n := ∞) (U := outgoingRegularBoundaryOpen x d n)).prodMap
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞) (U := Completion.positiveTimeOpen))).mdifferentiableAt (x := regularParameter x d n hn R cap a₀ y₀ ia z) (by simp)
  rw [mfderiv_comp z hr hp,regularInclusion_derivative x d n hn R cap a₀ y₀] at hd
  change mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
      OutgoingNativeProductModel (regularParameter x d n hn R cap a₀ y₀ ia) z =
    mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
      OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z at hd
  exact hd

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S)

def sourcePoint (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) : Complement S.completion :=
  outgoingSourcePoint x d n S (regularParameter x d n hn R cap a₀ y₀ ia z)

theorem sourcePoint_smooth (ia : OutgoingChartIndex x d n hn × ℝ) :
    ContMDiffOn 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) ∞ (sourcePoint x d n hn R cap a₀ y₀ S ia) (domain x d n hn R cap a₀ y₀ ia) := by
  intro z hz
  exact ((outgoingSourcePoint_smooth x d n hn S).contMDiffAt.comp z
    (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz)).contMDiffWithinAt

theorem sourcePoint_derivative (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) (v : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z v =
      outgoingChartTangent x d n hn S (regularParameter x d n hn R cap a₀ y₀ ia z) ia z v := by
  have hp := (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz).mdifferentiableAt (by simp)
  have hs := (outgoingSourcePoint_smooth x d n hn S).mdifferentiableAt
    (x := regularParameter x d n hn R cap a₀ y₀ ia z) (by simp)
  change mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4)
    (outgoingSourcePoint x d n S ∘ regularParameter x d n hn R cap a₀ y₀ ia) z v = _
  rw [mfderiv_comp z hs hp,parameter_derivative x d n hn R cap a₀ y₀ ia z hz]
  rfl

def colourField (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    AdjointModel →L[ℝ] InitialFibre x d S hS hAb anchor :=
  (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (globalFrame x d n S hn anchor paired hS hAb p).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem colourField_readback (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (v : AdjointModel) :
    colourField x d n hn S hS hAb anchor paired p v =
      P053OriginalEndTensor.outgoingColour x d n S hS hn hAb anchor paired p v := by
  change initialFrame S hS hAb anchor
    ((globalFrame x d n S hn anchor paired hS hAb p).symm v) =
    (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p.1 p.2).symm
      (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p) v)
  exact globalFrame_inverse_apply x d n S hn anchor paired hS hAb p v

include pos in
theorem colourField_smoothAt (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) :
    ContDiffAt ℝ ∞ (fun y => colourField x d n hn S hS hAb anchor paired (regularParameter x d n hn R cap a₀ y₀ ia y)) z :=
  contDiffAt_const.clm_comp
    (globalFrame_product_inverse_smoothAt x d n S hn anchor paired hS hAb pos
      (regularParameter x d n hn R cap a₀ y₀ ia) z (parameter_smoothAt x d n hn R cap a₀ y₀ ia z hz))

def tensor {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  (colourField x d n hn S hS hAb anchor paired (regularParameter x d n hn R cap a₀ y₀ ia z)).compContinuousMultilinearMap
    (_root_.P053.OriginalRegularTensorPullback.pullback S hS a (sourcePoint x d n hn R cap a₀ y₀ S ia) z)

include pos in
theorem tensor_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) :
    ContDiffOn ℝ ∞ (tensor x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia) (domain x d n hn R cap a₀ y₀ ia) := by
  have hp := _root_.P053.OriginalRegularTensorPullback.pullback_smoothOn S hS a
    (sourcePoint x d n hn R cap a₀ y₀ S ia) (domain x d n hn R cap a₀ y₀ ia) (domain_open x d n hn R cap a₀ y₀ ia) (sourcePoint_smooth x d n hn R cap a₀ y₀ S ia)
  intro z hz
  exact (_root_.P053.SmoothColourTensor.smoothAt
    (fun y => colourField x d n hn S hS hAb anchor paired
      (regularParameter x d n hn R cap a₀ y₀ ia y))
    (_root_.P053.OriginalRegularTensorPullback.pullback S hS a
      (sourcePoint x d n hn R cap a₀ y₀ S ia)) z
    (colourField_smoothAt x d n hn R cap a₀ y₀ S hS hAb anchor paired pos ia z hz)
    (hp.contDiffAt ((domain_open x d n hn R cap a₀ y₀ ia).mem_nhds hz))).contDiffWithinAt

theorem tensor_readback {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ domain x d n hn R cap a₀ y₀ ia) :
    tensor x d n hn R cap a₀ y₀ S hS hAb anchor paired a ia z =
      P053OriginalEndTensor.outgoing x d n S hS hn hAb anchor paired a
        (regularParameter x d n hn R cap a₀ y₀ ia z) (parameter_time x d n hn R cap a₀ y₀ ia z hz) ia z hz.1 (parameter_readback x d n hn R cap a₀ y₀ ia z hz) := by
  apply ContinuousMultilinearMap.ext
  intro v
  change colourField x d n hn S hS hAb anchor paired (regularParameter x d n hn R cap a₀ y₀ ia z)
    (_root_.P053.OriginalPhysicalTensor.value S hS a (sourcePoint x d n hn R cap a₀ y₀ S ia z)
      (fun j => mfderiv 𝓘(ℝ,_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z (v j))) = _
  rw [colourField_readback]
  simp_rw [sourcePoint_derivative x d n hn R cap a₀ y₀ S ia z hz]
  exact (P053OriginalEndTensor.outgoing_apply x d n S hS hn hAb anchor paired a
    (regularParameter x d n hn R cap a₀ y₀ ia z)
    (parameter_time x d n hn R cap a₀ y₀ ia z hz) ia z hz.1
    (parameter_readback x d n hn R cap a₀ y₀ ia z hz) v).symm

#print axioms domain_open
#print axioms domain_iff
#print axioms domain_of_regular
#print axioms parameter_derivative
#print axioms sourcePoint_derivative
#print axioms colourField_readback
#print axioms tensor_smooth
#print axioms tensor_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingRegularTensor
