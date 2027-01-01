import P053OutgoingDeepEndAxisExtension
import P053OutgoingOriginalFullMetricChange
import P053OriginalDeepEndTensorReadback
import P053DenseSmoothExtension
import P053PartialChartDensity

/-! The measure-coordinate map and the axis-frame map have the same
original root boundary and clock. Their tensor pullback therefore agrees
in every slot with the original physical core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053OutgoingDeepEnd
open _root_.P053.OutgoingNativeCoordinateChange
open _root_.P053.OutgoingOriginalMetricChange
open _root_.P053.ParallelMetricExtension4D

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart true n b)
  (ia : OutgoingChartIndex x d n hn × ℝ)
attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

theorem coordinate_native_domain (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      fixedSheetNativeDomain x d n R cap S c b L :=
  fixedSheetLift_mem_nativeDomain x d n hn R cap a₀ S c b L
    (parameter x d n hn R cap a₀ y₀ ia z)
    (source_parameter x d n hn R cap a₀ y₀ S c b L ia z hz)

theorem coordinate_parameter (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    fixedSheetNativeParameter x d n R cap a₀ S c b L
      ⟨coordinateChange x d n hn R cap a₀ y₀ S c b L ia z,
        coordinate_native_domain x d n hn R cap a₀ y₀ S c b L ia z hz⟩ =
      ((parameter x d n hn R cap a₀ y₀ ia z).1.val,
        (parameter x d n hn R cap a₀ y₀ ia z).2) :=
  fixedSheetNativeParameter_forward x d n hn R cap a₀ S c b L
    (parameter x d n hn R cap a₀ y₀ ia z)
    (source_parameter x d n hn R cap a₀ y₀ S c b L ia z hz)

theorem coordinate_regular_parameter (z : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (hoff : coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    fixedSheetNativeParameter x d n R cap a₀ S c b L
      ⟨coordinateChange x d n hn R cap a₀ y₀ S c b L ia z,
        coordinate_native_domain x d n hn R cap a₀ y₀ S c b L ia z hz⟩ =
      ((regularParameter x d n hn R cap a₀ y₀ ia z).1.val,(regularParameter x d n hn R cap a₀ y₀ ia z).2) := by
  have he := (regular_readback x d n hn R cap a₀ y₀ S c b L ia z hz hoff).symm.trans
    (parameter_readback x d n hn R cap a₀ y₀ S c b L ia z hz)
  have hb : (parameter x d n hn R cap a₀ y₀ ia z).1.val =
      (regularParameter x d n hn R cap a₀ y₀ ia z).1.val := (congrArg Prod.fst he).symm
  have ht : (parameter x d n hn R cap a₀ y₀ ia z).2 =
      (regularParameter x d n hn R cap a₀ y₀ ia z).2 :=
    Subtype.ext (congrArg Prod.snd he).symm
  exact (coordinate_parameter x d n hn R cap a₀ y₀ S c b L ia z hz).trans (Prod.ext hb ht)

private theorem global_coordinates_heq {p q : Complement S.completion}
    (hp : p = q) {v : Fiber S.bundle p} {w : Fiber S.bundle q} (hv : HEq v w) :
    (actualOriginalFrame S.bundle p).symm v = (actualOriginalFrame S.bundle q).symm w := by
  subst q
  exact congrArg (actualOriginalFrame S.bundle p).symm (eq_of_heq hv)

variable (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)


theorem native_colour_readback (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (hp : originalNativePoint S i zi = outgoingSourcePoint x d n S p)
    (H : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hH : ∀ v, HEq ((originalNativeFrameIsometry S i zi).symm (H v))
      (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p.1 p.2
        (initialFrame S hS hAb anchor v))) (v : AdjointModel) :
    P053OriginalEndTensor.outgoingColour x d n S hS hn hAb anchor paired p
      (_root_.P053.OriginalPhysicalTensor.colour S i zi v) =
        initialFrame S hS hAb anchor (H.symm v) := by
  have he := global_coordinates_heq x d n S hp (hH (H.symm v))
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  change _root_.P053.OriginalPhysicalTensor.colour S i zi v = _ at he
  rw [he]
  change (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p.1 p.2).symm
    (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)
      ((actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm
        (P053OriginalDeepEnd.outgoingFibre x d n S hn anchor paired hS hAb p.1 p.2
          (initialFrame S hS hAb anchor (H.symm v))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]

def tensorField {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :
    _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → NativeOrdered 4 q (InitialFibre x d S hS hAb anchor) :=
  _root_.P053.FramedMultilinearPullback.value q
    (fun z => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (H (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fderiv ℝ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia))
    (fun z => a.val (.inl c) (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z))

theorem tensorField_smooth {q : ℕ} (a : _root_.P053.OriginalPhysicalTensor.Core S q)
    (H : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (V : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source)
    (W : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))
    (hmap : MapsTo (coordinateChange x d n hn R cap a₀ y₀ S c b L ia) V W)
    (hH : ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap) W) :
    ContDiffOn ℝ ∞ (tensorField x d n hn R cap a₀ y₀ S hS c b L ia hAb anchor a H) V := by
  let F := coordinateChange x d n hn R cap a₀ y₀ S c b L ia
  have hf : ContDiffOn ℝ ∞ F V := (F.contMDiffOn_toFun.contDiffOn).mono hVU
  apply _root_.P053.FramedMultilinearPullback.smooth
  · exact contDiffOn_const.clm_comp (hH.comp hf hmap)
  · exact hf.fderiv_of_isOpen hV (by simp)
  · exact (NativeCompactCore.core_smooth a (.inl c)).comp hf (fun z hz =>
      _root_.P053.OutgoingOriginalFullMetricChange.target_original x d n hn R cap a₀ y₀ S c b L ia
        (F.map_source (hVU hz)))


#print axioms tensorField_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingFixedTensor
