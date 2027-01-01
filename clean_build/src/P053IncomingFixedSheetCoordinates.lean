import P053IncomingDeepEndAxisExtension
import P053IncomingOriginalFullMetricChange
import P053OriginalEndColourReadback

/-! The measure-coordinate map and the axis-frame map have the same
original root boundary and clock. Their tensor pullback therefore agrees
in every slot with the original physical core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingFixedTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative P026Ordinary
open KnotHolonomy.P002I02 NativeFiniteJets P053IncomingDeepEnd
open _root_.P053.IncomingRootProductCoordinates _root_.P053.IncomingNativeCoordinateChange
open _root_.P053.IncomingOriginalMetricChange
open _root_.P053.ParallelMetricExtension4D

open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (ia : IncomingChartIndex × ℝ)
variable [NeZero n]

theorem coordinate_native_domain (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source) :
    coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
      fixedSheetNativeDomain x d n S c b L circle := by
  refine ⟨image_native n hn circle S.completion (S.atlas.charts c).chart b L ia z hz,?_⟩
  change (L.chart.symm (L.chart (nativeSource n hn circle (parameter n hn circle ia z)))).1 ∈ incomingRootTubeDomain circle
  erw [L.chart.left_inv (source_parameter n hn circle S.completion (S.atlas.charts c).chart b L ia z hz)]
  exact nativeSource_root n hn circle _

theorem coordinate_parameter (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source) :
    fixedSheetNativeParameter x d n S hn c b L circle
      ⟨coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z,
        coordinate_native_domain x d n hn S c b L circle ia z hz⟩ =
      ((parameter n hn circle ia z).1.val,(parameter n hn circle ia z).2) := by
  let Q := nativeSource n hn circle (parameter n hn circle ia z)
  have hQ : Q ∈ L.chart.source :=
    source_parameter n hn circle S.completion (S.atlas.charts c).chart b L ia z hz
  obtain ⟨hz',he⟩ := fixedSheetNativeParameter_forward x d n S hn c b L circle Q hQ
    (nativeSource_root n hn circle (parameter n hn circle ia z))
  refine he.trans ?_
  change (((incomingRootSphereDiffeomorph n hn circle)
      ((incomingRootSphereDiffeomorph n hn circle).symm
        (parameter n hn circle ia z).1)).val,(parameter n hn circle ia z).2) = _
  exact congrArg (fun p : incomingRootSphereImage circle =>
    (p.val,(parameter n hn circle ia z).2))
    ((incomingRootSphereDiffeomorph n hn circle).apply_symm_apply _)

theorem coordinate_regular_parameter (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source)
    (hoff : coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z ∈
      originalNativeOffAxisSet S (.inl c)) :
    fixedSheetNativeParameter x d n S hn c b L circle
      ⟨coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z,
        coordinate_native_domain x d n hn S c b L circle ia z hz⟩ =
      ((regularParameter ia z).1.val,(regularParameter ia z).2) := by
  have he := (regular_readback x d n hn S c b L circle ia z hz hoff).symm.trans
    (parameter_readback n hn circle S.completion (S.atlas.charts c).chart b L ia z hz)
  have hb : (parameter n hn circle ia z).1.val = (regularParameter ia z).1.val :=
    (congrArg Prod.fst he).symm
  have ht : (parameter n hn circle ia z).2 = (regularParameter ia z).2 :=
    Subtype.ext (congrArg Prod.snd he).symm
  exact (coordinate_parameter x d n hn S c b L circle ia z hz).trans (Prod.ext hb ht)

private theorem global_coordinates_heq {p q : Complement S.completion}
    (hp : p = q) {v : Fiber S.bundle p} {w : Fiber S.bundle q} (hv : HEq v w) :
    (actualOriginalFrame S.bundle p).symm v = (actualOriginalFrame S.bundle q).symm w := by
  subst q
  exact congrArg (actualOriginalFrame S.bundle p).symm (eq_of_heq hv)

variable (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem native_colour_readback (i : OriginalNativeChart S) (zi : OriginalNativeOffAxis S i)
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (hp : originalNativePoint S i zi = incomingSourcePoint x d n S p)
    (H : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hH : ∀ v, HEq ((originalNativeFrameIsometry S i zi).symm (H v))
      (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR p.1 p.2
        (initialFrame S hS hAb anchor v))) (v : AdjointModel) :
    P053OriginalEndTensor.incomingColour x d n S hS hn hAb anchor paired hR p
      (_root_.P053.OriginalPhysicalTensor.colour S i zi v) =
        initialFrame S hS hAb anchor (H.symm v) := by
  have he := global_coordinates_heq x d n S hp (hH (H.symm v))
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  change _root_.P053.OriginalPhysicalTensor.colour S i zi v = _ at he
  rw [he]
  change (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR p.1 p.2).symm
    (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)
      ((actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).symm
        (P053OriginalDeepEnd.incomingFibre x d n S hn anchor paired hS hAb hR p.1 p.2
          (initialFrame S hS hAb anchor (H.symm v))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]


#print axioms coordinate_native_domain
#print axioms coordinate_parameter
#print axioms coordinate_regular_parameter
#print axioms native_colour_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingFixedTensor
end
