import Lean.Elab.Command
import P053OutgoingFixedSheetGeometry
import P053OpenSubtypeDiffeomorph
import P053OriginalMeasureGeometry
import P053OriginalProductTangentMetric
import P053MetricDensityChange
import P053PartialChartMeasureGlue
import P053CylinderChartMeasure
import P053MeasuredProjectionTransport
import P053OriginalCyclicFibre


/-! The actual outgoing cap-root inverse and the original P003 full lift
produce a genuine four-dimensional coordinate change. The two inverse
identities are the original cap-coordinate readbacks, and the root norm
identity supplies the exact tube domain. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OutgoingNativeCoordinateChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OriginalProduct
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def rootTarget : TopologicalSpace.Opens Source :=
  ⟨(fixedSheetRootDomain x d n R cap : Set Source) ∩
    {q | ‖q.2‖ < tubeRadius d.representative},
      (fixedSheetRootDomain x d n R cap).isOpen.inter
        (isOpen_lt continuous_snd.norm continuous_const)⟩

def tubeForward (y : fixedSheetBoundaryDomain x d n hn R cap a₀) : rootTarget x d n R cap :=
  ⟨fixedSheetTube x d n hn R cap a₀ y.val,
    fixedSheetTube_mem_rootDomain x d n hn R cap a₀ y,by
      change ‖(fixedSheetTube x d n hn R cap a₀ y.val).2‖ < tubeRadius d.representative
      rw [fixedSheetTube_normal_norm]
      exact y.property.2.2.2.1⟩

def tubeInverse (q : rootTarget x d n R cap) : fixedSheetBoundaryDomain x d n hn R cap a₀ :=
  ⟨fixedSheetRootBoundary x d n R cap a₀ ⟨q.val,q.property.1⟩,
    fixedSheetRootBoundary_mem_boundaryDomain x d n hn R cap a₀ ⟨q.val,q.property.1⟩ q.property.2⟩

/-- Both directions use the same original cap chart and root. -/
def tubeDiffeomorph :
    (fixedSheetBoundaryDomain x d n hn R cap a₀)
      ≃ₘ⟮𝓘(ℝ,BoundaryCoord),sourceModel⟯ (rootTarget x d n R cap) where
  toEquiv :=
    { toFun := tubeForward x d n hn R cap a₀
      invFun := tubeInverse x d n hn R cap a₀
      left_inv := fun y => Subtype.ext (fixedSheetRootBoundary_forward x d n hn R cap a₀ y)
      right_inv := fun q => Subtype.ext
        (fixedSheetTube_rootBoundary x d n hn R cap a₀ ⟨q.val,q.property.1⟩) }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (rootTarget x d n R cap) _).mp
    exact fixedSheetTube_smooth x d n hn R cap a₀
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (fixedSheetBoundaryDomain x d n hn R cap a₀) _).mp
    have hi : ContMDiff sourceModel sourceModel ∞
        (fun q : rootTarget x d n R cap =>
          (⟨q.val,q.property.1⟩ : fixedSheetRootDomain x d n R cap)) := by
      apply (ContMDiff.subtypeVal_comp_iff (fixedSheetRootDomain x d n R cap) _).mp
      exact contMDiff_subtype_val
    exact (fixedSheetRootBoundary_smooth x d n hn R cap a₀).comp hi

variable (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)

def nativeSourceChart :
    PartialDiffeomorph OutgoingNativeProductModel fullEndModel
      (fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) fullEndSource ∞ :=
  ((tubeDiffeomorph x d n hn R cap a₀).prodCongr
    (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞)).toPartialDiffeomorph.trans
      (P053.OpenSubtypeDiffeomorph.product sourceModel 𝓘(ℝ,ℝ)
        (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (rootTarget x d n R cap)
          ⟨tubeForward x d n hn R cap a₀ y₀⟩)
        (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞).toPartialDiffeomorph)

@[simp] theorem nativeSourceChart_apply
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) :
    nativeSourceChart x d n hn R cap a₀ y₀ q = fixedSheetProduct x d n hn R cap a₀ q := rfl

@[simp] theorem nativeSourceChart_source :
    (nativeSourceChart x d n hn R cap a₀ y₀).source = univ := by
  ext q
  change (q ∈ (univ : Set (fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)) ∧
    ((tubeDiffeomorph x d n hn R cap a₀).prodCongr
      (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞)) q ∈
        (univ : Set (rootTarget x d n R cap)) ×ˢ (univ : Set Completion.PositiveTime)) ↔ _
  simp only [mem_univ,mem_prod,true_and]

@[simp] theorem nativeSourceChart_target :
    (nativeSourceChart x d n hn R cap a₀ y₀).target =
      (rootTarget x d n R cap : Set Source) ×ˢ (univ : Set Completion.PositiveTime) := by
  let J := P053.OpenSubtypeDiffeomorph.product sourceModel 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (rootTarget x d n R cap)
      ⟨tubeForward x d n hn R cap a₀ y₀⟩)
    (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞).toPartialDiffeomorph
  change J.target ∩ J.symm ⁻¹' (univ : Set (rootTarget x d n R cap × Completion.PositiveTime)) = _
  rw [preimage_univ,inter_univ]
  change (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (rootTarget x d n R cap)
    ⟨tubeForward x d n hn R cap a₀ y₀⟩).target ×ˢ (univ : Set Completion.PositiveTime) = _
  rw [P053.OpenSubtypeDiffeomorph.inclusion_target]

def positiveTimeNonempty : Nonempty Completion.PositiveTime :=
  ⟨⟨1,by change (0 : ℝ) < 1; exact zero_lt_one⟩⟩

def boundaryInclusion :
    PartialDiffeomorph OutgoingNativeProductModel OutgoingNativeProductModel
      (fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) (OutgoingCylinder x d n) ∞ :=
  P053.OpenSubtypeDiffeomorph.product 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,BoundaryCoord)
      (fixedSheetBoundaryDomain x d n hn R cap a₀) ⟨y₀⟩)
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,ℝ) Completion.positiveTimeOpen positiveTimeNonempty)

@[simp] theorem boundaryInclusion_apply
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) :
    boundaryInclusion x d n hn R cap a₀ y₀ q = (q.1.val,q.2.val) := rfl

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)

def nativeLiftChart : PartialDiffeomorph OutgoingNativeProductModel 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) ∞ :=
  (nativeSourceChart x d n hn R cap a₀ y₀).trans H.chart

@[simp] theorem nativeLiftChart_apply
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) :
    nativeLiftChart x d n hn R cap a₀ y₀ S c b H q =
      fixedSheetLift x d n hn R cap a₀ S c b H q := rfl

@[simp] theorem nativeLiftChart_source :
    (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).source =
      fixedSheetLiftDomain x d n hn R cap a₀ S c b H := by
  change (nativeSourceChart x d n hn R cap a₀ y₀).source ∩
    fixedSheetProduct x d n hn R cap a₀ ⁻¹' H.chart.source = _
  rw [nativeSourceChart_source,univ_inter]
  rfl

@[simp] theorem nativeLiftChart_target :
    (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).target =
      H.chart.target ∩ H.chart.symm ⁻¹' (Prod.fst ⁻¹' (rootTarget x d n R cap : Set Source)) := by
  change H.chart.target ∩ H.chart.symm ⁻¹' (nativeSourceChart x d n hn R cap a₀ y₀).target = _
  rw [nativeSourceChart_target]
  ext z
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]

variable (ia : OutgoingChartIndex x d n hn × ℝ)

def parameter (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime :=
  (boundaryInclusion x d n hn R cap a₀ y₀).symm ((outgoingCylinderChartE4 x d n hn ia).symm z)

def coordinateChange : PartialDiffeomorph 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) ∞ :=
  (outgoingCylinderChartE4 x d n hn ia).symm.trans
    ((boundaryInclusion x d n hn R cap a₀ y₀).symm.trans
      (nativeLiftChart x d n hn R cap a₀ y₀ S c b H))

@[simp] theorem coordinateChange_apply (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    coordinateChange x d n hn R cap a₀ y₀ S c b H ia z =
      fixedSheetLift x d n hn R cap a₀ S c b H (parameter x d n hn R cap a₀ y₀ ia z) := rfl

theorem source_parameter (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) :
    parameter x d n hn R cap a₀ y₀ ia z ∈ fixedSheetLiftDomain x d n hn R cap a₀ S c b H := by
  have h : parameter x d n hn R cap a₀ y₀ ia z ∈
      (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).source := hz.2.2
  rw [nativeLiftChart_source] at h
  exact h

theorem parameter_readback (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) :
    (outgoingCylinderChartE4 x d n hn ia).symm z =
      ((parameter x d n hn R cap a₀ y₀ ia z).1.val,(parameter x d n hn R cap a₀ y₀ ia z).2.val) :=
  ((boundaryInclusion x d n hn R cap a₀ y₀).right_inv hz.2.1).symm

theorem image_native (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) :
    coordinateChange x d n hn R cap a₀ y₀ S c b H ia z ∈ H.chart.target :=
  H.chart.map_source (source_parameter x d n hn R cap a₀ y₀ S c b H ia z hz)

theorem time_gt_one (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) :
    1 < (parameter x d n hn R cap a₀ y₀ ia z).2.val :=
  H.source_time _ (source_parameter x d n hn R cap a₀ y₀ S c b H ia z hz)

theorem physical_square (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) :
    ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart
      (coordinateChange x d n hn R cap a₀ y₀ S c b H ia z) =
      ASDGeometry.openEndMap (d := d.disk) true
        ((parameter x d n hn R cap a₀ y₀ ia z).1.val.val.2,
          (parameter x d n hn R cap a₀ y₀ ia z).2) :=
by
  rw [coordinateChange_apply]
  exact fixedSheetLift_physical x d n hn R cap a₀ S c b H
    (parameter x d n hn R cap a₀ y₀ ia z)
    (source_parameter x d n hn R cap a₀ y₀ S c b H ia z hz)

#print axioms tubeDiffeomorph
#print axioms nativeLiftChart
#print axioms coordinateChange
#print axioms parameter_readback
#print axioms image_native
#print axioms time_gt_one
#print axioms physical_square
end P053.OutgoingNativeCoordinateChange
end


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace P053.OutgoingOriginalMetricChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product P037ActualNative P037OriginalProduct
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.OutgoingNativeCoordinateChange

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

/-- Nonemptiness is obtained from the actual original dense regular cap
and an existing boundary point; it is not another hypothesis. -/
def regularBoundaryNonempty : Nonempty (outgoingRegularBoundaryOpen x d n) := by
  let β := capAttachmentWidth x d
  have hβ : 0 < β := capAttachmentWidth_pos x d
  let t : outgoingSmallTime β := ⟨β/2,by
    change 0 < β/2 ∧ β/2 < β
    exact ⟨half_pos hβ,half_lt_self hβ⟩⟩
  letI : Nonempty (OutgoingBoundary x d n × outgoingSmallTime β) := ⟨(y₀.val,t)⟩
  obtain ⟨p,hp⟩ := (outgoingAccepted_regular_dense x d n hn β le_rfl).nonempty
  exact ⟨⟨p.1,hp⟩⟩

def regularInclusion :
    PartialDiffeomorph OutgoingNativeProductModel OutgoingNativeProductModel
      (outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (OutgoingCylinder x d n) ∞ :=
  P053.OpenSubtypeDiffeomorph.product 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,BoundaryCoord) (outgoingRegularBoundaryOpen x d n)
      (regularBoundaryNonempty x d n hn R cap a₀ y₀))
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,ℝ) Completion.positiveTimeOpen positiveTimeNonempty)

def regularParameter (ia : OutgoingChartIndex x d n hn × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    outgoingRegularBoundaryOpen x d n × Completion.PositiveTime :=
  (regularInclusion x d n hn R cap a₀ y₀).symm ((outgoingCylinderChartE4 x d n hn ia).symm z)

theorem regularInclusion_derivative (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
      (regularInclusion x d n hn R cap a₀ y₀) p =
      ContinuousLinearMap.id ℝ (BoundaryCoord × ℝ) := by
  change mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
    (Prod.map (Subtype.val : outgoingRegularBoundaryOpen x d n → OutgoingBoundary x d n)
      (Subtype.val : Completion.PositiveTime → ℝ)) p = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (I := 𝓘(ℝ,BoundaryCoord)) (n := ∞)
      (U := outgoingRegularBoundaryOpen x d n) _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
      (U := Completion.positiveTimeOpen) _).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity]
  apply ContinuousLinearMap.ext
  intro v
  rfl

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)
  (ia : OutgoingChartIndex x d n hn × ℝ)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)


local notation "F" => coordinateChange x d n hn R cap a₀ y₀ S c b H ia
local notation "Q" => parameter x d n hn R cap a₀ y₀ ia
local notation "i" => (Sum.inl c : OriginalNativeChart S)

def sourcePoint (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) : ASDGeometry.Complement S.completion :=
  outgoingSourcePoint x d n S (regularParameter x d n hn R cap a₀ y₀ ia z)

theorem parameter_regular (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (Q z).1.val ∈ outgoingRegularBoundaryOpen x d n := by
  intro hy
  apply hoff.2
  rw [show originalNativeProjection S i (F z) = _ from
    physical_square x d n hn R cap a₀ y₀ S c b H ia z hz]
  change ((Q z).1.val.val.2,(Q z).2) ∈
    Completion.outerOpenEnd d.disk ⁻¹' range (Completion.surfaceMap d.disk)
  rw [S.completion.outerOpenEnd_surface_preimage]
  exact hy

theorem regular_target (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (outgoingCylinderChartE4 x d n hn ia).symm z ∈ (regularInclusion x d n hn R cap a₀ y₀).target := by
  have htarget : (regularInclusion x d n hn R cap a₀ y₀).target =
      (outgoingRegularBoundaryOpen x d n : Set (OutgoingBoundary x d n)) ×ˢ
        (Completion.positiveTimeOpen : Set ℝ) := by
    simp only [regularInclusion,P053.OpenSubtypeDiffeomorph.product_target,
      P053.OpenSubtypeDiffeomorph.inclusion_target]
  rw [htarget,parameter_readback x d n hn R cap a₀ y₀ S c b H ia z hz]
  exact ⟨parameter_regular x d n hn R cap a₀ y₀ S c b H ia z hz hoff,(Q z).2.property⟩

theorem regular_readback (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (outgoingCylinderChartE4 x d n hn ia).symm z =
      ((regularParameter x d n hn R cap a₀ y₀ ia z).1.val,(regularParameter x d n hn R cap a₀ y₀ ia z).2.val) :=
  ((regularInclusion x d n hn R cap a₀ y₀).right_inv (regular_target x d n hn R cap a₀ y₀ S c b H ia z hz hoff)).symm

theorem regular_smoothAt (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    ContMDiffAt 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel ∞ (regularParameter x d n hn R cap a₀ y₀ ia) z :=
  (((regularInclusion x d n hn R cap a₀ y₀).symm.contMDiffOn_toFun _
    (regular_target x d n hn R cap a₀ y₀ S c b H ia z hz hoff)).contMDiffAt
      ((regularInclusion x d n hn R cap a₀ y₀).open_target.mem_nhds
        (regular_target x d n hn R cap a₀ y₀ S c b H ia z hz hoff))).comp z
    (((outgoingCylinderChartE4 x d n hn ia).symm.contMDiffOn_toFun _ hz.1).contMDiffAt
      ((outgoingCylinderChartE4 x d n hn ia).open_target.mem_nhds hz.1))

theorem regular_time (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) : 1 < (regularParameter x d n hn R cap a₀ y₀ ia z).2.val := by
  have h := (regular_readback x d n hn R cap a₀ y₀ S c b H ia z hz hoff).symm.trans
    (parameter_readback x d n hn R cap a₀ y₀ S c b H ia z hz)
  have ht : (regularParameter x d n hn R cap a₀ y₀ ia z).2.val = (Q z).2.val := congrArg Prod.snd h
  rw [ht]
  exact time_gt_one x d n hn R cap a₀ y₀ S c b H ia z hz

theorem physical_readback (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    originalNativeProjection S i (F z) = originalInclusion S (sourcePoint x d n hn R cap a₀ y₀ S ia z) := by
  have h := (regular_readback x d n hn R cap a₀ y₀ S c b H ia z hz hoff).symm.trans
    (parameter_readback x d n hn R cap a₀ y₀ S c b H ia z hz)
  have ht : (regularParameter x d n hn R cap a₀ y₀ ia z).2 = (Q z).2 := Subtype.ext (congrArg Prod.snd h)
  have hb : (regularParameter x d n hn R cap a₀ y₀ ia z).1.val = (Q z).1.val := congrArg Prod.fst h
  rw [show originalNativeProjection S i (F z) = _ from
    physical_square x d n hn R cap a₀ y₀ S c b H ia z hz,
    ← hb,← ht]
  rfl

theorem physical_germ (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (originalNativeProjection S i ∘ F) =ᶠ[𝓝 z]
      (originalInclusion S ∘ sourcePoint x d n hn R cap a₀ y₀ S ia) := by
  have hU : IsOpen ((F).source ∩ F ⁻¹' originalNativeOffAxisSet S i) :=
    (F).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (F).open_source
      (originalNativeOffAxisSet_open S i)
  filter_upwards [hU.mem_nhds ⟨hz,hoff⟩] with y hy
  exact physical_readback x d n hn R cap a₀ y₀ S c b H ia y hy.1 hy.2

theorem regular_derivative (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel (regularParameter x d n hn R cap a₀ y₀ ia) z =
      mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn ia).symm z := by
  have hU : IsOpen ((F).source ∩ F ⁻¹' originalNativeOffAxisSet S i) :=
    (F).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (F).open_source
      (originalNativeOffAxisSet_open S i)
  have he : ((regularInclusion x d n hn R cap a₀ y₀) ∘ regularParameter x d n hn R cap a₀ y₀ ia) =ᶠ[𝓝 z]
      (outgoingCylinderChartE4 x d n hn ia).symm := by
    filter_upwards [hU.mem_nhds ⟨hz,hoff⟩] with y hy
    exact (regular_readback x d n hn R cap a₀ y₀ S c b H ia y hy.1 hy.2).symm
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) (I' := OutgoingNativeProductModel)
  have hp := (regular_smoothAt x d n hn R cap a₀ y₀ S c b H ia z hz hoff).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt OutgoingNativeProductModel OutgoingNativeProductModel
      (regularInclusion x d n hn R cap a₀ y₀) (regularParameter x d n hn R cap a₀ y₀ ia z) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,BoundaryCoord)) (n := ∞)
      (U := outgoingRegularBoundaryOpen x d n)).prodMap
      (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
        (U := Completion.positiveTimeOpen))).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hr hp,regularInclusion_derivative x d n hn R cap a₀ y₀] at hd
  change mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel
    (regularParameter x d n hn R cap a₀ y₀ ia) z =
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel
      (outgoingCylinderChartE4 x d n hn ia).symm z at hd
  exact hd

theorem sourcePoint_derivative (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) (v : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z v =
      outgoingChartTangent x d n hn S (regularParameter x d n hn R cap a₀ y₀ ia z) ia z v := by
  have hp := (regular_smoothAt x d n hn R cap a₀ y₀ S c b H ia z hz hoff).mdifferentiableAt (by simp)
  have hs := (outgoingSourcePoint_smooth x d n hn S).mdifferentiableAt
    (x := regularParameter x d n hn R cap a₀ y₀ ia z) (by simp)
  change mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4)
    (outgoingSourcePoint x d n S ∘ regularParameter x d n hn R cap a₀ y₀ ia) z v = _
  rw [mfderiv_comp z hs hp,regular_derivative x d n hn R cap a₀ y₀ S c b H ia z hz hoff]
  rfl

theorem coordinateChange_originalPoint (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    originalNativePoint S i ⟨F z,hoff⟩ =
      outgoingSourcePoint x d n S (regularParameter x d n hn R cap a₀ y₀ ia z) :=
  P053.OriginalParameterTangent.point S i F (sourcePoint x d n hn R cap a₀ y₀ S ia) z hoff
    (physical_germ x d n hn R cap a₀ y₀ S c b H ia z hz hoff)

include hS in
/-- The derivative of the actual coordinate map is exactly the original
physical tangent comparison used by the all-slot metric theorem. -/
theorem coordinateChange_fderiv_eq_outgoingChange (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    fderiv ℝ F z =
      (P053OriginalProductMetric.outgoingChange x d n hn S hS anchor B i ⟨F z,hoff⟩
        (regularParameter x d n hn R cap a₀ y₀ ia z) (regular_time x d n hn R cap a₀ y₀ S c b H ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn R cap a₀ y₀ S c b H ia z hz hoff)).toContinuousLinearMap := by
  have hF := ((F).contMDiffOn_toFun _ hz).contMDiffAt ((F).open_source.mem_nhds hz)
  apply ContinuousLinearMap.ext
  intro v
  apply (originalNativeTangentEquiv S hS i ⟨F z,hoff⟩).injective
  have ht := P053.OriginalParameterTangent.tangent S i F (sourcePoint x d n hn R cap a₀ y₀ S ia) z
    (hF.contDiffAt.differentiableAt (by simp)) hoff
    (physical_germ x d n hn R cap a₀ y₀ S c b H ia z hz hoff) v
  change originalNativeTangent S i ⟨F z,hoff⟩ (fderiv ℝ F z v) =
    mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4) (sourcePoint x d n hn R cap a₀ y₀ S ia) z v at ht
  rw [sourcePoint_derivative x d n hn R cap a₀ y₀ S c b H ia z hz hoff v] at ht
  change originalNativeTangent S i ⟨F z,hoff⟩ (fderiv ℝ F z v) = _
  rw [ht]
  change outgoingChartTangent x d n hn S (regularParameter x d n hn R cap a₀ y₀ ia z) ia z v =
    originalNativeTangentEquiv S hS i ⟨F z,hoff⟩
      ((originalNativeTangentEquiv S hS i ⟨F z,hoff⟩).symm
        (outgoingChartTangentEquiv x d n hn S hS anchor B (regularParameter x d n hn R cap a₀ y₀ ia z)
          (regular_time x d n hn R cap a₀ y₀ S c b H ia z hz hoff) ia z hz.1
          (regular_readback x d n hn R cap a₀ y₀ S c b H ia z hz hoff) v))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

include hS in
theorem metric_offAxis (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) (v w : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor ia z v w := by
  have hF := ((F).contMDiffOn_toFun _ hz).contMDiffAt ((F).open_source.mem_nhds hz)
  have h := P053.OriginalParameterTangent.metric S i F (sourcePoint x d n hn R cap a₀ y₀ S ia) z
    (hF.contDiffAt.differentiableAt (by simp)) hoff
    (physical_germ x d n hn R cap a₀ y₀ S c b H ia z hz hoff) hS v w
  change originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
    S.metricData.metric.tensor (sourcePoint x d n hn R cap a₀ y₀ S ia z)
      (mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4)
        (sourcePoint x d n hn R cap a₀ y₀ S ia) z v)
      (mfderiv 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (𝓡 4)
        (sourcePoint x d n hn R cap a₀ y₀ S ia) z w) at h
  rw [sourcePoint_derivative x d n hn R cap a₀ y₀ S c b H ia z hz hoff v,
    sourcePoint_derivative x d n hn R cap a₀ y₀ S c b H ia z hz hoff w] at h
  exact h.trans (outgoingChartTangent_metric x d n hn S hS anchor B (regularParameter x d n hn R cap a₀ y₀ ia z)
    (regular_time x d n hn R cap a₀ y₀ S c b H ia z hz hoff) ia z
    (regular_readback x d n hn R cap a₀ y₀ S c b H ia z hz hoff) v w).symm

#print axioms regularInclusion_derivative
#print axioms physical_germ
#print axioms regular_derivative
#print axioms sourcePoint_derivative
#print axioms coordinateChange_originalPoint
#print axioms coordinateChange_fderiv_eq_outgoingChange
#print axioms metric_offAxis
end P053.OutgoingOriginalMetricChange
end


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OutgoingOriginalFullMetricChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product P037ActualNative
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.OutgoingNativeCoordinateChange P053.OutgoingOriginalMetricChange

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)
  (ia : OutgoingChartIndex x d n hn × ℝ)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "F" => coordinateChange x d n hn R cap a₀ y₀ S c b H ia
local notation "i" => (Sum.inl c : OriginalNativeChart S)
local notation "gC" => P037CylinderMetric.outgoingCylinder x d n hn S anchor B

theorem target_original : (F).target ⊆ originalNativeDomain S i := by
  intro q hq
  have h := H.target_uniform
    (image_native x d n hn R cap a₀ y₀ S c b H ia
      ((F).symm q) ((F).map_target hq))
  change F ((F).symm q) ∈ originalNativeDomain S i at h
  have he : F ((F).symm q) = q := (F).right_inv hq
  rw [he] at h
  exact h

include hS in
/-- Full native tensor equality, including the axis, from the actual
physical pullback on the original dense complement. -/
theorem metric (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ (F).source) (v w : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
    originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      (gC).tensor ia z v w := by
  have hsource : (F).source ⊆ (outgoingCylinderNativeAtlas x d n hn).domain ia := fun _ h => h.1
  have htarget := target_original x d n hn R cap a₀ y₀ S c b H ia
  have hF : ContDiffOn ℝ ∞ F (F).source := (F).contMDiffOn_toFun.contDiffOn
  have hDF := hF.continuousOn_fderiv_of_isOpen (F).open_source (by simp)
  have hI : ContinuousOn (F).symm (F).target := (F).symm.toOpenPartialHomeomorph.continuousOn
  have hD : ContinuousOn (fun q => fderiv ℝ F ((F).symm q)) (F).target :=
    hDF.comp hI (fun _ h => (F).map_target h)
  have hN : ContinuousOn (originalNativeMetricTensor S i) (F).target :=
    (originalNativeMetricTensor_smooth S hS i).continuousOn.mono htarget
  have hC : ContinuousOn (fun q => (gC).tensor ia ((F).symm q)) (F).target :=
    (((gC).smooth ia).continuousOn.mono hsource).comp hI (fun _ h => (F).map_target h)
  have hleft : ContinuousOn (fun q => originalNativeMetricTensor S i q
      (fderiv ℝ F ((F).symm q) v) (fderiv ℝ F ((F).symm q) w)) (F).target :=
    (hN.clm_apply (hD.clm_apply continuousOn_const)).clm_apply
      (hD.clm_apply continuousOn_const)
  have hright : ContinuousOn (fun q => (gC).tensor ia ((F).symm q) v w) (F).target :=
    (hC.clm_apply continuousOn_const).clm_apply continuousOn_const
  have he := originalNativeOpenSource_eqOn_of_offAxis S i (F).open_target htarget hleft hright
    (fun q hq => by
      have hqF : F ((F).symm q) = q := (F).right_inv hq.1
      have hqOff : F ((F).symm q) ∈ originalNativeOffAxisSet S i := hqF.symm ▸ hq.2
      have h := metric_offAxis x d n hn R cap a₀ y₀ S hS c b H ia anchor B
        ((F).symm q) ((F).map_target hq.1) hqOff v w
      rw [hqF] at h
      exact h)
  have h := he ((F).map_source hz)
  have hzF : (F).symm (F z) = z := (F).left_inv hz
  change originalNativeMetricTensor S i (F z)
    (fderiv ℝ F ((F).symm (F z)) v) (fderiv ℝ F ((F).symm (F z)) w) =
    (gC).tensor ia ((F).symm (F z)) v w at h
  rw [hzF] at h
  exact h

include hS in
/-- The actual full outgoing native Gram measure changes by the actual
coordinate map. No measure or density identity is an input. -/
theorem coordinate_density :
    Measure.map F
      (((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).restrict (F).source).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity (gC) ia z))) =
      ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))).restrict (F).target :=
  P053.MetricDensityChange.pushforward F ((gC).tensor ia) (originalNativeMetricTensor S i)
    (metric x d n hn R cap a₀ y₀ S hS c b H ia anchor B)

include hS in
/-- The unchanged original 1/n stays outside this genuine chart change
exactly once. Global quotient saturation is proved separately from the
actual deck fibres and is not inferred from local invertibility. -/
theorem coordinate_density_normalized :
    Measure.map F
      (ENNReal.ofReal ((n : ℝ)⁻¹) •
        (((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).restrict (F).source).withDensity
          (fun z => ENNReal.ofReal (I06956.metricDensity (gC) ia z)))) =
      ENNReal.ofReal ((n : ℝ)⁻¹) •
        ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
          (fun z => ENNReal.ofReal
            (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))).restrict (F).target :=
  P053.MetricDensityChange.pushforward_scaled F ((gC).tensor ia) (originalNativeMetricTensor S i)
    (metric x d n hn R cap a₀ y₀ S hS c b H ia anchor B) (ENNReal.ofReal ((n : ℝ)⁻¹))

#print axioms target_original
#print axioms metric
#print axioms coordinate_density
#print axioms coordinate_density_normalized
end P053.OutgoingOriginalFullMetricChange
end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OutgoingOriginalSaturatedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product P037ActualNative P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.OutgoingNativeCoordinateChange P053.OriginalSaturatedChartMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def rootNativeWindow : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ⟨(nativeLiftChart x d n hn R cap a₀ y₀ S c b H).target,
    (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).open_target⟩

def rootNativeCore : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  saturatedCore S (Sum.inl c) (rootNativeWindow x d n hn R cap a₀ y₀ S c b H)

theorem rootNativeWindow_original :
    (rootNativeWindow x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ⊆
      originalNativeDomain S (Sum.inl c) := by
  intro z hz
  have h : z ∈ H.chart.target ∩ H.chart.symm ⁻¹' (nativeSourceChart x d n hn R cap a₀ y₀).target := hz
  exact H.target_uniform h.1

/-- Every actual axis point in the outgoing root window remains in the
finite saturated open core. Only the original P003 rotation/deck law is
used, so no global inverse-base property of R is required. -/
theorem rootNativeCore_contains_axis (q : rootTarget x d n R cap)
    (t : Completion.PositiveTime) (haxis : q.val.2 = 0)
    (ht : (q.val,t) ∈ H.chart.source) :
    H.chart (q.val,t) ∈ rootNativeCore x d n hn R cap a₀ y₀ S c b H := by
  have hw : H.chart (q.val,t) ∈ rootNativeWindow x d n hn R cap a₀ y₀ S c b H := by
    change H.chart (q.val,t) ∈ (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).target
    rw [nativeLiftChart_target]
    refine ⟨H.chart.map_source ht,?_⟩
    change (H.chart.symm (H.chart (q.val,t))).1 ∈ rootTarget x d n R cap
    have he : H.chart.symm (H.chart (q.val,t)) = (q.val,t) := H.chart.left_inv ht
    rw [he]
    exact q.property
  apply saturatedCore_contains_fixed S (Sum.inl c)
    (rootNativeWindow x d n hn R cap a₀ y₀ S c b H) (H.chart (q.val,t)) hw
  intro g
  have hq : q.val = (q.val.1,(0 : E2)) := Prod.ext rfl haxis
  change originalNativeDeckLinear n g (H.chart (q.val,t)) = H.chart (q.val,t)
  rw [hq] at ht ⊢
  exact fullLift_axis_fixed S c true b H q.val.1 t ht g

include hS in
/-- The literal original full measure on this proved saturated open
outgoing footprint, with its one original covering normalization. -/
theorem root_native_measure :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart)
      (((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).restrict
        (rootNativeCore x d n hn R cap a₀ y₀ S c b H)).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))) =
      (originalFullMeasure S).restrict
        (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart ''
          (rootNativeCore x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))) :=
  saturatedCore_native_measure S hS (Sum.inl c)
    (rootNativeWindow x d n hn R cap a₀ y₀ S c b H)
    (rootNativeWindow_original x d n hn R cap a₀ y₀ S c b H)

#print axioms rootNativeCore
#print axioms rootNativeWindow_original
#print axioms rootNativeCore_contains_axis
#print axioms root_native_measure
end P053.OutgoingOriginalSaturatedMeasure
end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OutgoingOriginalProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceActualCapNormalCharts SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41ProductMeasure Geometry.GG41OutgoingPhysicalMeasure
open P037ActualNative P053CylinderMeasure
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.OutgoingNativeCoordinateChange
open P053.OutgoingOriginalSaturatedMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩

def nativeChart : PartialDiffeomorph OutgoingNativeProductModel 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (OutgoingCylinder x d n) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) ∞ :=
  (boundaryInclusion x d n hn R cap a₀ y₀).symm.trans
    (nativeLiftChart x d n hn R cap a₀ y₀ S c b H)

@[simp] theorem nativeChart_target :
    (nativeChart x d n hn R cap a₀ y₀ S c b H).target = rootNativeWindow x d n hn R cap a₀ y₀ S c b H := by
  have hb : (boundaryInclusion x d n hn R cap a₀ y₀).source = univ := by
    change (univ : Set (fixedSheetBoundaryDomain x d n hn R cap a₀)) ×ˢ
      (univ : Set Completion.PositiveTime) = univ
    simp only [univ_prod_univ]
  change (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).target ∩
    (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).symm ⁻¹'
      (boundaryInclusion x d n hn R cap a₀ y₀).source = _
  rw [hb,preimage_univ,inter_univ]
  rfl

include hS in
/-- All original translated cylinder charts, with the exact original
boundary measure and raw time measure, glue to the actual native measure
of the specified whole root sheet. -/
theorem native_chart_measure :
    Measure.map (nativeChart x d n hn R cap a₀ y₀ S c b H)
      (((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
        (nativeChart x d n hn R cap a₀ y₀ S c b H).source) =
      ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (rootNativeWindow x d n hn R cap a₀ y₀ S c b H) := by
  let E := nativeChart x d n hn R cap a₀ y₀ S c b H
  let μ := (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)
  let ν := (volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
    (fun z => ENNReal.ofReal
      (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))
  let ρ : (OutgoingChartIndex x d n hn × ℝ) → Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) := fun ia =>
    (volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
      (fun z => ENNReal.ofReal
        (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia z))
  have h := P053.PartialChartMeasureGlue.transport_of_chart_cover E.toOpenPartialHomeomorph
    (fun ia => (outgoingCylinderChartE4 x d n hn ia).toOpenPartialHomeomorph) μ ν ρ
    (fun p _ => by
      obtain ⟨j,hj⟩ := outgoingFixedBoundaryChart_cover x d n hn p.1
      refine ⟨(j,0),?_⟩
      change p ∈ (outgoingCylinderChartE4 x d n hn (j,0)).source
      rw [outgoingCylinderChartE4_source]
      exact ⟨hj,mem_univ _⟩)
    (fun ia => by
      have hm := outgoing_nativeChart_measure x d n hn S anchor B ia
      unfold P053.NativeChartMeasure.coordinateMeasure at hm
      have ho : (outgoingCylinderNativeAtlas x d n hn).order ia = 1 := rfl
      simp only [ho,Nat.cast_one,inv_one,one_mul] at hm
      change Measure.map (outgoingCylinderChartE4 x d n hn ia).symm
        (((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).restrict (outgoingCylinderChartE4 x d n hn ia).target).withDensity
          (fun z => ENNReal.ofReal
            (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia z))) =
        μ.restrict ((outgoingCylinderChartE4 x d n hn ia).symm '' (outgoingCylinderChartE4 x d n hn ia).target) at hm
      have himage : (outgoingCylinderChartE4 x d n hn ia).symm ''
          (outgoingCylinderChartE4 x d n hn ia).target =
          (outgoingCylinderChartE4 x d n hn ia).source :=
        (outgoingCylinderChartE4 x d n hn ia).symm.toOpenPartialHomeomorph.image_source_eq_target
      rw [himage] at hm
      change Measure.map (outgoingCylinderChartE4 x d n hn ia).symm
        (((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
          (fun z => ENNReal.ofReal
            (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) ia z))).restrict
              (outgoingCylinderChartE4 x d n hn ia).target) =
        μ.restrict (outgoingCylinderChartE4 x d n hn ia).source
      rw [restrict_withDensity (outgoingCylinderChartE4 x d n hn ia).open_target.measurableSet]
      exact hm)
    (fun ia => by
      change Measure.map (coordinateChange x d n hn R cap a₀ y₀ S c b H ia)
        ((ρ ia).restrict
          (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).source) =
        ν.restrict (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).target
      dsimp only [ρ]
      rw [restrict_withDensity
          (coordinateChange x d n hn R cap a₀ y₀ S c b H ia).open_source.measurableSet]
      exact P053.OutgoingOriginalFullMetricChange.coordinate_density x d n hn R cap a₀ y₀ S hS c b H ia anchor B)
  change Measure.map E (μ.restrict E.source) = ν.restrict (rootNativeWindow x d n hn R cap a₀ y₀ S c b H)
  change Measure.map E (μ.restrict E.source) = ν.restrict E.target at h
  rw [show E.target = rootNativeWindow x d n hn R cap a₀ y₀ S c b H from
    nativeChart_target x d n hn R cap a₀ y₀ S c b H] at h
  exact h

def physicalProjection (p : OutgoingCylinder x d n) : Completion.Ambient d.disk :=
  P053.OriginalDeepEndClock.rawEndMap d.disk true (p.1.val.2,p.2)

theorem nativeChart_physical (p : OutgoingCylinder x d n)
    (hp : p ∈ (nativeChart x d n hn R cap a₀ y₀ S c b H).source) :
    originalNativeProjection S (Sum.inl c) (nativeChart x d n hn R cap a₀ y₀ S c b H p) =
      physicalProjection x d n p := by
  let q := (boundaryInclusion x d n hn R cap a₀ y₀).symm p
  have hq : q ∈ fixedSheetLiftDomain x d n hn R cap a₀ S c b H := by
    have hh := hp.2
    change q ∈ (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p :=
    (boundaryInclusion x d n hn R cap a₀ y₀).right_inv hp.1
  have hb : q.1.val = p.1 := congrArg Prod.fst hread
  have htread : q.2.val = p.2 := congrArg Prod.snd hread
  change ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart
    (fixedSheetLift x d n hn R cap a₀ S c b H q) = _
  rw [fixedSheetLift_physical x d n hn R cap a₀ S c b H q hq]
  change ASDGeometry.openEndMap (d := d.disk) true (q.1.val.val.2,q.2) =
    ASDGeometry.openEndMap (d := d.disk) true
      (p.1.val.2,P053.OriginalDeepEndClock.positiveClock p.2)
  rw [hb]
  apply congrArg (fun t : Completion.PositiveTime =>
    ASDGeometry.openEndMap (d := d.disk) true (p.1.val.2,t))
  apply Subtype.ext
  have ht : 0 < p.2 := by
    rw [← htread]
    exact q.2.property
  exact htread.trans
    (P053.OriginalDeepEndClock.positiveClock_read p.2 ht).symm

theorem nativeChart_time (p : OutgoingCylinder x d n)
    (hp : p ∈ (nativeChart x d n hn R cap a₀ y₀ S c b H).source) : 1 < p.2 := by
  let q := (boundaryInclusion x d n hn R cap a₀ y₀).symm p
  have hq : q ∈ fixedSheetLiftDomain x d n hn R cap a₀ S c b H := by
    have hh := hp.2
    change q ∈ (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p :=
    (boundaryInclusion x d n hn R cap a₀ y₀).right_inv hp.1
  have h := H.source_time (fixedSheetProduct x d n hn R cap a₀ q) hq
  change 1 < q.2.val at h
  have ht : q.2.val = p.2 := congrArg Prod.snd hread
  rw [ht] at h
  exact h

def coreChart : OpenPartialHomeomorph (OutgoingCylinder x d n) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ((nativeChart x d n hn R cap a₀ y₀ S c b H).toOpenPartialHomeomorph.symm.restrOpen
    (rootNativeCore x d n hn R cap a₀ y₀ S c b H)
    (rootNativeCore x d n hn R cap a₀ y₀ S c b H).isOpen).symm

@[simp] theorem coreChart_apply (p : OutgoingCylinder x d n) :
    coreChart x d n hn R cap a₀ y₀ S c b H p = nativeChart x d n hn R cap a₀ y₀ S c b H p := rfl

@[simp] theorem coreChart_source :
    (coreChart x d n hn R cap a₀ y₀ S c b H).source =
      (nativeChart x d n hn R cap a₀ y₀ S c b H).source ∩
        nativeChart x d n hn R cap a₀ y₀ S c b H ⁻¹'
          (rootNativeCore x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) := rfl

@[simp] theorem coreChart_target :
    (coreChart x d n hn R cap a₀ y₀ S c b H).target =
      rootNativeCore x d n hn R cap a₀ y₀ S c b H := by
  change (nativeChart x d n hn R cap a₀ y₀ S c b H).target ∩
    (rootNativeCore x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) = _
  rw [nativeChart_target]
  exact inter_eq_right.mpr
    (P053.OriginalSaturatedChartMeasure.saturatedCore_subset S (Sum.inl c)
      (rootNativeWindow x d n hn R cap a₀ y₀ S c b H))

include hS in
theorem core_chart_measure :
    Measure.map (coreChart x d n hn R cap a₀ y₀ S c b H)
      (((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
        (coreChart x d n hn R cap a₀ y₀ S c b H).source) =
      ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (rootNativeCore x d n hn R cap a₀ y₀ S c b H) := by
  let E := nativeChart x d n hn R cap a₀ y₀ S c b H
  let U := rootNativeCore x d n hn R cap a₀ y₀ S c b H
  let μ := (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)
  have hsub : (U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ⊆ rootNativeWindow x d n hn R cap a₀ y₀ S c b H :=
    P053.OriginalSaturatedChartMeasure.saturatedCore_subset S (Sum.inl c) _
  change Measure.map E (μ.restrict (E.source ∩ E ⁻¹' (U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)))) = _
  rw [inter_comm]
  have hm := P053.PartialChartMeasureGlue.map_restrict_target E.toOpenPartialHomeomorph μ U U.isOpen
  change (Measure.map E (μ.restrict E.source)).restrict U =
    Measure.map E (μ.restrict (E ⁻¹' (U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ∩ E.source)) at hm
  rw [← hm]
  rw [show Measure.map E (μ.restrict E.source) = _ from
      native_chart_measure x d n hn R cap a₀ y₀ S hS c b H anchor B,
    Measure.restrict_restrict_of_subset hsub]

include hS in
theorem normalized_core_chart_measure :
    Measure.map (coreChart x d n hn R cap a₀ y₀ S c b H)
      ((ENNReal.ofReal ((n : ℝ)⁻¹) •
        (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
          (coreChart x d n hn R cap a₀ y₀ S c b H).source) =
      ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (rootNativeCore x d n hn R cap a₀ y₀ S c b H) := by
  rw [P053.MeasuredProjectionTransport.real_scaled_density _ _
    (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have h := P053.MeasuredProjectionTransport.scaled_coordinate
    (coreChart x d n hn R cap a₀ y₀ S c b H)
    ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ))
    ((volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
      (fun z => ENNReal.ofReal
        (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z)))
    (by simpa only [coreChart_target] using
      core_chart_measure x d n hn R cap a₀ y₀ S hS c b H anchor B)
    (ENNReal.ofReal ((n : ℝ)⁻¹))
  simpa only [coreChart_target] using h

include hS in
/-- Literal outgoing originalFullMeasure on a proved saturated native
axis neighborhood, under the unchanged original physical end map. -/
theorem physical_product_measure :
    Measure.map (physicalProjection x d n)
      ((ENNReal.ofReal ((n : ℝ)⁻¹) •
        (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
          (coreChart x d n hn R cap a₀ y₀ S c b H).source) =
      (originalFullMeasure S).restrict
        (originalNativeProjection S (Sum.inl c) ''
          (rootNativeCore x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))) := by
  let E := coreChart x d n hn R cap a₀ y₀ S c b H
  let U := rootNativeCore x d n hn R cap a₀ y₀ S c b H
  let ν := (volume : Measure (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
    (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
      NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))
  have htarget : E.target = U := coreChart_target x d n hn R cap a₀ y₀ S c b H
  have hdomain : E.target ⊆ originalNativeDomain S (Sum.inl c) := by
    rw [htarget]
    exact (P053.OriginalSaturatedChartMeasure.saturatedCore_subset S (Sum.inl c) _).trans
      (rootNativeWindow_original x d n hn R cap a₀ y₀ S c b H)
  have hπ : AEMeasurable (originalNativeProjection S (Sum.inl c)) (ν.restrict E.target) := by
    rw [show ν.restrict E.target = _ from restrict_withDensity E.open_target.measurableSet _]
    exact ((originalNativeProjection_continuous S (Sum.inl c)).mono hdomain).aemeasurable
      E.open_target.measurableSet |>.mono_ac (withDensity_absolutelyContinuous _ _)
  apply P053.MeasuredProjectionTransport.transport E
    (ENNReal.ofReal ((n : ℝ)⁻¹) •
      (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)) ν
    (originalNativeProjection S (Sum.inl c)) (physicalProjection x d n)
    ((originalFullMeasure S).restrict (originalNativeProjection S (Sum.inl c) '' (U : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))))
    (by simpa only [E,coreChart_target,U] using
      normalized_core_chart_measure x d n hn R cap a₀ y₀ S hS c b H anchor B)
    hπ (fun p hp => nativeChart_physical x d n hn R cap a₀ y₀ S c b H p hp.1)
  rw [htarget,show ν.restrict U = _ from restrict_withDensity U.isOpen.measurableSet _]
  exact root_native_measure x d n hn R cap a₀ y₀ S hS c b H

#print axioms nativeChart
#print axioms nativeChart_target
#print axioms native_chart_measure
#print axioms nativeChart_physical
#print axioms nativeChart_time
#print axioms coreChart_target
#print axioms core_chart_measure
#print axioms normalized_core_chart_measure
#print axioms physical_product_measure
end P053.OutgoingOriginalProductMeasure
end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OutgoingOriginalGlobalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open SourceActualCapNormalCharts SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Product
open Geometry.GG41 Geometry.GG41Original Geometry.GG41ProductMeasure Geometry.GG41OutgoingPhysicalMeasure
open P037ActualNative P053AuxiliaryQuotient P053OutgoingDeepEnd
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.OutgoingNativeCoordinateChange P053.OutgoingOriginalSaturatedMeasure
open P053.OutgoingOriginalProductMeasure P053.OriginalSaturatedChartMeasure
open P053.OriginalCyclicFibre

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x) (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

def boundaryProjection (p : OutgoingCylinder x d n) : UnitS3 × ℝ := (p.1.val.2,p.2)

theorem native_chart_boundary (p : OutgoingCylinder x d n)
    (hp : p ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).source) :
    nativeEndCoordinates S true c (coreChart x d n hn R cap a₀ y₀ S c b H p) =
      boundaryProjection x d n p := by
  change endCoordinates S.completion true
    (originalNativeProjection S (Sum.inl c) (nativeChart x d n hn R cap a₀ y₀ S c b H p)) = _
  rw [nativeChart_physical x d n hn R cap a₀ y₀ S c b H p hp.1]
  exact endCoordinates_rawEnd S.completion true _
    (lt_trans zero_lt_one (nativeChart_time x d n hn R cap a₀ y₀ S c b H p hp.1))

theorem nativeChart_axis_base (p : OutgoingCylinder x d n)
    (hp : p ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).source)
    (haxis : ASDGeometry.normalProjection (coreChart x d n hn R cap a₀ y₀ S c b H p) = 0) :
    p.1.val.2 ∈ range d.representative := by
  by_contra hnot
  let q := (boundaryInclusion x d n hn R cap a₀ y₀).symm p
  have hq : q ∈ fixedSheetLiftDomain x d n hn R cap a₀ S c b H := by
    have hh := hp.1.2
    change q ∈ (nativeLiftChart x d n hn R cap a₀ y₀ S c b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p :=
    (boundaryInclusion x d n hn R cap a₀ y₀).right_inv hp.1.1
  have hy : q.1.val ∈ outgoingRegularBoundaryOpen x d n := by
    change q.1.val.val.2 ∉ range d.representative
    have hb : q.1.val = p.1 := congrArg Prod.fst hread
    rw [hb]
    exact hnot
  have ho := fixedSheetLift_offAxis x d n hn R cap a₀ S c b H q hq hy
  have hnz := ((originalOffAxis_iff_normalProjection_ne_zero
    S.bundle (S.atlas.charts c)).mp ho).2
  exact hnz haxis

/-- The entire global outgoing boundary fibre lies in this finite
saturated native core. Axis fibres use the original cap's uniqueness. -/
theorem source_fibre_complete (p : OutgoingCylinder x d n)
    (hp : p ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).source)
    (q : OutgoingCylinder x d n)
    (he : boundaryProjection x d n q = boundaryProjection x d n p) :
    q ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).source := by
  let E := coreChart x d n hn R cap a₀ y₀ S c b H
  by_cases hreg : ASDGeometry.normalProjection (E p) ≠ 0
  · apply P053.PartialChartFibreExhaustion.source_fibre_complete E
      (boundaryProjection x d n) (nativeEndCoordinates S true c)
      (fun g z => originalNativeDeckLinear n g z)
      (fun g y => outgoingCylinderFiniteDiffeomorph x d n hn g y)
      (fun g z hz => by
        change z ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).target at hz
        rw [coreChart_target] at hz
        change originalNativeDeckLinear n g z ∈ (coreChart x d n hn R cap a₀ y₀ S c b H).target
        rw [coreChart_target]
        exact saturatedCore_deck S (Sum.inl c)
          (rootNativeWindow x d n hn R cap a₀ y₀ S c b H) g z hz)
      (fun g z _ => nativeEndCoordinates_deck S true c g z)
      (native_chart_boundary x d n hn R cap a₀ y₀ S c b H)
      (fun a b hab => outgoingCylinder_fibre x d n hn a b hab)
      p hp (original_deck_orbit_injective n hn (E p) hreg) q he
  · have hb := nativeChart_axis_base x d n hn R cap a₀ y₀ S c b H p hp (not_not.mp hreg)
    have ht := congrArg (fun r : UnitS3 × ℝ => r.2) he.symm
    change p.2 = q.2 at ht
    have heq : p = q := Prod.ext
      (outgoingBoundary_eq_of_axis_base x d n p.1 q.1 hb (congrArg Prod.fst he.symm))
      ht
    exact heq ▸ hp

theorem source_saturated :
    boundaryProjection x d n ⁻¹'
        (boundaryProjection x d n '' (coreChart x d n hn R cap a₀ y₀ S c b H).source) =
      (coreChart x d n hn R cap a₀ y₀ S c b H).source :=
  P053.PartialChartFibreExhaustion.saturation_of_fibre_complete _ _
    (source_fibre_complete x d n hn R cap a₀ y₀ S c b H)

theorem boundary_footprint_open :
    IsOpen (boundaryProjection x d n '' (coreChart x d n hn R cap a₀ y₀ S c b H).source) := by
  apply (outgoingCylinder_quotient x d n hn).isCoinducing.isOpen_preimage.mp
  change IsOpen (boundaryProjection x d n ⁻¹'
    (boundaryProjection x d n '' (coreChart x d n hn R cap a₀ y₀ S c b H).source))
  rw [source_saturated x d n hn R cap a₀ y₀ S c b H]
  exact (coreChart x d n hn R cap a₀ y₀ S c b H).open_source

theorem original_boundary_product :
    ((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
        (boundaryProjection x d n '' (coreChart x d n hn R cap a₀ y₀ S c b H).source) =
      Measure.map (boundaryProjection x d n)
        ((ENNReal.ofReal ((n : ℝ)⁻¹) •
          (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
            (coreChart x d n hn R cap a₀ y₀ S c b H).source) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  have hπb := (outgoingBoundaryPhysicalProjection_continuous x d n).measurable
  have hπ : Measurable (boundaryProjection x d n) :=
    (GG39bBoundaryDescent.outgoingProjection_continuous x d n).prodMap continuous_id |>.measurable
  have hnrm : (outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ) =
      Measure.map (boundaryProjection x d n)
        (ENNReal.ofReal ((n : ℝ)⁻¹) •
          (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)) := by
    rw [Measure.map_smul _ hπ.aemeasurable]
    rw [outgoingPhysicalBoundaryMeasure,normalizedCoverMeasure_prod n _ _ hπb]
    simp only [normalizedCoverMeasure,boundaryProjection,outgoingBoundaryPhysicalProjection,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn),ENNReal.ofReal_natCast]
    rfl
  rw [hnrm]
  exact P053.PartialChartFibreExhaustion.measure_restrict_image _ _ hπ _
    (boundary_footprint_open x d n hn R cap a₀ y₀ S c b H).measurableSet
    (source_fibre_complete x d n hn R cap a₀ y₀ S c b H)

include hS in
/-- The unchanged outgoing physical boundary measure and raw time push
to literal originalFullMeasure on the actual full-axis end footprint. -/
theorem original_physical_product :
    Measure.map (P053.OriginalDeepEndClock.rawEndMap d.disk true)
      (((outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)).restrict
        (boundaryProjection x d n '' (coreChart x d n hn R cap a₀ y₀ S c b H).source)) =
      (originalFullMeasure S).restrict
        (originalNativeProjection S (Sum.inl c) ''
          (rootNativeCore x d n hn R cap a₀ y₀ S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))) := by
  let U := (coreChart x d n hn R cap a₀ y₀ S c b H).source
  let μ := ENNReal.ofReal ((n : ℝ)⁻¹) •
    (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (volume : Measure ℝ)
  have hπ : Measurable (boundaryProjection x d n) :=
    (GG39bBoundaryDescent.outgoingProjection_continuous x d n).prodMap continuous_id |>.measurable
  have htime : boundaryProjection x d n '' U ⊆ (univ : Set UnitS3) ×ˢ Ioi (0 : ℝ) := by
    rintro y ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,lt_trans zero_lt_one
      (nativeChart_time x d n hn R cap a₀ y₀ S c b H p hp.1)⟩
  have hraw : AEMeasurable (P053.OriginalDeepEndClock.rawEndMap d.disk true)
      (Measure.map (boundaryProjection x d n) (μ.restrict U)) := by
    rw [← original_boundary_product x d n hn R cap a₀ y₀ S c b H anchor B]
    exact ((rawEndMap_continuousOn S.completion true).mono htime).aemeasurable
      (boundary_footprint_open x d n hn R cap a₀ y₀ S c b H).measurableSet
  rw [original_boundary_product x d n hn R cap a₀ y₀ S c b H anchor B,
    AEMeasurable.map_map_of_aemeasurable hraw hπ.aemeasurable]
  exact physical_product_measure x d n hn R cap a₀ y₀ S hS c b H anchor B

#print axioms native_chart_boundary
#print axioms nativeChart_axis_base
#print axioms source_fibre_complete
#print axioms source_saturated
#print axioms boundary_footprint_open
#print axioms original_boundary_product
#print axioms original_physical_product
end P053.OutgoingOriginalGlobalFibre
end
