import Lean.Elab.Command
import P053IncomingNativeTubeScalar
import P053OpenSubtypeDiffeomorph
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
import P037ActualCylinderNativeAtlases
import KnotHolonomy.P002I02.OriginalNativeMetric
import P053OriginalMeasureGeometry
import P053OriginalProductTangentMetric
import P053MetricDensityChange
import P053PartialChartMeasureGlue
import P053CylinderChartMeasure
import P053MeasuredProjectionTransport
import P053OriginalCyclicFibre

open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameRoot001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootTube001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001

/- Consolidated original draft: P053IncomingRootProductCoordinates.lean; source SHA-256 8080d1127d43b29e5eb8b4044c7077582c0f5efd60738ca11d31ca5bfd5f18c0.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! The actual incoming root-sphere diffeomorphism with the original time
coordinate. Its inverse gives a specified full native sheet, and the
commuting square is the original degree-n physical projection. Neither
the inverse nor its multiplicity is introduced as a new hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace P053.IncomingRootProductCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingRootTube001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 P053NativeTubeScalar
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualNormalIsometry BoundaryNativeRotationDomain

variable (n : ℕ) (hn : 0 < n) (circle : Circle)

/-- The actual P015 diffeomorphism, with the time factor unchanged. -/
def productDiffeomorph :
    (incomingRootTubeDomain circle × Completion.PositiveTime)
      ≃ₘ⟮fullEndModel, SphereTimeModel⟯
    (incomingRootSphereImage circle × Completion.PositiveTime) :=
  (incomingRootSphereDiffeomorph n hn circle).prodCongr
    (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞)

def nativeSource (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    fullEndSource :=
  (((incomingRootSphereDiffeomorph n hn circle).symm q.1).val,q.2)

theorem nativeSource_smooth :
    ContMDiff SphereTimeModel fullEndModel ∞ (nativeSource n hn circle) := by
  have h := (contMDiff_subtype_val (n := ∞) (U := incomingRootTubeDomain circle)).comp
    (incomingRootSphereDiffeomorph n hn circle).symm.contMDiff_toFun
  exact h.prodMap contMDiff_id

theorem nativeSource_injective : Injective (nativeSource n hn circle) := by
  intro p q hpq
  have hroot : (incomingRootSphereDiffeomorph n hn circle).symm p.1 =
      (incomingRootSphereDiffeomorph n hn circle).symm q.1 :=
    Subtype.ext (congrArg Prod.fst hpq)
  exact Prod.ext ((incomingRootSphereDiffeomorph n hn circle).symm.injective hroot)
    (congrArg (fun r : fullEndSource => r.2) hpq)

@[simp] theorem nativeSource_time
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    (nativeSource n hn circle q).2 = q.2 := rfl

theorem nativeSource_root
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    (nativeSource n hn circle q).1 ∈ incomingRootTubeDomain circle :=
  ((incomingRootSphereDiffeomorph n hn circle).symm q.1).property

def rootTubeNonempty : Nonempty (incomingRootTubeDomain circle) := by
  refine ⟨⟨(circle,0),?_⟩⟩
  apply (incomingRootTubeDomain_iff circle _).mpr
  exact ⟨by simpa only [norm_zero] using tubeRadius_pos unknotRepresentative,
    incomingCircleRootDomain_center circle⟩

/-- The same inverse sheet is a genuine partial diffeomorphism onto the
open native tube with its unchanged time factor. -/
def nativeSourceChart :
    PartialDiffeomorph SphereTimeModel fullEndModel
      (incomingRootSphereImage circle × Completion.PositiveTime) fullEndSource ∞ :=
  (productDiffeomorph n hn circle).symm.toPartialDiffeomorph.trans
    (P053.OpenSubtypeDiffeomorph.product sourceModel 𝓘(ℝ,ℝ)
      (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (incomingRootTubeDomain circle)
        (rootTubeNonempty circle))
      (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞).toPartialDiffeomorph)

@[simp] theorem nativeSourceChart_apply
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    nativeSourceChart n hn circle q = nativeSource n hn circle q := rfl

@[simp] theorem nativeSourceChart_source :
    (nativeSourceChart n hn circle).source = univ := by
  ext q
  change (q ∈ (univ : Set (incomingRootSphereImage circle × Completion.PositiveTime)) ∧
    (productDiffeomorph n hn circle).symm q ∈
      (univ : Set (incomingRootTubeDomain circle)) ×ˢ (univ : Set Completion.PositiveTime)) ↔ _
  simp only [mem_univ,mem_prod,true_and]

@[simp] theorem nativeSourceChart_target :
    (nativeSourceChart n hn circle).target =
      (incomingRootTubeDomain circle : Set Source) ×ˢ (univ : Set Completion.PositiveTime) := by
  let J := P053.OpenSubtypeDiffeomorph.product sourceModel 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (incomingRootTubeDomain circle)
      (rootTubeNonempty circle))
    (Diffeomorph.refl 𝓘(ℝ,ℝ) Completion.PositiveTime ∞).toPartialDiffeomorph
  change J.target ∩ J.symm ⁻¹' (univ : Set (incomingRootTubeDomain circle × Completion.PositiveTime)) = _
  rw [preimage_univ,inter_univ]
  change (P053.OpenSubtypeDiffeomorph.inclusion sourceModel (incomingRootTubeDomain circle)
    (rootTubeNonempty circle)).target ×ˢ (univ : Set Completion.PositiveTime) = _
  rw [P053.OpenSubtypeDiffeomorph.inclusion_target]

/-- The inverse root sheet commutes with the original branched projection. -/
theorem nativeSource_projection
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    tubeMap unknotRepresentative
      ((nativeSource n hn circle q).1.1,
        coverMap n (nativeSource n hn circle q).1.2) =
      incomingNativeSphereMap n q.1.val := by
  have h := incoming_root_projection_readback n hn circle
    ((incomingRootSphereDiffeomorph n hn circle).symm q.1)
  change incomingNativeSphereMap n
    ((incomingRootSphereDiffeomorph n hn circle)
      ((incomingRootSphereDiffeomorph n hn circle).symm q.1)).val = _ at h
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
  (b : normalBase) (H : FullLift G C false n b)

def nativeLift (q : incomingRootSphereImage circle × Completion.PositiveTime) : Model 4 :=
  H.chart (nativeSource n hn circle q)

def nativeLiftDomain : Set (incomingRootSphereImage circle × Completion.PositiveTime) :=
  nativeSource n hn circle ⁻¹' H.chart.source

/-- This actual chart supplies both inverse and Jacobian for measure
transport; it is assembled from the original P015 and P003 maps. -/
def nativeLiftChart :
    PartialDiffeomorph SphereTimeModel 𝓘(ℝ,Model 4)
      (incomingRootSphereImage circle × Completion.PositiveTime) (Model 4) ∞ :=
  (nativeSourceChart n hn circle).trans H.chart

@[simp] theorem nativeLiftChart_apply
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    nativeLiftChart n hn circle G C b H q = nativeLift n hn circle G C b H q := rfl

@[simp] theorem nativeLiftChart_source :
    (nativeLiftChart n hn circle G C b H).source = nativeLiftDomain n hn circle G C b H := by
  change (nativeSourceChart n hn circle).source ∩
    nativeSource n hn circle ⁻¹' H.chart.source = _
  rw [nativeSourceChart_source,univ_inter]
  rfl

@[simp] theorem nativeLiftChart_target :
    (nativeLiftChart n hn circle G C b H).target =
      H.chart.target ∩ H.chart.symm ⁻¹' (Prod.fst ⁻¹' (incomingRootTubeDomain circle : Set Source)) := by
  change H.chart.target ∩ H.chart.symm ⁻¹' (nativeSourceChart n hn circle).target = _
  rw [nativeSourceChart_target]
  ext z
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]

theorem nativeLiftDomain_open : IsOpen (nativeLiftDomain n hn circle G C b H) :=
  H.chart.open_source.preimage (nativeSource_smooth n hn circle).continuous

theorem nativeLift_smooth :
    ContMDiffOn SphereTimeModel 𝓘(ℝ,Model 4) ∞
      (nativeLift n hn circle G C b H) (nativeLiftDomain n hn circle G C b H) :=
  H.chart.contMDiffOn_toFun.comp (nativeSource_smooth n hn circle).contMDiffOn
    (fun _ h => h)

theorem nativeLift_injective :
    InjOn (nativeLift n hn circle G C b H) (nativeLiftDomain n hn circle G C b H) := by
  intro p hp q hq hpq
  exact nativeSource_injective n hn circle (H.chart.injOn hp hq hpq)

/-- Original physical commutation at every point of this genuine sheet,
including the axis; the full lift itself proves that the time is > 1. -/
theorem nativeLift_physical
    (q : incomingRootSphereImage circle × Completion.PositiveTime)
    (hq : q ∈ nativeLiftDomain n hn circle G C b H) :
    ASDGeometry.uniformizingMap G n C (nativeLift n hn circle G C b H q) =
      ASDGeometry.openEndMap (d := d) false (incomingNativeSphereMap n q.1.val,q.2) := by
  rw [nativeLift,H.physical_square _ hq]
  change ASDGeometry.openEndMap (d := d) false
    (tubeMap unknotRepresentative
      ((nativeSource n hn circle q).1.1,coverMap n (nativeSource n hn circle q).1.2),
      (nativeSource n hn circle q).2) = _
  rw [nativeSource_projection,nativeSource_time]

theorem nativeLift_time
    (q : incomingRootSphereImage circle × Completion.PositiveTime)
    (hq : q ∈ nativeLiftDomain n hn circle G C b H) : 1 < q.2.val :=
  H.source_time (nativeSource n hn circle q) hq

theorem nativeLift_inverse
    (q : incomingRootSphereImage circle × Completion.PositiveTime)
    (hq : q ∈ nativeLiftDomain n hn circle G C b H) :
    H.chart.symm (nativeLift n hn circle G C b H q) = nativeSource n hn circle q :=
  H.chart.left_inv hq

#print axioms productDiffeomorph
#print axioms nativeSource_smooth
#print axioms nativeSource_injective
#print axioms nativeSource_projection
#print axioms nativeSourceChart
#print axioms nativeLiftChart
#print axioms nativeLiftDomain_open
#print axioms nativeLift_smooth
#print axioms nativeLift_injective
#print axioms nativeLift_physical
#print axioms nativeLift_time
#print axioms nativeLift_inverse
end P053.IncomingRootProductCoordinates

end -- original top-level noncomputable section

/- Consolidated original draft: P053IncomingNativeCoordinateChange.lean; source SHA-256 45340d7fa564cab49e6b5ad8a5ee881a54f7eed2adb79791ca5e02af4217eab2.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! The genuine four-dimensional coordinate change from each original
incoming cylinder chart to an actual P003 full native lift. The map is a
composition of actual partial diffeomorphisms, and its physical square
retains the original incoming n-fold boundary projection. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace P053.IncomingNativeCoordinateChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingRootTube001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 Geometry.GG41Original P037ActualNative
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.IncomingRootProductCoordinates

variable (n : ℕ) (hn : 0 < n) (circle : Circle)

def sphereImageNonempty : Nonempty (incomingRootSphereImage circle) :=
  ⟨incomingRootSphereDiffeomorph n hn circle (Classical.choice (rootTubeNonempty circle))⟩

def positiveTimeNonempty : Nonempty Completion.PositiveTime :=
  ⟨⟨1,by change (0 : ℝ) < 1; exact zero_lt_one⟩⟩

def boundaryInclusion :
    PartialDiffeomorph SphereTimeModel SphereTimeModel
      (incomingRootSphereImage circle × Completion.PositiveTime) (IncomingBoundary × ℝ) ∞ :=
  P053.OpenSubtypeDiffeomorph.product (𝓡 3) 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion (𝓡 3) (incomingRootSphereImage circle)
      (sphereImageNonempty n hn circle))
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,ℝ) Completion.positiveTimeOpen
      positiveTimeNonempty)

@[simp] theorem boundaryInclusion_apply
    (q : incomingRootSphereImage circle × Completion.PositiveTime) :
    boundaryInclusion n hn circle q = (q.1.val,q.2.val) := rfl

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
  (b : normalBase) (H : FullLift G C false n b)
  (ia : IncomingChartIndex × ℝ)

def parameter (z : Model 4) : incomingRootSphereImage circle × Completion.PositiveTime :=
  (boundaryInclusion n hn circle).symm ((incomingCylinderChartE4 ia).symm z)

/-- The actual Euclidean coordinate change used in the Jacobian theorem. -/
def coordinateChange : PartialDiffeomorph 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4)
    (Model 4) (Model 4) ∞ :=
  (incomingCylinderChartE4 ia).symm.trans
    ((boundaryInclusion n hn circle).symm.trans (nativeLiftChart n hn circle G C b H))

@[simp] theorem coordinateChange_apply (z : Model 4) :
    coordinateChange n hn circle G C b H ia z =
      nativeLift n hn circle G C b H (parameter n hn circle ia z) := rfl

theorem source_cylinder (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    z ∈ (incomingCylinderChartE4 ia).target := hz.1

theorem source_parameter (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    parameter n hn circle ia z ∈ nativeLiftDomain n hn circle G C b H := by
  have h := hz.2.2
  change parameter n hn circle ia z ∈ (nativeLiftChart n hn circle G C b H).source at h
  rw [nativeLiftChart_source] at h
  exact h

theorem parameter_readback (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    (incomingCylinderChartE4 ia).symm z =
      ((parameter n hn circle ia z).1.val,(parameter n hn circle ia z).2.val) :=
  ((boundaryInclusion n hn circle).right_inv hz.2.1).symm

theorem image_native (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    coordinateChange n hn circle G C b H ia z ∈ H.chart.target :=
  H.chart.map_source (source_parameter n hn circle G C b H ia z hz)

theorem time_gt_one (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    1 < (parameter n hn circle ia z).2.val :=
  nativeLift_time n hn circle G C b H _ (source_parameter n hn circle G C b H ia z hz)

theorem physical_square (z : Model 4)
    (hz : z ∈ (coordinateChange n hn circle G C b H ia).source) :
    ASDGeometry.uniformizingMap G n C (coordinateChange n hn circle G C b H ia z) =
      ASDGeometry.openEndMap (d := d) false
        (incomingNativeSphereMap n (parameter n hn circle ia z).1.val,
          (parameter n hn circle ia z).2) := by
  rw [coordinateChange_apply]
  exact nativeLift_physical n hn circle G C b H _
    (source_parameter n hn circle G C b H ia z hz)

theorem smooth :
    ContDiffOn ℝ ∞ (coordinateChange n hn circle G C b H ia)
      (coordinateChange n hn circle G C b H ia).source :=
  (coordinateChange n hn circle G C b H ia).contMDiffOn_toFun.contDiffOn

theorem inverse_smooth :
    ContDiffOn ℝ ∞ (coordinateChange n hn circle G C b H ia).symm
      (coordinateChange n hn circle G C b H ia).target :=
  (coordinateChange n hn circle G C b H ia).contMDiffOn_invFun.contDiffOn

#print axioms coordinateChange
#print axioms parameter_readback
#print axioms image_native
#print axioms time_gt_one
#print axioms physical_square
#print axioms smooth
#print axioms inverse_smooth
end P053.IncomingNativeCoordinateChange

end -- original top-level noncomputable section

/- Consolidated original draft: P053IncomingOriginalMetricChange.lean; source SHA-256 58ba350c34714f869374a29e7cc653f96ffdd5d57b6846978c71299cfffda79a.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! Actual original metric readback for the specified incoming four
dimensional coordinate change. The regular parameter is the inverse of
the actual open inclusion. Physical commutation and its differentiated
two slots are proved from that same map; no tangent or metric comparison
is supplied by a caller. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace P053.IncomingOriginalMetricChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 Geometry.GG41Original P037ActualNative P037OriginalProduct
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.IncomingNativeCoordinateChange

def regularInclusion :
    PartialDiffeomorph SphereTimeModel SphereTimeModel
      (Complement unknotRepresentative × Completion.PositiveTime) (IncomingBoundary × ℝ) ∞ :=
  P053.OpenSubtypeDiffeomorph.product (𝓡 3) 𝓘(ℝ,ℝ)
    (P053.OpenSubtypeDiffeomorph.inclusion (𝓡 3) (complementOpen unknotRepresentative)
      (complement_nonempty unknotRepresentative))
    (P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,ℝ) Completion.positiveTimeOpen positiveTimeNonempty)

def regularParameter (ia : IncomingChartIndex × ℝ) (z : Model 4) :
    Complement unknotRepresentative × Completion.PositiveTime :=
  regularInclusion.symm ((incomingCylinderChartE4 ia).symm z)

theorem regularInclusion_derivative (p : Complement unknotRepresentative × Completion.PositiveTime) :
    mfderiv SphereTimeModel SphereTimeModel regularInclusion p =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by
  change mfderiv SphereTimeModel SphereTimeModel
    (Prod.map (Subtype.val : Complement unknotRepresentative → IncomingBoundary)
      (Subtype.val : Completion.PositiveTime → ℝ)) p = _
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) (U := complementOpen unknotRepresentative) _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) (U := Completion.positiveTimeOpen) _).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity]
  ext v <;> rfl

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (ia : IncomingChartIndex × ℝ)

variable [NeZero n]

local notation "F" => coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia
local notation "Q" => parameter n hn circle ia
local notation "i" => (Sum.inl c : OriginalNativeChart S)

def sourcePoint (z : Model 4) : ASDGeometry.Complement S.completion :=
  incomingSourcePoint x d n S (regularParameter ia z)

theorem parameter_regular (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (Q z).1.val ∉ range unknotRepresentative := by
  have hd : ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart (F z) ∈
      range (Completion.surfaceMap d.disk) ↔ (Q z).1.val ∈ range unknotRepresentative := by
    rw [physical_square n hn circle S.completion (S.atlas.charts c).chart b H ia z hz]
    have h := KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification.actualEndDiffeomorph_divisor_iff
      S.completion false (incomingNativeSphereMap n (Q z).1.val,(Q z).2)
    rw [KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification.actualEndDiffeomorph_apply_val] at h
    change ASDGeometry.openEndMap false (incomingNativeSphereMap n (Q z).1.val,(Q z).2) ∈
      range (Completion.surfaceMap d.disk) ↔
      incomingNativeSphereMap n (Q z).1.val ∈ range unknotRepresentative at h
    exact h.trans
      (KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n _)
  exact fun h => hoff.2 (hd.mpr h)

theorem regular_target (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (incomingCylinderChartE4 ia).symm z ∈ regularInclusion.target := by
  rw [regularInclusion, P053.OpenSubtypeDiffeomorph.product_target,
    P053.OpenSubtypeDiffeomorph.inclusion_target, P053.OpenSubtypeDiffeomorph.inclusion_target]
  rw [parameter_readback n hn circle S.completion (S.atlas.charts c).chart b H ia z hz]
  exact ⟨parameter_regular x d n hn S c b H circle ia z hz hoff,(Q z).2.property⟩

theorem regular_readback (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (incomingCylinderChartE4 ia).symm z =
      ((regularParameter ia z).1.val,(regularParameter ia z).2.val) :=
  (regularInclusion.right_inv (regular_target x d n hn S c b H circle ia z hz hoff)).symm

theorem regular_smoothAt (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    ContMDiffAt 𝓘(ℝ,Model 4) SphereTimeModel ∞ (regularParameter ia) z :=
  ((regularInclusion.symm.contMDiffOn_toFun _
    (regular_target x d n hn S c b H circle ia z hz hoff)).contMDiffAt
      (regularInclusion.open_target.mem_nhds
        (regular_target x d n hn S c b H circle ia z hz hoff))).comp z
    (((incomingCylinderChartE4 ia).symm.contMDiffOn_toFun _ hz.1).contMDiffAt
      ((incomingCylinderChartE4 ia).open_target.mem_nhds hz.1))

theorem regular_time (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) : 1 < (regularParameter ia z).2.val := by
  have h := (regular_readback x d n hn S c b H circle ia z hz hoff).symm.trans
    (parameter_readback n hn circle S.completion (S.atlas.charts c).chart b H ia z hz)
  have ht : (regularParameter ia z).2.val = (Q z).2.val := congrArg Prod.snd h
  rw [ht]
  exact time_gt_one n hn circle S.completion (S.atlas.charts c).chart b H ia z hz

theorem physical_readback (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    originalNativeProjection S i (F z) = originalInclusion S (sourcePoint x d n S ia z) := by
  have h := (regular_readback x d n hn S c b H circle ia z hz hoff).symm.trans
    (parameter_readback n hn circle S.completion (S.atlas.charts c).chart b H ia z hz)
  have ht : (regularParameter ia z).2 = (Q z).2 := Subtype.ext (congrArg Prod.snd h)
  have hb : (regularParameter ia z).1.val = (Q z).1.val := congrArg Prod.fst h
  rw [show originalNativeProjection S i (F z) = _ from
    physical_square n hn circle S.completion (S.atlas.charts c).chart b H ia z hz,
    ← hb,← ht]
  rfl

theorem physical_germ (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    (originalNativeProjection S i ∘ F) =ᶠ[𝓝 z]
      (originalInclusion S ∘ sourcePoint x d n S ia) := by
  have hU : IsOpen ((F).source ∩ F ⁻¹' originalNativeOffAxisSet S i) :=
    (F).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (F).open_source
      (originalNativeOffAxisSet_open S i)
  filter_upwards [hU.mem_nhds ⟨hz,hoff⟩] with y hy
  exact physical_readback x d n hn S c b H circle ia y hy.1 hy.2

theorem regular_derivative (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (regularParameter ia) z =
      mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z := by
  have hU : IsOpen ((F).source ∩ F ⁻¹' originalNativeOffAxisSet S i) :=
    (F).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (F).open_source
      (originalNativeOffAxisSet_open S i)
  have he : (regularInclusion ∘ regularParameter ia) =ᶠ[𝓝 z]
      (incomingCylinderChartE4 ia).symm := by
    filter_upwards [hU.mem_nhds ⟨hz,hoff⟩] with y hy
    exact (regular_readback x d n hn S c b H circle ia y hy.1 hy.2).symm
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := SphereTimeModel)
  have hp := (regular_smoothAt x d n hn S c b H circle ia z hz hoff).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt SphereTimeModel SphereTimeModel regularInclusion (regularParameter ia z) :=
    ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := complementOpen unknotRepresentative)).prodMap
      (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞) (U := Completion.positiveTimeOpen))).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hr hp,regularInclusion_derivative] at hd
  change mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (regularParameter ia) z =
    mfderiv 𝓘(ℝ,Model 4) SphereTimeModel (incomingCylinderChartE4 ia).symm z at hd
  exact hd

theorem sourcePoint_derivative (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) (v : Model 4) :
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (sourcePoint x d n S ia) z v =
      incomingChartTangent x d n S (regularParameter ia z) ia z v := by
  have hp := (regular_smoothAt x d n hn S c b H circle ia z hz hoff).mdifferentiableAt (by simp)
  have hs := (incomingSourcePoint_smooth x d n S).mdifferentiableAt
    (x := regularParameter ia z) (by simp)
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
    (incomingSourcePoint x d n S ∘ regularParameter ia) z v = _
  rw [mfderiv_comp z hs hp,regular_derivative x d n hn S c b H circle ia z hz hoff]
  rfl

theorem coordinateChange_originalPoint (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    originalNativePoint S i ⟨F z,hoff⟩ =
      incomingSourcePoint x d n S (regularParameter ia z) :=
  P053.OriginalParameterTangent.point S i F (sourcePoint x d n S ia) z hoff
    (physical_germ x d n hn S c b H circle ia z hz hoff)

include hS in
/-- The derivative of the actual coordinate map is exactly the original
physical tangent comparison used by the all-slot metric theorem. -/
theorem coordinateChange_fderiv_eq_incomingChange (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) :
    fderiv ℝ F z =
      (P053OriginalProductMetric.incomingChange x d n hn S hS i ⟨F z,hoff⟩
        (regularParameter ia z) (regular_time x d n hn S c b H circle ia z hz hoff)
        ia z hz.1 (regular_readback x d n hn S c b H circle ia z hz hoff)).toContinuousLinearMap := by
  have hF := ((F).contMDiffOn_toFun _ hz).contMDiffAt ((F).open_source.mem_nhds hz)
  apply ContinuousLinearMap.ext
  intro v
  apply (originalNativeTangentEquiv S hS i ⟨F z,hoff⟩).injective
  have ht := P053.OriginalParameterTangent.tangent S i F (sourcePoint x d n S ia) z
    (hF.contDiffAt.differentiableAt (by simp)) hoff
    (physical_germ x d n hn S c b H circle ia z hz hoff) v
  change originalNativeTangent S i ⟨F z,hoff⟩ (fderiv ℝ F z v) =
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (sourcePoint x d n S ia) z v at ht
  rw [sourcePoint_derivative x d n hn S c b H circle ia z hz hoff v] at ht
  change originalNativeTangent S i ⟨F z,hoff⟩ (fderiv ℝ F z v) = _
  rw [ht]
  change incomingChartTangent x d n S (regularParameter ia z) ia z v =
    originalNativeTangentEquiv S hS i ⟨F z,hoff⟩
      ((originalNativeTangentEquiv S hS i ⟨F z,hoff⟩).symm
        (incomingChartTangentEquiv x d n hn S hS (regularParameter ia z)
          (regular_time x d n hn S c b H circle ia z hz hoff) ia z hz.1
          (regular_readback x d n hn S c b H circle ia z hz hoff) v))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

include hS in
theorem metric_offAxis (z : Model 4) (hz : z ∈ (F).source)
    (hoff : F z ∈ originalNativeOffAxisSet S i) (v w : Model 4) :
    originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z v w := by
  have hF := ((F).contMDiffOn_toFun _ hz).contMDiffAt ((F).open_source.mem_nhds hz)
  have h := P053.OriginalParameterTangent.metric S i F (sourcePoint x d n S ia) z
    (hF.contDiffAt.differentiableAt (by simp)) hoff
    (physical_germ x d n hn S c b H circle ia z hz hoff) hS v w
  change originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
    S.metricData.metric.tensor (sourcePoint x d n S ia z)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (sourcePoint x d n S ia) z v)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (sourcePoint x d n S ia) z w) at h
  rw [sourcePoint_derivative x d n hn S c b H circle ia z hz hoff v,
    sourcePoint_derivative x d n hn S c b H circle ia z hz hoff w] at h
  exact h.trans (incomingChartTangent_metric x d n hn S hS (regularParameter ia z)
    (regular_time x d n hn S c b H circle ia z hz hoff) ia z
    (regular_readback x d n hn S c b H circle ia z hz hoff) v w).symm

#print axioms regularInclusion_derivative
#print axioms physical_germ
#print axioms regular_derivative
#print axioms sourcePoint_derivative
#print axioms coordinateChange_originalPoint
#print axioms coordinateChange_fderiv_eq_incomingChange
#print axioms metric_offAxis
end P053.IncomingOriginalMetricChange

end -- original top-level noncomputable section

/- Consolidated original draft: P053IncomingOriginalFullMetricChange.lean; source SHA-256 f660c94667bfc142ee238519185535384a2ceaa77fecfaa76ecc789736c76ece.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! The actual incoming metric comparison extends over the retained
original axis by the original off-axis density theorem. The resulting
full two-slot identity is supplied to the proved Jacobian measure change.
The original covering normalization is preserved once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.IncomingOriginalFullMetricChange
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 Geometry.GG41Original P037ActualNative
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.IncomingNativeCoordinateChange P053.IncomingOriginalMetricChange

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
  (ia : IncomingChartIndex × ℝ)
variable [NeZero n]
local notation "F" => coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia
local notation "i" => (Sum.inl c : OriginalNativeChart S)
local notation "gC" => P037CylinderMetric.incomingCylinder x d n hn S hS

theorem target_original : (F).target ⊆ originalNativeDomain S i := by
  intro q hq
  have h := H.target_uniform
    (image_native n hn circle S.completion (S.atlas.charts c).chart b H ia
      ((F).symm q) ((F).map_target hq))
  change F ((F).symm q) ∈ originalNativeDomain S i at h
  have he : F ((F).symm q) = q := (F).right_inv hq
  rw [he] at h
  exact h

include hS in
/-- Full native tensor equality, including the axis, from the actual
physical pullback on the original dense complement. -/
theorem metric (z : Model 4) (hz : z ∈ (F).source) (v w : Model 4) :
    originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      (gC).tensor ia z v w := by
  have hsource : (F).source ⊆ (incomingCylinderNativeAtlas).domain ia := fun _ h => h.1
  have htarget := target_original x d n hn S c b H circle ia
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
      have h := metric_offAxis x d n hn S hS c b H circle ia ((F).symm q) ((F).map_target hq.1)
        hqOff v w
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
/-- The actual full incoming native Gram measure changes by the actual
coordinate map. No measure or density identity is an input. -/
theorem coordinate_density :
    Measure.map F
      (((volume : Measure (Model 4)).restrict (F).source).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity (gC) ia z))) =
      ((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))).restrict (F).target :=
  P053.MetricDensityChange.pushforward F ((gC).tensor ia) (originalNativeMetricTensor S i)
    (metric x d n hn S hS c b H circle ia)

include hS in
/-- The unchanged original 1/n stays outside this genuine chart change
exactly once. Global quotient saturation is proved separately from the
actual deck fibres and is not inferred from local invertibility. -/
theorem coordinate_density_normalized :
    Measure.map F
      (ENNReal.ofReal ((n : ℝ)⁻¹) •
        (((volume : Measure (Model 4)).restrict (F).source).withDensity
          (fun z => ENNReal.ofReal (I06956.metricDensity (gC) ia z)))) =
      ENNReal.ofReal ((n : ℝ)⁻¹) •
        ((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal
            (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))).restrict (F).target :=
  P053.MetricDensityChange.pushforward_scaled F ((gC).tensor ia) (originalNativeMetricTensor S i)
    (metric x d n hn S hS c b H circle ia) (ENNReal.ofReal ((n : ℝ)⁻¹))

#print axioms target_original
#print axioms metric
#print axioms coordinate_density
#print axioms coordinate_density_normalized
end P053.IncomingOriginalFullMetricChange

end -- original top-level noncomputable section

/- Actual incoming root-tube saturation: no global degree is inferred
from a local inverse. The original native fibres and actual rotations
supply the needed complete-orbit condition. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ENNReal ContDiff
namespace P053.IncomingOriginalSaturatedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingRootTube001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryNativeRotationDomain P053.IncomingRootProductCoordinates

theorem rootTube_rotation (circle k : Circle) (p : fullEndSource)
    (hp : p.1 ∈ incomingRootTubeDomain circle) :
    (rotateNative k p).1 ∈ incomingRootTubeDomain circle := by
  apply (incomingRootTubeDomain_iff circle _).mpr
  simpa only [rotateNative,normalRotation_norm] using
    (incomingRootTubeDomain_iff circle p.1).mp hp

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

def rootNativeDomain : TopologicalSpace.Opens (Model 4) :=
  ⟨H.chart.target ∩ H.chart.symm ⁻¹' (Prod.fst ⁻¹' (incomingRootTubeDomain circle : Set Source)),by
    exact H.chart.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      H.chart.open_target ((incomingRootTubeDomain circle).isOpen.preimage continuous_fst)⟩

theorem rootNativeDomain_deck (g : ZMod n) (z : Model 4)
    (hz : z ∈ rootNativeDomain S c b H circle) :
    originalNativeDeckLinear n g z ∈ rootNativeDomain S c b H circle := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective g
  refine ⟨P053.OriginalSaturatedChartMeasure.fullLift_target_deck S c false b H
    (k : ZMod n) z hz.1,?_⟩
  let l : ℤ := if H.reverse then -k else k
  have hl : (if H.reverse then -l else l) = k := by
    cases hr : H.reverse <;> simp [l,hr]
  have hp := H.chart.map_target hz.1
  have hrot := H.source_rotation (H.chart.symm z) hp (ASDAdjoint.deckCircle n l)
  have hd := H.deck l (H.chart.symm z) hp
  have hright : H.chart (H.chart.symm z) = z := H.chart.right_inv hz.1
  rw [hright,hl] at hd
  change (H.chart.symm (originalNativeDeckLinear n (k : ZMod n) z)).1 ∈ incomingRootTubeDomain circle
  have hleft : H.chart.symm (H.chart (rotateNative (ASDAdjoint.deckCircle n l) (H.chart.symm z))) =
    rotateNative (ASDAdjoint.deckCircle n l) (H.chart.symm z) := H.chart.left_inv hrot
  rw [originalNativeDeckLinear_intCast,← hd,hleft]
  exact rootTube_rotation circle (ASDAdjoint.deckCircle n l) (H.chart.symm z) hz.2

theorem rootNativeDomain_chart_target (hn : 0 < n) :
    (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).target =
      rootNativeDomain S c b H circle :=
  nativeLiftChart_target n hn circle S.completion (S.atlas.charts c).chart b H

include hS in
/-- The exact original full S measure on this actual root-sheet footprint.
The full root tube is saturated, and the original 1/n appears once. -/
theorem root_native_measure :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart)
      (((volume : Measure (Model 4)).restrict (rootNativeDomain S c b H circle)).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))) =
      (originalFullMeasure S).restrict
        (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart ''
          (rootNativeDomain S c b H circle : Set (Model 4))) :=
  P053.OriginalSaturatedChartMeasure.saturated_native_measure S hS (Sum.inl c)
    (rootNativeDomain S c b H circle) (rootNativeDomain S c b H circle).isOpen
    (fun _ hz => H.target_uniform hz.1) (rootNativeDomain_deck S c b H circle)

#print axioms rootTube_rotation
#print axioms rootNativeDomain_deck
#print axioms rootNativeDomain_chart_target
#print axioms root_native_measure
end P053.IncomingOriginalSaturatedMeasure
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
namespace P053.IncomingOriginalProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 Geometry.GG41Original Geometry.GG41ProductMeasure Geometry.GG41IncomingMeasure
open P037ActualNative P053CylinderMeasure
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.IncomingRootProductCoordinates P053.IncomingNativeCoordinateChange
open P053.IncomingOriginalSaturatedMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable [NeZero n]
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩

def nativeChart : PartialDiffeomorph SphereTimeModel 𝓘(ℝ,Model 4)
    IncomingCylinder (Model 4) ∞ :=
  (boundaryInclusion n hn circle).symm.trans
    (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H)

@[simp] theorem nativeChart_target :
    (nativeChart x d n hn S c b H circle).target = rootNativeDomain S c b H circle := by
  have hb : (boundaryInclusion n hn circle).source = univ := by
    change (univ : Set (incomingRootSphereImage circle)) ×ˢ
      (univ : Set Completion.PositiveTime) = univ
    simp only [univ_prod_univ]
  change (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).target ∩
    (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).symm ⁻¹'
      (boundaryInclusion n hn circle).source = _
  rw [hb,preimage_univ,inter_univ,rootNativeDomain_chart_target]

include hS in
/-- All original translated cylinder charts, with the exact original
boundary measure and raw time measure, glue to the actual native measure
of the specified whole root sheet. -/
theorem native_chart_measure :
    Measure.map (nativeChart x d n hn S c b H circle)
      (((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (nativeChart x d n hn S c b H circle).source) =
      ((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (rootNativeDomain S c b H circle) := by
  let E := nativeChart x d n hn S c b H circle
  let μ := (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal
      (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))
  let ρ : (IncomingChartIndex × ℝ) → Measure (Model 4) := fun ia =>
    (volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal
        (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))
  have h := P053.PartialChartMeasureGlue.transport_of_chart_cover E.toOpenPartialHomeomorph
    (fun ia => (incomingCylinderChartE4 ia).toOpenPartialHomeomorph) μ ν ρ
    (fun p _ => by
      obtain ⟨j,hj⟩ := incomingFixedBoundaryChart_cover p.1
      refine ⟨(j,0),?_⟩
      change p ∈ (incomingCylinderChartE4 (j,0)).source
      rw [incomingCylinderChartE4_source]
      exact ⟨hj,mem_univ _⟩)
    (fun ia => by
      have hm := incoming_nativeChart_measure x d n hn S hS ia
      unfold P053.NativeChartMeasure.coordinateMeasure at hm
      have ho : incomingCylinderNativeAtlas.order ia = 1 := rfl
      simp only [ho,Nat.cast_one,inv_one,one_mul] at hm
      change Measure.map (incomingCylinderChartE4 ia).symm
        (((volume : Measure (Model 4)).restrict (incomingCylinderChartE4 ia).target).withDensity
          (fun z => ENNReal.ofReal
            (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))) =
        μ.restrict ((incomingCylinderChartE4 ia).symm '' (incomingCylinderChartE4 ia).target) at hm
      have himage : (incomingCylinderChartE4 ia).symm '' (incomingCylinderChartE4 ia).target =
          (incomingCylinderChartE4 ia).source :=
        (incomingCylinderChartE4 ia).symm.toOpenPartialHomeomorph.image_source_eq_target
      rw [himage] at hm
      change Measure.map (incomingCylinderChartE4 ia).symm
        (((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal
            (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))).restrict
              (incomingCylinderChartE4 ia).target) = μ.restrict (incomingCylinderChartE4 ia).source
      rw [restrict_withDensity (incomingCylinderChartE4 ia).open_target.measurableSet]
      exact hm)
    (fun ia => by
      change Measure.map (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia)
        ((ρ ia).restrict
          (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia).source) =
        ν.restrict (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia).target
      dsimp only [ρ]
      rw [restrict_withDensity
        (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b H ia).open_source.measurableSet]
      exact P053.IncomingOriginalFullMetricChange.coordinate_density x d n hn S hS c b H circle ia)
  change Measure.map E (μ.restrict E.source) = ν.restrict (rootNativeDomain S c b H circle)
  change Measure.map E (μ.restrict E.source) = ν.restrict E.target at h
  rw [show E.target = rootNativeDomain S c b H circle from
    nativeChart_target x d n hn S c b H circle] at h
  exact h

def physicalProjection (p : IncomingCylinder) : Completion.Ambient d.disk :=
  P053.OriginalDeepEndClock.rawEndMap d.disk false (incomingNativeSphereMap n p.1,p.2)

theorem nativeChart_physical (p : IncomingCylinder)
    (hp : p ∈ (nativeChart x d n hn S c b H circle).source) :
    originalNativeProjection S (Sum.inl c) (nativeChart x d n hn S c b H circle p) =
      physicalProjection x d n p := by
  let q := (boundaryInclusion n hn circle).symm p
  have hq : q ∈ nativeLiftDomain n hn circle S.completion (S.atlas.charts c).chart b H := by
    have hh := hp.2
    change q ∈ (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p := (boundaryInclusion n hn circle).right_inv hp.1
  have hb : q.1.val = p.1 := congrArg Prod.fst hread
  have htread : q.2.val = p.2 := congrArg Prod.snd hread
  change ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart
    (nativeLift n hn circle S.completion (S.atlas.charts c).chart b H q) = _
  rw [nativeLift_physical n hn circle S.completion (S.atlas.charts c).chart b H q hq]
  change ASDGeometry.openEndMap (d := d.disk) false
    (incomingNativeSphereMap n q.1.val,q.2) =
      ASDGeometry.openEndMap (d := d.disk) false
        (incomingNativeSphereMap n p.1,P053.OriginalDeepEndClock.positiveClock p.2)
  rw [hb]
  apply congrArg (fun t : Completion.PositiveTime =>
    ASDGeometry.openEndMap (d := d.disk) false (incomingNativeSphereMap n p.1,t))
  apply Subtype.ext
  have ht : 0 < p.2 := by
    rw [← htread]
    exact q.2.property
  exact htread.trans
    (P053.OriginalDeepEndClock.positiveClock_read p.2 ht).symm

theorem nativeChart_time (p : IncomingCylinder)
    (hp : p ∈ (nativeChart x d n hn S c b H circle).source) : 1 < p.2 := by
  let q := (boundaryInclusion n hn circle).symm p
  have hq : q ∈ nativeLiftDomain n hn circle S.completion (S.atlas.charts c).chart b H := by
    have hh := hp.2
    change q ∈ (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p := (boundaryInclusion n hn circle).right_inv hp.1
  have h := nativeLift_time n hn circle S.completion (S.atlas.charts c).chart b H q hq
  have ht : q.2.val = p.2 := congrArg Prod.snd hread
  rw [ht] at h
  exact h

include hS in
theorem normalized_native_chart_measure :
    Measure.map (nativeChart x d n hn S c b H circle)
      ((ENNReal.ofReal ((n : ℝ)⁻¹) •
        (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
          (nativeChart x d n hn S c b H circle).source) =
      ((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (rootNativeDomain S c b H circle) := by
  rw [P053.MeasuredProjectionTransport.real_scaled_density _ _
    (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have h := P053.MeasuredProjectionTransport.scaled_coordinate
    (nativeChart x d n hn S c b H circle).toOpenPartialHomeomorph
    ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ))
    ((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal
        (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z)))
    (by
      change Measure.map (nativeChart x d n hn S c b H circle)
        (((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
          (nativeChart x d n hn S c b H circle).source) =
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
          (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
            (nativeChart x d n hn S c b H circle).target
      rw [nativeChart_target]
      exact native_chart_measure x d n hn S hS c b H circle)
    (ENNReal.ofReal ((n : ℝ)⁻¹))
  change Measure.map (nativeChart x d n hn S c b H circle)
    ((ENNReal.ofReal ((n : ℝ)⁻¹) •
      (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (nativeChart x d n hn S c b H circle).source) =
    (ENNReal.ofReal ((n : ℝ)⁻¹) • (volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal
        (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))).restrict
          (nativeChart x d n hn S c b H circle).target at h
  rw [nativeChart_target] at h
  exact h

include hS in
/-- The actual original end map sends the normalized original boundary
product measure on this proved root domain to literal originalFullMeasure.
The axis is retained, the clock is >1, and 1/n occurs exactly once. -/
theorem physical_product_measure :
    Measure.map (physicalProjection x d n)
      ((ENNReal.ofReal ((n : ℝ)⁻¹) •
        (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
          (nativeChart x d n hn S c b H circle).source) =
      (originalFullMeasure S).restrict
        (originalNativeProjection S (Sum.inl c) ''
          (rootNativeDomain S c b H circle : Set (Model 4))) := by
  let E := nativeChart x d n hn S c b H circle
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
      NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))
  have hdomain : E.target ⊆ originalNativeDomain S (Sum.inl c) := by
    rw [show E.target = rootNativeDomain S c b H circle from nativeChart_target x d n hn S c b H circle]
    exact fun _ hz => H.target_uniform hz.1
  have hπ : AEMeasurable (originalNativeProjection S (Sum.inl c)) (ν.restrict E.target) := by
    rw [show ν.restrict E.target = _ from restrict_withDensity E.open_target.measurableSet _]
    exact ((originalNativeProjection_continuous S (Sum.inl c)).mono hdomain).aemeasurable
      E.open_target.measurableSet |>.mono_ac (withDensity_absolutelyContinuous _ _)
  apply P053.MeasuredProjectionTransport.transport E.toOpenPartialHomeomorph
    (ENNReal.ofReal ((n : ℝ)⁻¹) •
      (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)) ν
    (originalNativeProjection S (Sum.inl c)) (physicalProjection x d n)
    ((originalFullMeasure S).restrict
      (originalNativeProjection S (Sum.inl c) '' (rootNativeDomain S c b H circle : Set (Model 4))))
    (by
      change Measure.map E
        ((ENNReal.ofReal ((n : ℝ)⁻¹) •
          (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict E.source) =
        ν.restrict E.target
      rw [show E.target = rootNativeDomain S c b H circle from
        nativeChart_target x d n hn S c b H circle]
      exact normalized_native_chart_measure x d n hn S hS c b H circle)
    hπ (nativeChart_physical x d n hn S c b H circle)
  change Measure.map (originalNativeProjection S (Sum.inl c))
    (ν.restrict E.target) = _
  rw [show E.target = rootNativeDomain S c b H circle from nativeChart_target x d n hn S c b H circle,
    show ν.restrict (rootNativeDomain S c b H circle) = _ from
      restrict_withDensity (rootNativeDomain S c b H circle).isOpen.measurableSet _]
  exact root_native_measure S hS c b H circle

#print axioms nativeChart
#print axioms nativeChart_target
#print axioms native_chart_measure
#print axioms nativeChart_physical
#print axioms nativeChart_time
#print axioms normalized_native_chart_measure
#print axioms physical_product_measure
end P053.IncomingOriginalProductMeasure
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
namespace P053.IncomingOriginalGlobalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingRootTube001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure Geometry.GG41CollarMeasure
open P037ActualNative P053NativeTubeScalar P053AuxiliaryQuotient
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open P053.IncomingRootProductCoordinates P053.IncomingNativeCoordinateChange
open P053.IncomingOriginalSaturatedMeasure P053.IncomingOriginalProductMeasure
open P053.OriginalCyclicFibre

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable [NeZero n]
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

def boundaryProjection (p : IncomingCylinder) : UnitS3 × ℝ :=
  Prod.map (incomingNativeSphereMap n) id p

theorem native_chart_boundary (p : IncomingCylinder)
    (hp : p ∈ (nativeChart x d n hn S c b H circle).source) :
    nativeEndCoordinates S false c (nativeChart x d n hn S c b H circle p) =
      boundaryProjection n p := by
  change endCoordinates S.completion false
    (originalNativeProjection S (Sum.inl c) (nativeChart x d n hn S c b H circle p)) = _
  rw [nativeChart_physical x d n hn S c b H circle p hp]
  exact endCoordinates_rawEnd S.completion false _
    (lt_trans zero_lt_one (nativeChart_time x d n hn S c b H circle p hp))

theorem nativeChart_axis_base (p : IncomingCylinder)
    (hp : p ∈ (nativeChart x d n hn S c b H circle).source)
    (haxis : ASDGeometry.normalProjection (nativeChart x d n hn S c b H circle p) = 0) :
    incomingNativeSphereMap n p.1 ∈ range unknotRepresentative := by
  let q := (boundaryInclusion n hn circle).symm p
  let r := (incomingRootSphereDiffeomorph n hn circle).symm q.1
  have hq : q ∈ nativeLiftDomain n hn circle S.completion (S.atlas.charts c).chart b H := by
    have hh := hp.2
    change q ∈ (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart b H).source at hh
    rwa [nativeLiftChart_source] at hh
  have hread : (q.1.val,q.2.val) = p := (boundaryInclusion n hn circle).right_inv hp.1
  have hroot : incomingRootBoundaryMap n hn circle r = q.1.val :=
    congrArg Subtype.val ((incomingRootSphereDiffeomorph n hn circle).apply_symm_apply q.1)
  have hm := H.normal_norm (nativeSource n hn circle q) hq
  change ‖ASDGeometry.normalProjection (nativeChart x d n hn S c b H circle p)‖ = ‖r.val.2‖ at hm
  rw [haxis,norm_zero] at hm
  have hr0 : r.val.2 = 0 := norm_eq_zero.mp hm.symm
  have hb := incoming_root_projection_readback n hn circle r
  have hbread : q.1.val = p.1 := congrArg Prod.fst hread
  rw [hroot,hbread,hr0] at hb
  have hc0 : coverMap n (0 : E2) = 0 := norm_eq_zero.mp (by rw [coverMap_norm,norm_zero])
  rw [hc0,tubeMap_zero] at hb
  exact ⟨r.val.1,hb.symm⟩

/-- Every global original boundary fibre over this actual chart lies in
the chart source. The regular case uses n actual distinct native deck
points; the axis case uses the original incoming cover's singleton law. -/
theorem source_fibre_complete (p : IncomingCylinder)
    (hp : p ∈ (nativeChart x d n hn S c b H circle).source)
    (q : IncomingCylinder) (he : boundaryProjection n q = boundaryProjection n p) :
    q ∈ (nativeChart x d n hn S c b H circle).source := by
  let E := (nativeChart x d n hn S c b H circle).toOpenPartialHomeomorph
  by_cases hreg : ASDGeometry.normalProjection (E p) ≠ 0
  · apply P053.PartialChartFibreExhaustion.source_fibre_complete E
      (boundaryProjection n) (nativeEndCoordinates S false c)
      (fun g z => originalNativeDeckLinear n g z)
      (fun g y => incomingCylinderFiniteDiffeomorph n g y)
      (fun g z hz => by
        change z ∈ (nativeChart x d n hn S c b H circle).target at hz
        rw [nativeChart_target] at hz
        change originalNativeDeckLinear n g z ∈ (nativeChart x d n hn S c b H circle).target
        rw [nativeChart_target]
        exact rootNativeDomain_deck S c b H circle g z hz)
      (fun g z _ => nativeEndCoordinates_deck S false c g z)
      (native_chart_boundary x d n hn S c b H circle)
      (fun a b hab => incomingCylinder_fibre n a b hab)
      p hp (original_deck_orbit_injective n hn (E p) hreg) q he
  · have hb := nativeChart_axis_base x d n hn S c b H circle p hp (not_not.mp hreg)
    have ht := congrArg (fun r : UnitS3 × ℝ => r.2) he.symm
    change p.2 = q.2 at ht
    have heq : p = q := Prod.ext
      (incoming_axis_fibre_unique_of_base n p.1 q.1 hb (congrArg Prod.fst he.symm))
      ht
    exact heq ▸ hp

theorem source_saturated :
    boundaryProjection n ⁻¹' (boundaryProjection n '' (nativeChart x d n hn S c b H circle).source) =
      (nativeChart x d n hn S c b H circle).source :=
  P053.PartialChartFibreExhaustion.saturation_of_fibre_complete _ _
    (source_fibre_complete x d n hn S c b H circle)

theorem boundary_footprint_open :
    IsOpen (boundaryProjection n '' (nativeChart x d n hn S c b H circle).source) := by
  apply (incomingCylinder_quotient n hn).isCoinducing.isOpen_preimage.mp
  change IsOpen (boundaryProjection n ⁻¹'
    (boundaryProjection n '' (nativeChart x d n hn S c b H circle).source))
  rw [source_saturated x d n hn S c b H circle]
  exact (nativeChart x d n hn S c b H circle).open_source

include hS in
/-- The measure here is exactly the unchanged original physical boundary
measure times raw Lebesgue, restricted to the actual whole fibre window. -/
theorem original_boundary_product :
    ((incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (boundaryProjection n '' (nativeChart x d n hn S c b H circle).source) =
      Measure.map (boundaryProjection n)
        ((ENNReal.ofReal ((n : ℝ)⁻¹) •
          (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
            (nativeChart x d n hn S c b H circle).source) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  have hπ : Measurable (boundaryProjection n) :=
    ((incomingNativeSphereMap n).continuous.prodMap continuous_id).measurable
  have hnrm : (incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ) =
      Measure.map (boundaryProjection n)
        (ENNReal.ofReal ((n : ℝ)⁻¹) •
          (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)) := by
    rw [Measure.map_smul _ hπ.aemeasurable]
    rw [incomingPhysicalCylinderMeasure_normalized]
    simp only [normalizedCoverMeasure,boundaryProjection,incomingCylinderMeasure,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn),ENNReal.ofReal_natCast]
    rfl
  rw [hnrm]
  exact P053.PartialChartFibreExhaustion.measure_restrict_image _ _ hπ _
    (boundary_footprint_open x d n hn S c b H circle).measurableSet
    (source_fibre_complete x d n hn S c b H circle)

include hS in
/-- At arbitrary original t>1, the literal original end map pushes the
unchanged physical boundary product to literal originalFullMeasure. -/
theorem original_physical_product :
    Measure.map (P053.OriginalDeepEndClock.rawEndMap d.disk false)
      (((incomingPhysicalBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (boundaryProjection n '' (nativeChart x d n hn S c b H circle).source)) =
      (originalFullMeasure S).restrict
        (originalNativeProjection S (Sum.inl c) ''
          (rootNativeDomain S c b H circle : Set (Model 4))) := by
  let U := (nativeChart x d n hn S c b H circle).source
  let μ := ENNReal.ofReal ((n : ℝ)⁻¹) •
    (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)
  have hπ : Measurable (boundaryProjection n) :=
    ((incomingNativeSphereMap n).continuous.prodMap continuous_id).measurable
  have htime : boundaryProjection n '' U ⊆ (univ : Set UnitS3) ×ˢ Ioi (0 : ℝ) := by
    rintro y ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,lt_trans zero_lt_one (nativeChart_time x d n hn S c b H circle p hp)⟩
  have hraw : AEMeasurable (P053.OriginalDeepEndClock.rawEndMap d.disk false)
      (Measure.map (boundaryProjection n) (μ.restrict U)) := by
    rw [← original_boundary_product x d n hn S hS c b H circle]
    exact ((rawEndMap_continuousOn S.completion false).mono htime).aemeasurable
      (boundary_footprint_open x d n hn S c b H circle).measurableSet
  rw [original_boundary_product x d n hn S hS c b H circle,
    AEMeasurable.map_map_of_aemeasurable hraw hπ.aemeasurable]
  exact physical_product_measure x d n hn S hS c b H circle

#print axioms native_chart_boundary
#print axioms nativeChart_axis_base
#print axioms source_fibre_complete
#print axioms source_saturated
#print axioms boundary_footprint_open
#print axioms original_boundary_product
#print axioms original_physical_product
end P053.IncomingOriginalGlobalFibre
end
