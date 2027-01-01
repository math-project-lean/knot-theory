import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualAllPointDistance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothSignedPhysicalReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre
def sameFibreIso {q q' : Complement S.completion} (e : q=q') : Fiber S.bundle q ≃ₗᵢ[ℝ] Fiber S.bundle q' := by
  subst q'; exact LinearIsometryEquiv.refl ℝ _
theorem sameFibreIso_trans {q q' q'' : Complement S.completion} (e : q=q') (e' : q'=q'') :
    (sameFibreIso x d S e).trans (sameFibreIso x d S e')=sameFibreIso x d S (e.trans e') := by
  subst q'; subst q''; ext v; rfl
def nativePhysicalChange (z : OffAxisSource (G:=S.completion) n C₁)
    (w : OffAxisSource (G:=S.completion) n C₂) (e : coverPoint n C₁ z=coverPoint n C₂ w) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (((S.atlas.charts p₁).fiberIsometry z).symm.trans (sameFibreIso x d S e)).trans
    ((S.atlas.charts p₂).fiberIsometry w)
theorem nativePhysicalChange_apply (z : OffAxisSource (G:=S.completion) n C₁)
    (w : OffAxisSource (G:=S.completion) n C₂) (e : coverPoint n C₁ z=coverPoint n C₂ w)
    (v : Fiber S.bundle (coverPoint n C₁ z)) :
    nativePhysicalChange x d S p₁ p₂ z w e ((S.atlas.charts p₁).fiberIsometry z v) =
      (S.atlas.charts p₂).fiberIsometry w (sameFibreIso x d S e v) := by
  simp [nativePhysicalChange]
theorem nativePhysicalChange_cocycle (p₃ : Completion.Surface d.disk)
    (z : OffAxisSource (G:=S.completion) n C₁) (w : OffAxisSource (G:=S.completion) n C₂)
    (v : OffAxisSource (G:=S.completion) n (S.atlas.charts p₃).chart)
    (e : coverPoint n C₁ z=coverPoint n C₂ w)
    (e' : coverPoint n C₂ w=coverPoint n (S.atlas.charts p₃).chart v) :
    (nativePhysicalChange x d S p₁ p₂ z w e).trans (nativePhysicalChange x d S p₂ p₃ w v e') =
      nativePhysicalChange x d S p₁ p₃ z v (e.trans e') := by
  apply LinearIsometryEquiv.ext
  intro t
  have hh := DFunLike.congr_fun (sameFibreIso_trans x d S e e') (((S.atlas.charts p₁).fiberIsometry z).symm t)
  simpa only [nativePhysicalChange,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply] using
    congrArg ((S.atlas.charts p₃).fiberIsometry v) hh

def outgoingPuncture {a : axisPlane} {r : ℝ} : Set (Model 4) :=
  {y | boxFits a r y ∧ normalProjection y≠0 ∧ F₁ y∈actualEndOpen S.completion true}
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
include post
theorem actualBox_post_at (y : Model 4) (hy : boxFits a r y) :
      y∈actualStrictTail S p₁ ∧ boxTotal f y∈actualStrictTail S p₂ ∧ F₂ (boxTotal f y)=F₁ y ∧
      (normalProjection (boxTotal f y)=0 ↔ normalProjection y=0) := by
  have H := post (boxRestrict y hy)
  rw [boxPost_restrict] at H
  simpa only [boxTotal_on f y hy,boxRestrict,boxSplit] using H
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)
theorem outgoingPuncture_open : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨fit,nz,out⟩ := hy
  have src := (actualBox_post_at x d S p₁ p₂ f post y fit).1.1
  have cf : ContinuousAt F₁ y := ((C₁).chart.continuousOn.continuousAt ((C₁).chart.open_source.mem_nhds src)).comp
    (normalUniformizingCoordinates_continuous n).continuousAt
  filter_upwards [(boxFits_open a r).mem_nhds fit,
    (isOpen_ne_fun normalProjection.continuous continuous_const).mem_nhds nz,
    cf.preimage_mem_nhds ((actualEndOpen S.completion true).isOpen.mem_nhds out)] with z h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
theorem actualSeamOffData (y : Model 4) (fit : boxFits a r y) (nz : normalProjection y ≠ 0) :
    ∃ (o₁ : y∈OffAxisSource (G:=S.completion) n C₁) (o₂ : boxTotal f y∈OffAxisSource (G:=S.completion) n C₂),
      coverPoint n C₁ ⟨y,o₁⟩=coverPoint n C₂ ⟨boxTotal f y,o₂⟩ := by
  obtain ⟨src,tgt,eq,ax⟩ := actualBox_post_at x d S p₁ p₂ f post y fit
  have h₁ : y∈OffAxisSource (G:=S.completion) n C₁ := by rw [actualOffAxisSource_eq]; exact ⟨src.1,nz⟩
  have h₂ : boxTotal f y∈OffAxisSource (G:=S.completion) n C₂ := by rw [actualOffAxisSource_eq]; exact ⟨tgt.1,fun e=>nz (ax.mp e)⟩
  exact ⟨h₁,h₂,Subtype.ext eq.symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.nativePhysicalChange_cocycle
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualSeamOffData
