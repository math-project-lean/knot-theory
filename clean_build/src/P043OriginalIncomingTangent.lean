import P043OriginalIncomingCylinderTensor
import P037OriginalProductTangent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The original full incoming end derivative is an actual continuous
linear equivalence at every clock greater than one. Its inverse is
derived from the physical metric, without an inverse-core assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTangent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG41 (incomingNativeBoundaryTensor incomingNativeBoundaryTensor_positive)
open P037OriginalFlat P037OriginalProduct P037MetricGluing
open P043OriginalIncomingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ

def parameterInclusion : Complement unknotRepresentative×Completion.PositiveTime→UnitS3×ℝ :=
  Prod.map Subtype.val Subtype.val

theorem parameterInclusion_smooth : ContMDiff J J ∞ parameterInclusion :=
  contMDiff_subtype_val.prodMap contMDiff_subtype_val

theorem parameterInclusion_derivative (p : Complement unknotRepresentative×Completion.PositiveTime) :
    (mfderiv J J parameterInclusion p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  rw [parameterInclusion,mfderiv_prodMap
    ((contMDiff_subtype_val (I:=𝓡 3) (n:=∞) p.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (n:=∞) p.2).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity]
  rfl

theorem parameter_derivative (p : active) :
    (mfderiv J J parameter p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  have he : (parameterInclusion ∘ parameter)=ᶠ[𝓝 p] (Subtype.val : active→UnitS3×ℝ) :=
    Filter.Eventually.of_forall (fun _=>rfl)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p ((parameterInclusion_smooth (parameter p)).mdifferentiableAt (by simp))
    ((parameter_smooth p).mdifferentiableAt (by simp)),parameterInclusion_derivative,
    GC01.openSubtype_mfderiv_identity] at hd
  exact hd

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)

theorem point_derivative (p : active) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv J (𝓡 4) (point x d n S) p : VT→L[ℝ]Model 4)=
      mfderiv J (𝓡 4) (incomingSourcePoint x d n S) (parameter p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change mfderiv J (𝓡 4) (incomingSourcePoint x d n S ∘ parameter) p=_
  rw [mfderiv_comp p ((incomingSourcePoint_smooth x d n S (parameter p)).mdifferentiableAt (by simp))
    ((parameter_smooth p).mdifferentiableAt (by simp)),parameter_derivative]
  rfl

include hS in
theorem metric (p : active) (ht : 1<p.val.2) (v w : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (point x d n S p)
      (mfderiv J (𝓡 4) (point x d n S) p v)
      (mfderiv J (𝓡 4) (point x d n S) p w)=
      realProductForm (incomingNativeBoundaryTensor x d S hn p.val.1) v w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [point_derivative]
  exact incomingSourcePoint_metric x d n hn S hS (parameter p) ht v w

def equivalence (p : active) (ht : 1<p.val.2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    VT≃L[ℝ]Model 4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L : VT→L[ℝ]Model 4 := mfderiv J (𝓡 4) (point x d n S) p
  have hInjective : Injective L := by
    intro v w hvw
    apply sub_eq_zero.mp
    by_contra hne
    have hz : L (v-w)=0 := by
      rw [map_sub,hvw,sub_self]
    have hm := metric x d n S hS hn p ht (v-w) (v-w)
    change S.metricData.metric.tensor (point x d n S p) (L (v-w)) (L (v-w))=_ at hm
    have hpos := realProductForm_positive _
      (incomingNativeBoundaryTensor_positive x d S hn p.val.1) (v-w) hne
    exact (ne_of_gt hpos) (by
      simpa only [hz,map_zero,ContinuousLinearMap.zero_apply] using hm.symm)
  have hdim : Module.finrank ℝ VT=Module.finrank ℝ (Model 4) := by
    simp [Model]
  have hL : Bijective L := ⟨hInjective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f:=L.toLinearMap)).mp hInjective⟩
  exact (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv

theorem equivalence_read (p : active) (ht : 1<p.val.2) (v : VT) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    equivalence x d n S hS hn p ht v=mfderiv J (𝓡 4) (point x d n S) p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rfl

#print axioms equivalence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTangent
