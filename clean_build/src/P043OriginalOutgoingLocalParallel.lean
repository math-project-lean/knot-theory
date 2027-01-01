import P043OriginalOutgoingLocalColour

/-! The actual outgoing GG24 frame is parallel in every smooth regular
parameter at positive end time greater than one. The vector equation is
derived from the preserved metric parallel law and the original global
frame test sections. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalParallel
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG22 Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P026Ordinary
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingLocalColour
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (F : Model 4→active x d n) (U : Set (Model 4)) (hU : IsOpen U)
  (hF : ContMDiffOn (𝓡 4) (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) ∞ F U)
local notation "P" => point x d n S ∘ F
local notation "LF" => field x d n S hS hAb anchor F
local notation "A" => actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint

set_option maxHeartbeats 1000000 in
include pos hU hF in
theorem field_inner_derivative (z : Model 4) (hz : z∈U) (ht : 1<(F z).val.2)
    (v : Model 4) (a : V0) (b : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    inner ℝ (fderiv ℝ LF z v a) b=
      inner ℝ (LF z a) (A (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let line : ℝ→Model 4 := fun t=>z+t•v
  have hline : HasDerivAt line v 0 := by
    simpa only [line,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hlineS : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline0 : line 0=z := by simp only [line,zero_smul,add_zero]
  have hFF : ContMDiffAt (𝓡 4) J ∞ F z := hF.contMDiffAt (hU.mem_nhds hz)
  have hFF0 : ContMDiffAt (𝓡 4) J ∞ F (line 0) := by
    simpa only [hline0] using hFF
  have hFC : ContMDiffAt 𝓘(ℝ,ℝ) J ∞ (F∘line) 0 :=
    hFF0.comp 0 hlineS.contMDiff.contMDiffAt
  have hP : ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z :=
    (point_smooth x d n S).contMDiffAt.comp z hFF
  let e : ℝ→ActualPulledEndCover x d S := fun t=>posting x d n S (F (line t))
  have hpost : Continuous (posting x d n S) :=
    (P043OriginalOutgoingEndPosting.nativePosting_continuous x d n S).comp
      (parameter_smooth x d n).continuous
  have he : ContinuousAt e 0 := hpost.continuousAt.comp hFC.continuousAt
  have hpcurve : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t=>(e t).val.2.val) 0 :=
    (point_smooth x d n S).contMDiffAt.comp 0 hFC
  have hclock : actualAttachedTime d.disk (point x d n S (F z)).val=(F z).val.2 := by
    rw [point_eq_source]
    exact actualAttachedTime_openEnd_all d.disk true _
  have ht' : 1<actualAttachedTime d.disk (e 0).val.2.val.val := by
    change 1<actualAttachedTime d.disk (point x d n S (F (line 0))).val
    rw [hline0,hclock]
    exact ht
  let T : Section S.bundle := originalFrameSection S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) b
  have hT : SmoothSection S.bundle S.adjoint T := actualOriginalFrame_smooth S.bundle S.adjoint b
  have hm := actualCanonicalPhysicalFrame_local_metric_parallel x d S hS hAb pos anchor
    (P026OriginalContext.originalD20 x d n S anchor) e a T hT 0 he ht' hpcurve
  have hread : (fun t=>inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor (e t) a)
      (T (e t).val.2.val))=(fun t=>inner ℝ (LF (line t) a) b) := by
    funext t
    change inner ℝ (physicalFrame x d n S hS hAb anchor (F (line t)) a)
      (originalFrameSection S.bundle (actualAmbientSection S.bundle)
        (actualAmbientSection_smooth S.bundle) b (P (line t)))=_
    rw [actualOriginalFrame_section,field_read]
    have hi := (actualOriginalFrame S.bundle (P (line t))).symm.inner_map_map
      (physicalFrame x d n S hS hAb anchor (F (line t)) a)
      (actualOriginalFrame S.bundle (P (line t)) b)
    rw [LinearIsometryEquiv.symm_apply_apply] at hi
    exact hi.symm
  have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun t=>(e t).val.2.val) 0 (1:ℝ)=
      mfderiv (𝓡 4) (𝓡 4) P z v := by
    change mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (P∘line) 0 (1:ℝ)=_
    rw [mfderiv_comp 0 (by simpa only [hline0] using hP.mdifferentiableAt (by simp))
      (hlineS.contMDiff.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
      hline.hasFDerivAt.fderiv]
    change mfderiv (𝓡 4) (𝓡 4) P (line 0) ((1:ℝ) • v)=_
    rw [one_smul]
    exact congrArg (fun q : Model 4 => (mfderiv (𝓡 4) (𝓡 4) P q v : Model 4)) hline0
  rw [hread,hv] at hm
  have hrhs : inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor (e 0) a)
      (S.nativeAdjoint.val T (e 0).val.2.val (mfderiv (𝓡 4) (𝓡 4) P z v))=
        inner ℝ (LF z a) (A (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) b) := by
    rw [actualOriginalCoefficients_read,field_read]
    change inner ℝ (physicalFrame x d n S hS hAb anchor (F (line 0)) a)
      (S.nativeAdjoint.val T (P (line 0)) _) = _
    rw [hline0]
    exact ((actualOriginalFrame S.bundle (P z)).symm.inner_map_map _ _).symm
  rw [hrhs] at hm
  letI : NormedAddCommGroup (V0→L[ℝ]AdjointModel) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (V0→L[ℝ]AdjointModel) :=
    ContinuousLinearMap.toNormedSpace
  have hLF : DifferentiableAt ℝ LF z :=
    ((field_smooth x d n S hS hAb pos anchor F U hU hF).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hLF0 : HasFDerivAt LF (fderiv ℝ LF z) (line 0) := by
    simpa only [hline0] using hLF.hasFDerivAt
  have hc : HasDerivAt (fun t=>LF (line t)) (fderiv ℝ LF z v) 0 :=
    hLF0.comp_hasDerivAt 0 hline
  have hi := (hc.clm_apply (hasDerivAt_const (0:ℝ) a)).inner ℝ (hasDerivAt_const (0:ℝ) b)
  simp only [ContinuousLinearMap.zero_apply,map_zero,add_zero,inner_zero_right,zero_add] at hi
  exact hi.unique hm

include pos hU hF in
theorem field_parallel (z : Model 4) (hz : z∈U) (ht : 1<(F z).val.2)
    (v : Model 4) (a : V0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ LF z v a+A (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) (LF z a)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ext_inner_right ℝ
  intro b
  simp only [inner_add_left,inner_zero_left]
  rw [field_inner_derivative x d n S hS hAb pos anchor F U hU hF z hz ht v a b]
  have hk := originalFrameConnection_skew S.bundle (actualAmbientSection S.bundle)
    (actualAmbientSection_smooth S.bundle) S.adjoint S.reference S.nativeAdjoint
    (actualOriginalPoint S.bundle (P z)) (mfderiv (𝓡 4) (𝓡 4) P z v) (LF z a) b
  change inner ℝ (A (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) (LF z a)) b+
    inner ℝ (LF z a) (A (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) b)=0 at hk
  linarith only [hk]

#print axioms field_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalParallel
