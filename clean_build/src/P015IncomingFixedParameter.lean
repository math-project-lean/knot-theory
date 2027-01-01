import P015IncomingProductMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open GG41Original GG41Product GG41ProductMeasure GG41IncomingMeasure

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The literal fixed-chart target and raw open attachment-time interval. -/
def incomingFixedParameterSource (i : IncomingChartIndex) : TopologicalSpace.Opens E4 :=
  ⟨originalProductCoordinates ⁻¹'
      ((incomingFixedBoundaryChart i).target ×ˢ Ioo 0 (capAttachmentWidth x d)),
    ((incomingFixedBoundaryChart i).open_target.prod isOpen_Ioo).preimage
      originalProductCoordinates.continuous⟩

def incomingFixedParameterTime (w : E4) : capAttachmentTimeOpen x d := by
  classical
  exact if h : (originalProductCoordinates w).2 ∈ Ioo 0 (capAttachmentWidth x d)
    then ⟨(originalProductCoordinates w).2,h⟩ else incomingBoundaryReferenceTime x d

theorem incomingFixedParameterTime_value (w : E4)
    (hw : (originalProductCoordinates w).2 ∈ Ioo 0 (capAttachmentWidth x d)) :
    (incomingFixedParameterTime x d w).val = (originalProductCoordinates w).2 := by
  classical
  simp only [incomingFixedParameterTime,dif_pos hw]

theorem incomingFixedParameterTime_germ (w : E4)
    (hw : (originalProductCoordinates w).2 ∈ Ioo 0 (capAttachmentWidth x d)) :
    (fun z => (incomingFixedParameterTime x d z).val) =ᶠ[𝓝 w]
      (fun z => (originalProductCoordinates z).2) := by
  filter_upwards [originalProductCoordinates.continuous.snd.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hw)] with z hz
  exact incomingFixedParameterTime_value x d z hz

theorem incomingFixedParameterTime_smoothAt (w : E4)
    (hw : (originalProductCoordinates w).2 ∈ Ioo 0 (capAttachmentWidth x d)) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (incomingFixedParameterTime x d) w := by
  apply (ContMDiffAt.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _ w).mp
  have h : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun z : E4 => (originalProductCoordinates z).2) :=
    (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).contMDiff.comp
      originalProductCoordinates.toContinuousLinearMap.contMDiff
  exact h.contMDiffAt.congr_of_eventuallyEq (incomingFixedParameterTime_germ x d w hw)

theorem incomingFixedParameterTime_derivative (w v : E4)
    (hw : (originalProductCoordinates w).2 ∈ Ioo 0 (capAttachmentWidth x d)) :
    mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (incomingFixedParameterTime x d) w v = (originalProductCoordinates v).2 := by
  have hc := mfderiv_comp_apply w
    ((contMDiff_subtype_val (n:=∞) (U:=capAttachmentTimeOpen x d) _).mdifferentiableAt (by simp))
    ((incomingFixedParameterTime_smoothAt x d w hw).mdifferentiableAt (by simp)) v
  have he := (incomingFixedParameterTime_germ x d w hw).mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  change mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun z => (incomingFixedParameterTime x d z).val) w v = _ at hc
  rw [he,GC01.openSubtype_mfderiv_identity] at hc
  let A : E4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  have hA := congrArg (fun L : E4 →L[ℝ] ℝ => L v) (A.hasMFDerivAt (x:=w)).mfderiv
  exact hc.symm.trans hA

theorem incomingFixedBoundaryChart_inverse_smoothAt (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    ContMDiffAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) ∞
      (incomingFixedBoundaryChart i).symm u := by
  have hmem : incomingBoundaryCoordinateEquiv.symm u ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) i.val).target := by
    simpa only [incomingFixedBoundaryChart,incomingBoundaryChart_target,mem_preimage] using hu
  have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (chartAt (EuclideanSpace ℝ (Fin 3)) i.val).symm (incomingBoundaryCoordinateEquiv.symm u) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) i.val)) hmem
  exact hi.comp u incomingBoundaryCoordinateEquiv.symm.toContinuousLinearMap.contMDiff.contMDiffAt

def incomingFixedParameterProduct (i : IncomingChartIndex) (w : E4) : IncomingNativeProduct x d :=
  ((incomingFixedBoundaryChart i).symm (originalProductCoordinates w).1,incomingFixedParameterTime x d w)

def incomingFixedParameter (i : IncomingChartIndex) (w : E4) : incomingCapBall :=
  incomingAttachmentCapPoint x d (incomingFixedParameterProduct x d i w)

theorem incomingFixedParameterProduct_smoothAt (i : IncomingChartIndex) (w : E4)
    (hw : w ∈ incomingFixedParameterSource x d i) :
    ContMDiffAt (𝓡 4) SphereTimeModel ∞ (incomingFixedParameterProduct x d i) w := by
  have hb := (incomingFixedBoundaryChart_inverse_smoothAt i _ hw.1).comp w
    (((ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp originalProductCoordinates.toContinuousLinearMap).contMDiff.contMDiffAt)
  exact hb.prodMk (incomingFixedParameterTime_smoothAt x d w hw.2)

theorem incomingFixedParameterProduct_derivative (i : IncomingChartIndex) (w v : E4)
    (hw : w ∈ incomingFixedParameterSource x d i) :
    mfderiv (𝓡 4) SphereTimeModel (incomingFixedParameterProduct x d i) w v =
      (incomingFixedBoundaryTangent i (originalProductCoordinates w).1 (originalProductCoordinates v).1,
        (originalProductCoordinates v).2) := by
  let A : E4 →L[ℝ] BoundaryCoord := (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).comp
    originalProductCoordinates.toContinuousLinearMap
  have hi := (incomingFixedBoundaryChart_inverse_smoothAt i _ hw.1).mdifferentiableAt (by simp)
  have hb := mfderiv_comp_apply w hi (A.hasMFDerivAt (x:=w)).mdifferentiableAt v
  rw [(A.hasMFDerivAt (x:=w)).mfderiv] at hb
  have hbs : MDifferentiableAt (𝓡 4) (𝓡 3)
      (fun z : E4 => (incomingFixedBoundaryChart i).symm (originalProductCoordinates z).1) w :=
    hi.comp w (A.hasMFDerivAt (x:=w)).mdifferentiableAt
  have ht := (incomingFixedParameterTime_smoothAt x d w hw.2).mdifferentiableAt (by simp)
  have hp := congrArg (fun L : E4 →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) => L v)
    (mfderiv_prodMk hbs ht)
  change mfderiv (𝓡 4) SphereTimeModel (incomingFixedParameterProduct x d i) w v =
    (mfderiv (𝓡 4) (𝓡 3) (fun z : E4 => (incomingFixedBoundaryChart i).symm (originalProductCoordinates z).1) w v,
      mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (incomingFixedParameterTime x d) w v) at hp
  rw [incomingFixedParameterTime_derivative x d w v hw.2] at hp
  change mfderiv (𝓡 4) (𝓡 3)
    (fun z : E4 => (incomingFixedBoundaryChart i).symm (originalProductCoordinates z).1) w v =
      incomingFixedBoundaryTangent i (originalProductCoordinates w).1 (originalProductCoordinates v).1 at hb
  exact hp.trans (Prod.ext hb rfl)

theorem incomingFixedParameter_smoothAt (i : IncomingChartIndex) (w : E4)
    (hw : w ∈ incomingFixedParameterSource x d i) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (incomingFixedParameter x d i) w :=
  (incomingAttachmentCapPoint_smooth x d).contMDiffAt.comp w
    (incomingFixedParameterProduct_smoothAt x d i w hw)

theorem incomingFixedParameter_smoothOn (i : IncomingChartIndex) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (incomingFixedParameter x d i) (incomingFixedParameterSource x d i) :=
  fun w hw => (incomingFixedParameter_smoothAt x d i w hw).contMDiffWithinAt

/-- The derivative uses the actual inverse boundary chart on its spatial slot and literal raw dt=1. -/
theorem incomingFixedParameter_derivative (i : IncomingChartIndex) (w v : E4)
    (hw : w ∈ incomingFixedParameterSource x d i) :
    mfderiv (𝓡 4) (𝓡 4) (incomingFixedParameter x d i) w v =
      mfderiv SphereTimeModel (𝓡 4) (incomingAttachmentCapPoint x d)
        (incomingFixedParameterProduct x d i w)
        (incomingFixedBoundaryTangent i (originalProductCoordinates w).1 (originalProductCoordinates v).1,
          (originalProductCoordinates v).2) := by
  have h := mfderiv_comp_apply w
    (((incomingAttachmentCapPoint_smooth x d) _).mdifferentiableAt (by simp))
    ((incomingFixedParameterProduct_smoothAt x d i w hw).mdifferentiableAt (by simp)) v
  rw [incomingFixedParameterProduct_derivative x d i w v hw] at h
  exact h

theorem incomingFixedParameter_injOn (i : IncomingChartIndex) :
    InjOn (incomingFixedParameter x d i) (incomingFixedParameterSource x d i) := by
  intro u hu v hv h
  have hp := (incomingAttachmentCapPoint_isOpenEmbedding x d).injective h
  have hb := (incomingFixedBoundaryChart i).symm.injOn hu.1 hv.1 (congrArg Prod.fst hp)
  have ht := congrArg (fun p : IncomingNativeProduct x d => p.2.val) hp
  change (incomingFixedParameterTime x d u).val = (incomingFixedParameterTime x d v).val at ht
  rw [incomingFixedParameterTime_value x d u hu.2,incomingFixedParameterTime_value x d v hv.2] at ht
  exact originalProductCoordinates.injective (Prod.ext hb ht)

#print axioms incomingFixedParameter_smoothAt
#print axioms incomingFixedParameter_derivative
#print axioms incomingFixedParameter_injOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
