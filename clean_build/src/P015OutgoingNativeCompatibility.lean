import P015OutgoingCapHomeomorph
import P012OutgoingNativeAccessors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open GG01 GG02 GG25Canonical GC03
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Geometry Completion

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)} {hn : 0 < n}
  {g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn g β p a) (q₀ : axisBox a N.radius)

/-- The literal cap chart and transition of the one stored original D5 packet. -/
def outgoingD5CapChart := outgoing877CoordinateChart x d n hn
  (outgoing865SameInteriorLift x d n hn N.L q₀) original891TargetFrame

def outgoingD5CoordinatePair := outgoing884Pair x d n hn a N.radius N.L N.embedding q₀
  original891SourceFrame original891TargetFrame

def outgoingD5NativeForward := native895Forward original891SourceFrame
  (outgoingD5CoordinatePair N q₀) (outgoingD5CapChart N q₀)

def outgoingD5NativeInverse := native895Inverse original891SourceFrame
  (outgoingD5CoordinatePair N q₀) (outgoingD5CapChart N q₀)

def outgoingD5SourceOpen : TopologicalSpace.Opens (Model 4) :=
  ⟨original891SourceFrame '' N.nativeDomain q₀,N.nativeOpenSource q₀⟩

def outgoingD5TargetOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨outgoingD5CapChart N q₀ '' (outgoingD5CoordinatePair N q₀ '' N.nativeDomain q₀),
    N.nativeOpenTarget q₀⟩

theorem outgoingD5Source_mem (v : Coord 4) (hv : v ∈ N.nativeDomain q₀) :
    v ∈ (outgoingD5CoordinatePair N q₀).source := (N.nativeFourCoordinates q₀).2.2.1 hv

theorem outgoingD5Forward_apply (v : Coord 4) :
    outgoingD5NativeForward N q₀ (original891SourceFrame v) =
      outgoingD5CapChart N q₀ (outgoingD5CoordinatePair N q₀ v) := by
  change outgoingD5CapChart N q₀
    (outgoingD5CoordinatePair N q₀ (original891SourceFrame.symm (original891SourceFrame v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem outgoingD5Forward_mem (v : outgoingD5SourceOpen N q₀) :
    outgoingD5NativeForward N q₀ v.val ∈ outgoingD5TargetOpen N q₀ := by
  obtain ⟨w,hw,hv⟩ := v.property
  rw [←hv]
  exact ⟨outgoingD5CoordinatePair N q₀ w,⟨w,hw,rfl⟩,(outgoingD5Forward_apply N q₀ w).symm⟩

theorem outgoingD5Inverse_mem (v : outgoingD5TargetOpen N q₀) :
    outgoingD5NativeInverse N q₀ v.val ∈ outgoingD5SourceOpen N q₀ := by
  obtain ⟨z,⟨w,hw,rfl⟩,hv⟩ := v.property
  rw [←hv,←outgoingD5Forward_apply N q₀ w]
  have h := N.nativeLeftInv q₀ ⟨w,hw,rfl⟩
  change outgoingD5NativeInverse N q₀ (outgoingD5NativeForward N q₀ (original891SourceFrame w)) =
    original891SourceFrame w at h
  rw [h]
  exact ⟨w,hw,rfl⟩

theorem outgoingD5Target_is_lift (v : outgoingD5TargetOpen N q₀) :
    ∃ q : axisBox a N.radius, (N.L q).val.2 = v.val := by
  obtain ⟨z,⟨w,hw,rfl⟩,hv⟩ := v.property
  rw [←hv]
  have ht := (outgoingD5CoordinatePair N q₀).map_source (outgoingD5Source_mem N q₀ w hw)
  exact (((outgoing884_domains x d n hn a N.radius N.L N.embedding q₀
    original891SourceFrame original891TargetFrame).2 _).mp ht).2

def outgoingD5TargetToCollar (v : outgoingD5TargetOpen N q₀) : outgoingFilledCapCollarOpen x d n :=
  ⟨v.val,by
    obtain ⟨q,hq⟩ := outgoingD5Target_is_lift N q₀ v
    exact ⟨(N.L q).val.1,hq ▸ (N.L q).property⟩⟩

def outgoingD5ForwardOn (v : outgoingD5SourceOpen N q₀) : outgoingD5TargetOpen N q₀ :=
  ⟨outgoingD5NativeForward N q₀ v.val,outgoingD5Forward_mem N q₀ v⟩

def outgoingD5InverseOn (v : outgoingD5TargetOpen N q₀) : outgoingD5SourceOpen N q₀ :=
  ⟨outgoingD5NativeInverse N q₀ v.val,outgoingD5Inverse_mem N q₀ v⟩

theorem outgoingD5ForwardOn_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4) ∞ (outgoingD5ForwardOn N q₀) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (outgoingD5TargetOpen N q₀) _).mp
  exact (N.nativeSmoothForward q₀).comp_contMDiff
    (contMDiff_subtype_val (U := outgoingD5SourceOpen N q₀)) (fun v => v.property)

theorem outgoingD5InverseOn_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ,Model 4) ∞ (outgoingD5InverseOn N q₀) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (outgoingD5SourceOpen N q₀) _).mp
  exact (N.nativeSmoothInverse q₀).comp_contMDiff
    (contMDiff_subtype_val (U := outgoingD5TargetOpen N q₀)) (fun v => v.property)

/-- Read the actual selected D5 cap point through the full original native inverse. -/
def outgoingD5ProductForward (v : outgoingD5SourceOpen N q₀) : OutgoingProductCollar x d n :=
  (outgoingFullCapHomeomorph x d n hn).symm
    (outgoingD5TargetToCollar N q₀ (outgoingD5ForwardOn N q₀ v))

theorem outgoingD5ProductForward_cap (v : outgoingD5SourceOpen N q₀) :
    (outgoingFullCapHomeomorph x d n hn (outgoingD5ProductForward N q₀ v)).val =
      outgoingD5NativeForward N q₀ v.val := by
  unfold outgoingD5ProductForward
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem outgoingD5ProductForward_continuous : Continuous (outgoingD5ProductForward N q₀) := by
  letI := capFilledChartedSpace x d n hn
  have ht : Continuous (outgoingD5TargetToCollar N q₀) := continuous_subtype_val.subtype_mk _
  exact (outgoingFullCapHomeomorph x d n hn).symm.continuous.comp
    (ht.comp (outgoingD5ForwardOn_smooth N q₀).continuous)

def outgoingD5ProductOpen : TopologicalSpace.Opens (OutgoingProductCollar x d n) :=
  ⟨(fun z => (outgoingFullCapHomeomorph x d n hn z).val) ⁻¹' outgoingD5TargetOpen N q₀,
    (outgoingD5TargetOpen N q₀).isOpen.preimage
      (continuous_subtype_val.comp (outgoingFullCapHomeomorph x d n hn).continuous)⟩

def outgoingD5ProductForwardOn (v : outgoingD5SourceOpen N q₀) : outgoingD5ProductOpen N q₀ :=
  ⟨outgoingD5ProductForward N q₀ v,by
    change (outgoingFullCapHomeomorph x d n hn (outgoingD5ProductForward N q₀ v)).val ∈ outgoingD5TargetOpen N q₀
    rw [outgoingD5ProductForward_cap]
    exact outgoingD5Forward_mem N q₀ v⟩

def outgoingD5ProductCap (v : outgoingD5ProductOpen N q₀) : outgoingD5TargetOpen N q₀ :=
  ⟨(outgoingFullCapHomeomorph x d n hn v.val).val,v.property⟩

def outgoingD5ProductInverseOn (v : outgoingD5ProductOpen N q₀) : outgoingD5SourceOpen N q₀ :=
  outgoingD5InverseOn N q₀ (outgoingD5ProductCap N q₀ v)

theorem outgoingD5Product_leftInv (v : outgoingD5SourceOpen N q₀) :
    outgoingD5ProductInverseOn N q₀ (outgoingD5ProductForwardOn N q₀ v) = v := by
  apply Subtype.ext
  change outgoingD5NativeInverse N q₀
    (outgoingFullCapHomeomorph x d n hn (outgoingD5ProductForward N q₀ v)).val = v.val
  rw [outgoingD5ProductForward_cap]
  exact N.nativeLeftInv q₀ v.property

theorem outgoingD5Product_rightInv (v : outgoingD5ProductOpen N q₀) :
    outgoingD5ProductForwardOn N q₀ (outgoingD5ProductInverseOn N q₀ v) = v := by
  apply Subtype.ext
  apply (outgoingFullCapHomeomorph x d n hn).injective
  apply Subtype.ext
  change (outgoingFullCapHomeomorph x d n hn
    (outgoingD5ProductForward N q₀ (outgoingD5ProductInverseOn N q₀ v))).val =
      (outgoingFullCapHomeomorph x d n hn v.val).val
  rw [outgoingD5ProductForward_cap]
  exact N.nativeRightInv q₀ v.property

def outgoingD5ProductHomeomorph : outgoingD5SourceOpen N q₀ ≃ₜ outgoingD5ProductOpen N q₀ where
  toFun := outgoingD5ProductForwardOn N q₀
  invFun := outgoingD5ProductInverseOn N q₀
  left_inv := outgoingD5Product_leftInv N q₀
  right_inv := outgoingD5Product_rightInv N q₀
  continuous_toFun := (outgoingD5ProductForward_continuous N q₀).subtype_mk _
  continuous_invFun := by
    letI := capFilledChartedSpace x d n hn
    have hc : Continuous (outgoingD5ProductCap N q₀) :=
      ((continuous_subtype_val.comp (outgoingFullCapHomeomorph x d n hn).continuous).comp
        continuous_subtype_val).subtype_mk _
    exact (outgoingD5InverseOn_smooth N q₀).continuous.comp hc

theorem outgoingD5Source_center : originalBoxPos q₀ ∈ outgoingD5SourceOpen N q₀ :=
  ⟨original891SourceFrame.symm (originalBoxPos q₀),(N.nativeFourCoordinates q₀).2.1,
    original891SourceFrame.apply_symm_apply _⟩

theorem outgoingD5Forward_original (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀) :
    outgoingD5NativeForward N q₀ (originalBoxPos q) = (N.L q).val.2 := by
  have hq' : original891SourceFrame.symm (originalBoxPos q) ∈ N.nativeDomain q₀ := by
    obtain ⟨z,hz,he⟩ := hq
    rw [←he,ContinuousLinearEquiv.symm_apply_apply]
    exact hz
  have hs := outgoingD5Source_mem N q₀ _ hq'
  obtain ⟨q',he,ht⟩ :=
    ((outgoing884_domains x d n hn a N.radius N.L N.embedding q₀
      original891SourceFrame original891TargetFrame).1 _).mp hs
  have same : q' = q := by
    apply (original786_fullBox_openEmbedding a N.radius).injective
    exact original891SourceFrame.symm.injective he
  subst q'
  have hr := (outgoing884_forward x d n hn a N.radius N.L N.embedding q₀
    original891SourceFrame original891TargetFrame q ht).2.2.1
  exact hr

theorem outgoingD5ProductForward_original (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀) :
    outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩ =
      (outgoingFullProductHomeomorph x d n hn).symm (N.L q) := by
  apply (outgoingFullCapHomeomorph x d n hn).injective
  apply Subtype.ext
  rw [outgoingD5ProductForward_cap]
  have hr := outgoingD5Forward_original N q₀ q hq
  change outgoingD5NativeForward N q₀ (originalBoxPos q) =
    (outgoingGraphCapHomeomorph x d n
      (outgoingFullProductHomeomorph x d n hn ((outgoingFullProductHomeomorph x d n hn).symm (N.L q)))).val
  rw [Homeomorph.apply_symm_apply]
  exact hr

/-- The exact original clock and physical boundary point survive the native product readback. -/
theorem outgoingD5ProductForward_sameParameter (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀) :
    ((outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).1.val.2,
      (outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).2) = (N.L q).val.1 := by
  rw [outgoingD5ProductForward_original]
  exact outgoingFullProductHomeomorph_inverse_parameter x d n hn (N.L q)

theorem outgoingD5ProductForward_sameClock (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀) :
    (outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).2 = (N.L q).val.1.2 :=
  congrArg Prod.snd (outgoingD5ProductForward_sameParameter N q₀ q hq)

theorem outgoingD5ProductForward_retained (q : axisBox a N.radius)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀) :
    originalCollarAmbient x d S.completion true
      ((outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).1.val.2,
        (outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).2) =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q) := by
  rw [outgoingD5ProductForward_sameParameter]
  exact N.post q

#print axioms outgoingD5ProductHomeomorph
#print axioms outgoingD5ProductForward_sameClock
#print axioms outgoingD5ProductForward_retained

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
