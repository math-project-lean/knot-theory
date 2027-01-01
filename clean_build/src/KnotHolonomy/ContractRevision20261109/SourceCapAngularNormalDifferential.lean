import KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalBox
import KnotHolonomy.ContractRevision20261109.SourceCapSourceNormalSign

/-! Differentiate the literal finite angular normal box at the SAME cap.
Its quotient in the SOURCE radial/positive-normal frame is a positive
diagonal map. This is an actual derivative calculation, not a degree or
intersection-number assignment. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapCoorientation SourceActualCapNormalComplement
open SourceActualCurtainNormalRibbon SourceCapAngularCone SourceCapAngularNormalBox
open SeifertRadialPushIn (ambient)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def angularNormalDerivative (p : CapSurface x) : (ℝ×ℝ)→L[ℝ]E4 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ambient (sourceCapSphereEmbedding x d) p)+
    capRadialScale x d p • ((ribbonNormalCLM x d p).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem angularNormalPoint_hasFDerivAt (p : CapSurface x) :
    HasFDerivAt (capAngularNormalPoint x d p) (angularNormalDerivative x d p) 0 := by
  have hr:HasFDerivAt (fun w:ℝ×ℝ=>capRadialScale x d p+w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) 0:=by
    convert (hasFDerivAt_const (capRadialScale x d p) (0:ℝ×ℝ)).add
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1 <;> first | rfl | simp
  have hz:HasFDerivAt (fun w:ℝ×ℝ=>curtainRibbonAmbient x d (p,w.2))
      ((ribbonNormalCLM x d p).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0:=by
    convert (curtainRibbonAmbient_fiber_derivative x d p).comp (0:ℝ×ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt using 1 <;> first | rfl | simp
  convert hr.smul hz using 1 <;> first
    | rfl
    | simp [angularNormalDerivative,curtainRibbonAmbient_zero,add_comm]

theorem angularNormalDerivative_apply (p : CapSurface x) (w : ℝ×ℝ) :
    angularNormalDerivative x d p w=
      w.1•ambient (sourceCapSphereEmbedding x d) p+
        (capRadialScale x d p*w.2)•capUnitTransverse x d p := by
  change w.1•ambient (sourceCapSphereEmbedding x d) p+
    capRadialScale x d p•(w.2•capUnitTransverse x d p)=_
  rw [smul_smul]

def angularQuotientScale (p : CapSurface x) : ℝ :=
  capRadialScale x d p*‖capTransverse x d p‖⁻¹

theorem angularQuotientScale_pos (p : CapSurface x) : 0<angularQuotientScale x d p :=
  mul_pos (capRadialScale_pos x d p) (inv_pos.mpr (norm_pos_iff.mpr (capTransverse_ne_zero x d p)))

theorem angularNormalDerivative_source_frame (p : CapSurface x) (w : ℝ×ℝ) :
    angularNormalDerivative x d p w=
      capNormalFrame x d p (w.1,angularQuotientScale x d p*w.2) := by
  rw [angularNormalDerivative_apply,capNormalFrame_apply,capUnitTransverse,smul_smul]
  unfold angularQuotientScale
  congr 2
  ring

theorem angularNormalDerivative_source_quotient (p : CapSurface x) (w : ℝ×ℝ) :
    capNormalCoordinates x d p (angularNormalDerivative x d p w)=
      (w.1,angularQuotientScale x d p*w.2) := by
  rw [angularNormalDerivative_source_frame,capNormalCoordinates_frame]

def angularQuotientEquiv (p : CapSurface x) : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ) where
  toFun w:=(w.1,angularQuotientScale x d p*w.2)
  invFun w:=(w.1,(angularQuotientScale x d p)⁻¹*w.2)
  left_inv w:=by
    apply Prod.ext
    · rfl
    · exact inv_mul_cancel_left₀ (angularQuotientScale_pos x d p).ne' w.2
  right_inv w:=by
    apply Prod.ext
    · rfl
    · exact mul_inv_cancel_left₀ (angularQuotientScale_pos x d p).ne' w.2
  map_add' u v:=by ext <;> simp [mul_add]
  map_smul' c v:=by ext <;> simp [mul_left_comm]
  continuous_toFun:=continuous_fst.prodMk (continuous_const.mul continuous_snd)
  continuous_invFun:=continuous_fst.prodMk (continuous_const.mul continuous_snd)

theorem angularNormalDerivative_quotient_equiv (p : CapSurface x) :
    (capNormalCoordinates x d p).comp (angularNormalDerivative x d p)=
      (angularQuotientEquiv x d p).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  exact angularNormalDerivative_source_quotient x d p w

#print axioms angularNormalPoint_hasFDerivAt
#print axioms angularNormalDerivative_source_quotient
end KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalDifferential
