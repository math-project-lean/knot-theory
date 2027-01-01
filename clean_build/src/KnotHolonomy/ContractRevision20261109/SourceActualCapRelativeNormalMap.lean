import KnotHolonomy.ContractRevision20261109.SourceActualCapAlignedBoundaryGerm
import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCutoff

/-!
The actual relative normal-map germ on the entire original SOURCE cap.
The generated cutoff pastes the prescribed boundary tube to the original
normal quotient frame. The vertical derivative has quotient identity at
all cap points. No uniform embedded tube or cover is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapNormalComplement SourceActualCapNormalCoordinateSmooth
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryWeight : CapSurface x → ℝ := actualCapBoundaryCutoff x d

theorem capBoundaryWeight_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (capBoundaryWeight x d) :=
  actualCapBoundaryCutoff_smooth x d

theorem capBoundaryWeight_zero (p : CapSurface x) (hp : p∉capBoundaryRegion x d) :
    capBoundaryWeight x d p=0 := by
  by_contra hn
  exact hp (actualCapBoundaryCutoff_support x d (subset_closure hn))

def capLinearNormalMap (p : CapSurface x) (z : ℝ × ℝ) : E4 :=
  (sourceCap x d).map p+capNormalFrame x d p z

theorem capLinearNormalMap_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capLinearNormalMap x d q.1 q.2) :=
  ((sourceCap x d).map.contMDiff.comp (g := (sourceCap x d).map) (f := Prod.fst)
    contMDiff_fst).add (capNormalFrame_joint_smooth x d)

def capRelativeNormalMap (p : CapSurface x) (z : ℝ × ℝ) : E4 :=
  capLinearNormalMap x d p z+capBoundaryWeight x d p •
    (capAlignedBoundaryGerm x d p z-capLinearNormalMap x d p z)

theorem capRelativeNormalMap_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) := by
  intro q
  by_cases hp : q.1∈capBoundaryRegion x d
  · have hχ : ContMDiffAt (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞
        (fun r : CapSurface x × (ℝ × ℝ) => capBoundaryWeight x d r.1) q :=
      (capBoundaryWeight_smooth x d).contMDiffAt.comp
        (g := capBoundaryWeight x d) (f := Prod.fst) q contMDiffAt_fst
    exact (capLinearNormalMap_smooth x d).contMDiffAt.add
      (hχ.smul ((capAlignedBoundaryGerm_smoothAt x d q.1 hp q.2).sub
        (capLinearNormalMap_smooth x d).contMDiffAt))
  · have hn : q.1∉tsupport (capBoundaryWeight x d) :=
      fun h => hp (actualCapBoundaryCutoff_support x d h)
    have hzero : capBoundaryWeight x d=ᶠ[𝓝 q.1] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    apply (capLinearNormalMap_smooth x d).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hzero.comp_tendsto (continuous_fst.continuousAt :
      ContinuousAt (Prod.fst : CapSurface x × (ℝ × ℝ) → CapSurface x) q)] with r hr
    change capBoundaryWeight x d r.1=0 at hr
    simp only [capRelativeNormalMap,hr,zero_smul,add_zero]

theorem capRelativeNormalMap_axis (p : CapSurface x) :
    capRelativeNormalMap x d p 0=(sourceCap x d).map p := by
  by_cases hp : p∈capBoundaryRegion x d
  · simp only [capRelativeNormalMap,capLinearNormalMap,map_zero,add_zero,
      capAlignedBoundaryGerm_axis x d p hp,sub_self,smul_zero]
  · simp only [capRelativeNormalMap,capBoundaryWeight_zero x d p hp,zero_smul,add_zero,
      capLinearNormalMap,map_zero]

theorem capRelativeNormalMap_boundary_germ (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    ∀ᶠ q in 𝓝 p, ∀ z : ℝ × ℝ,
      capRelativeNormalMap x d q z=capAlignedBoundaryGerm x d q z := by
  filter_upwards [actualCapBoundaryCutoff_one x d p hp] with q hq
  intro z
  change capLinearNormalMap x d q z+capBoundaryWeight x d q •
    (capAlignedBoundaryGerm x d q z-capLinearNormalMap x d q z)=_
  rw [show capBoundaryWeight x d q=1 from hq,one_smul]
  abel

def capRelativeNormalDerivative (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] E4 :=
  capNormalFrame x d p+capBoundaryWeight x d p •
    (capAlignedBoundaryDerivative x d p-capNormalFrame x d p)

theorem capLinearNormalMap_hasFDerivAt (p : CapSurface x) :
    HasFDerivAt (capLinearNormalMap x d p) (capNormalFrame x d p) 0 := by
  unfold capLinearNormalMap
  convert (hasFDerivAt_const ((sourceCap x d).map p) (0 : ℝ × ℝ)).add
    (capNormalFrame x d p).hasFDerivAt using 1 <;> first | rfl | simp

theorem capRelativeNormalMap_hasFDerivAt (p : CapSurface x) :
    HasFDerivAt (capRelativeNormalMap x d p) (capRelativeNormalDerivative x d p) 0 := by
  have hQ := capLinearNormalMap_hasFDerivAt x d p
  exact hQ.add (((capAlignedBoundaryGerm_hasFDerivAt x d p).sub hQ).const_smul
    (capBoundaryWeight x d p))

theorem capRelativeNormalDerivative_quotient (p : CapSurface x) (z : ℝ × ℝ) :
    capNormalCoordinates x d p (capRelativeNormalDerivative x d p z)=z := by
  change capNormalCoordinates x d p (capNormalFrame x d p z+
    capBoundaryWeight x d p •(capAlignedBoundaryDerivative x d p z-capNormalFrame x d p z))=z
  by_cases hp : p∈capBoundaryRegion x d
  · rw [map_add,map_smul,map_sub,capNormalCoordinates_frame,
      capAlignedBoundaryDerivative_quotient x d p hp]
    simp
  · simp only [capBoundaryWeight_zero x d p hp,zero_smul,
      add_zero,capNormalCoordinates_frame]

def capRelativeTotalDerivative (p : CapSurface x) :
    (TangentSpace boundaryModel p × (ℝ × ℝ)) →L[ℝ] E4 :=
  (mvfderiv boundaryModel (sourceCap x d).map p).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace boundaryModel p) (ℝ × ℝ))+
    (capRelativeNormalDerivative x d p).comp
      (ContinuousLinearMap.snd ℝ (TangentSpace boundaryModel p) (ℝ × ℝ))

theorem capRelativeTotalDerivative_injective (p : CapSurface x) :
    Injective (capRelativeTotalDerivative x d p) := by
  apply (capRelativeTotalDerivative x d p).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  change mvfderiv boundaryModel (sourceCap x d).map p w.1+
    capRelativeNormalDerivative x d p w.2=0 at hw
  have hz := congrArg (capNormalCoordinates x d p) hw
  simp only [map_add,capNormalCoordinates_tangent,capRelativeNormalDerivative_quotient,
    zero_add,map_zero] at hz
  have hv : mvfderiv boundaryModel (sourceCap x d).map p w.1=0 := by
    simpa only [hz,map_zero,add_zero] using hw
  have he : capTotalDerivative x d p (w.1,0)=capTotalDerivative x d p 0 := by
    rw [map_zero]
    change mvfderiv boundaryModel (sourceCap x d).map p w.1+capNormalFrame x d p 0=0
    rw [hv,map_zero,add_zero]
  have h := capTotalDerivative_injective x d p he
  have hv0 : w.1=0 :=
    congrArg (fun u : TangentSpace boundaryModel p × (ℝ × ℝ) => u.1) h
  exact Prod.ext hv0 hz

theorem capRelativeTotalDerivative_bijective (p : CapSurface x) :
    Bijective (capRelativeTotalDerivative x d p) := by
  have hd : Module.finrank ℝ (TangentSpace boundaryModel p × (ℝ × ℝ))=
      Module.finrank ℝ E4 := (capNormalSplitting x d p).toLinearEquiv.finrank_eq
  exact ⟨capRelativeTotalDerivative_injective x d p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (capRelativeTotalDerivative_injective x d p)⟩

/-- The generated linear splitting is the actual differential of the pasted map. -/
theorem capRelativeNormalMap_mvfderiv_zero (p : CapSurface x)
    (w : TangentSpace (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) (p,(0 : ℝ × ℝ))) :
    mvfderiv (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ))
      (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) (p,0) w=
      mvfderiv boundaryModel (sourceCap x d).map p w.1+
        capRelativeNormalDerivative x d p w.2 := by
  change mfderiv (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4)
    (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) (p,0) w=_
  rw [mfderiv_prod_eq_add_apply
    ((capRelativeNormalMap_smooth x d (p,0)).mdifferentiableAt (by simp))]
  have hz : (fun r : CapSurface x => capRelativeNormalMap x d r 0)=(sourceCap x d).map :=
    funext (capRelativeNormalMap_axis x d)
  rw [hz]
  have hf : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E4) (capRelativeNormalMap x d p) 0=
      capRelativeNormalDerivative x d p := by
    rw [mfderiv_eq_fderiv,(capRelativeNormalMap_hasFDerivAt x d p).fderiv]
    rfl
  rw [hf]
  rfl

theorem capRelativeNormalMap_mfderiv_zero_injective (p : CapSurface x) :
    Injective (mfderiv (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4)
      (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) (p,0)) := by
  intro u v huv
  apply capRelativeTotalDerivative_injective x d p
  change mvfderiv boundaryModel (sourceCap x d).map p u.1+
      capRelativeNormalDerivative x d p u.2=
    mvfderiv boundaryModel (sourceCap x d).map p v.1+capRelativeNormalDerivative x d p v.2
  rw [←capRelativeNormalMap_mvfderiv_zero x d p u,
    ←capRelativeNormalMap_mvfderiv_zero x d p v]
  exact huv

theorem capRelativeNormalMap_mfderiv_zero_bijective (p : CapSurface x) :
    Bijective (mfderiv (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4)
      (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) (p,0)) := by
  have hd : Module.finrank ℝ
      (TangentSpace (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) (p,(0 : ℝ × ℝ)))=
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E4) (capRelativeNormalMap x d p 0)) :=
    (capNormalSplitting x d p).toLinearEquiv.finrank_eq
  exact ⟨capRelativeNormalMap_mfderiv_zero_injective x d p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (capRelativeNormalMap_mfderiv_zero_injective x d p)⟩

#print axioms capRelativeNormalMap_mfderiv_zero_bijective

#print axioms capRelativeNormalMap_smooth
#print axioms capRelativeNormalMap_boundary_germ
#print axioms capRelativeNormalDerivative_quotient
#print axioms capRelativeTotalDerivative_bijective
end KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMap
