import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCoordinates

/-!
The actual normal fiber derivative of the prescribed boundary tube has the
original inverse-normal readout as a right inverse. Its induced map on the
same cap normal quotient is therefore an internally generated isomorphism.
No boundary frame is assumed to extend through the cap.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSphereCoordinates SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates
open SourceActualCapNormalComplement SourceActualCapNormalCoordinateSmooth

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨finrank_euclideanSpace_fin⟩
abbrev NormalE2 := KnotNormalTwoFrame.E2
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capBoundaryTube_global_smooth :
    ContMDiff BoundaryTubeModel 𝓘(ℝ,E4) ∞ (capBoundaryTube x d) := by
  have hK : ContMDiff KnotTubeMap.sourceModel 𝓘(ℝ,E4) ∞
      (fun z : KnotTubeMap.Source => (KnotTubeMap.tubeMap d.representative z : E4)) :=
    contMDiff_coe_sphere.comp (KnotTubeMap.tubeMap_contMDiff d.representative)
  exact (actualCapSphereFlowData x d).smooth.contMDiff.comp
    ((hK.comp contMDiff_fst).prodMk_space contMDiff_snd)

def capBoundaryFiber (p : CapSurface x) (v : NormalE2) : E4 :=
  capBoundaryTube x d (((capBoundaryCoordinates x d p).1.1,v),
    (capBoundaryCoordinates x d p).2)

theorem capBoundaryFiber_smooth (p : CapSurface x) : ContDiff ℝ ∞ (capBoundaryFiber x d p) := by
  have hi : ContMDiff 𝓘(ℝ,NormalE2) BoundaryTubeModel ∞
      (fun v : NormalE2 => (((capBoundaryCoordinates x d p).1.1,v),
        (capBoundaryCoordinates x d p).2)) :=
    (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  exact ((capBoundaryTube_global_smooth x d).comp hi).contDiff

theorem capBoundaryFiber_zero (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    capBoundaryFiber x d p 0=(sourceCap x d).map p := by
  have hc : (((capBoundaryCoordinates x d p).1.1,(0 : NormalE2)),
      (capBoundaryCoordinates x d p).2)=capBoundaryCoordinates x d p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact (capBoundaryCoordinates_normal_zero x d p hp).symm
    · rfl
  change capBoundaryTube x d _=_
  rw [hc,capBoundaryCoordinates_value x d p hp]

theorem capBoundaryFiber_normal_value (p : CapSurface x) (hp : p∈capBoundaryRegion x d)
    (v : NormalE2) (hv : ‖v‖<KnotTubularNeighborhood.tubeRadius d.representative) :
    boundaryTubeNormal x d (capBoundaryFiber x d p v)=v := by
  have ht := ((capBoundaryTube_source_iff x d _).mp (capBoundaryCoordinates_source x d p hp)).2
  have hs : (((capBoundaryCoordinates x d p).1.1,v),(capBoundaryCoordinates x d p).2)∈
      (capBoundaryTube x d).source := (capBoundaryTube_source_iff x d _).mpr ⟨hv,ht⟩
  exact congrArg (fun u : BoundaryTubeSource => u.1.2) ((capBoundaryTube x d).left_inv hs)

def capBoundaryFiberDerivative (p : CapSurface x) : NormalE2 →L[ℝ] E4 :=
  fderiv ℝ (capBoundaryFiber x d p) 0

theorem capBoundaryFiberDerivative_inverse (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    (capBoundaryNormalReadout x d p).comp (capBoundaryFiberDerivative x d p)=
      ContinuousLinearMap.id ℝ NormalE2 := by
  have he : (boundaryTubeNormal x d ∘ capBoundaryFiber x d p)=ᶠ[𝓝 (0 : NormalE2)] id := by
    filter_upwards [ball_mem_nhds (0 : NormalE2)
      (KnotTubularNeighborhood.tubeRadius_pos d.representative)] with v hv
    exact capBoundaryFiber_normal_value x d p hp v (mem_ball_zero_iff.mp hv)
  have hN := (boundaryTubeNormal_smooth x d).contDiffAt
    ((capBoundaryTube x d).open_target.mem_nhds hp)
  have hN' : DifferentiableAt ℝ (boundaryTubeNormal x d) (capBoundaryFiber x d p 0) :=
    capBoundaryFiber_zero x d p hp ▸ hN.differentiableAt (by simp)
  have hc := hN'.hasFDerivAt.comp 0
    ((capBoundaryFiber_smooth x d p).differentiable (by simp) 0).hasFDerivAt
  have h := (hc.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (0 : NormalE2))
  rw [capBoundaryFiber_zero x d p hp] at h
  exact h

theorem capBoundaryNormalReadout_surjective (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    Surjective (capBoundaryNormalReadout x d p) := by
  intro z
  refine ⟨capBoundaryFiberDerivative x d p z,?_⟩
  exact congrArg (fun L : NormalE2 →L[ℝ] NormalE2 => L z)
    (capBoundaryFiberDerivative_inverse x d p hp)

def capBoundaryNormalTransition (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] NormalE2 :=
  (capBoundaryNormalReadout x d p).comp (capNormalFrame x d p)

theorem capBoundaryNormalTransition_coordinates (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) (y : E4) :
    capBoundaryNormalTransition x d p (capNormalCoordinates x d p y)=
      capBoundaryNormalReadout x d p y := by
  have hs := (capNormalSplitting x d p).apply_symm_apply y
  have he := congrArg (capBoundaryNormalReadout x d p) hs
  change capBoundaryNormalReadout x d p
    (mvfderiv boundaryModel (sourceCap x d).map p ((capNormalSplitting x d p).symm y).1+
      capNormalFrame x d p ((capNormalSplitting x d p).symm y).2)=_ at he
  rw [map_add,capBoundaryNormalReadout_tangent x d p hp,zero_add] at he
  exact he

theorem capBoundaryNormalTransition_bijective (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) : Bijective (capBoundaryNormalTransition x d p) := by
  have hs : Surjective (capBoundaryNormalTransition x d p) := by
    intro z
    obtain ⟨y,hy⟩ := capBoundaryNormalReadout_surjective x d p hp z
    exact ⟨capNormalCoordinates x d p y,(capBoundaryNormalTransition_coordinates x d p hp y).trans hy⟩
  have hd : Module.finrank ℝ (ℝ × ℝ)=Module.finrank ℝ NormalE2 := by
    simp [Module.finrank_prod,NormalE2,KnotNormalTwoFrame.E2]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩

/-- The prescribed tube fiber, aligned by its generated quotient transition, has quotient identity. -/
theorem capBoundaryFiberDerivative_aligned_coordinates (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) (z : ℝ × ℝ) :
    capNormalCoordinates x d p
      (capBoundaryFiberDerivative x d p (capBoundaryNormalTransition x d p z))=z := by
  apply (capBoundaryNormalTransition_bijective x d p hp).1
  rw [capBoundaryNormalTransition_coordinates x d p hp]
  exact congrArg (fun L : NormalE2 →L[ℝ] NormalE2 => L (capBoundaryNormalTransition x d p z))
    (capBoundaryFiberDerivative_inverse x d p hp)

#print axioms capBoundaryFiberDerivative_inverse
#print axioms capBoundaryNormalTransition_bijective
#print axioms capBoundaryFiberDerivative_aligned_coordinates
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormal
