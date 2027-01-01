import KnotHolonomy.ContractRevision20261109.SourceActualCapIntrinsicCollar

/-!
Actual smooth normal-coordinate conversion on the generated cap collar.
The matrix is the derivative of the original native boundary-tube normal
readout; its inverse is proved before smooth inversion is used. This is a
real linear coordinate conversion, not a claim that an arbitrary real
matrix has a smooth root in a cyclic normal cover.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormalTrivialization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff SourceActualCapRelativeNormalMap
open SourceActualCapBoundaryInjectivity SourceActualCapUniformInjectivity SourceActualCapBallTube
open SourceActualCapIntrinsicCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capBoundaryNormalTransition_isInvertible (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) : (capBoundaryNormalTransition x d p).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (capBoundaryNormalTransition x d p).toLinearMap
    (capBoundaryNormalTransition_bijective x d p hp)).toContinuousLinearEquiv,rfl⟩

def capBoundaryNormalInverse (p : CapSurface x) : NormalE2 →L[ℝ] (ℝ × ℝ) :=
  (capBoundaryNormalTransition x d p).inverse

theorem capBoundaryNormalInverse_left (p : CapSurface x) (hp : p∈capBoundaryRegion x d)
    (z : ℝ × ℝ) : capBoundaryNormalInverse x d p (capBoundaryNormalTransition x d p z)=z :=
  (capBoundaryNormalTransition_isInvertible x d p hp).inverse_apply_self z

theorem capBoundaryNormalInverse_right (p : CapSurface x) (hp : p∈capBoundaryRegion x d)
    (v : NormalE2) : capBoundaryNormalTransition x d p (capBoundaryNormalInverse x d p v)=v := by
  rcases (capBoundaryNormalTransition_bijective x d p hp).2 v with ⟨z,rfl⟩
  rw [capBoundaryNormalInverse_left x d p hp z]

theorem capBoundaryNormalInverse_smoothAt (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    ContMDiffAt boundaryModel 𝓘(ℝ,NormalE2 →L[ℝ] (ℝ × ℝ)) ∞ (capBoundaryNormalInverse x d) p :=
  (SourceSmoothLinearInverse.invertibleLinearInverse_contDiffAt
    (capBoundaryNormalTransition_isInvertible x d p hp)).contMDiffAt.comp p
      (capBoundaryNormalTransition_smoothAt x d p hp)

abbrev CollarNormalSource := CapCollarSource x d × NormalE2
abbrev CollarNormalModel := CapCollarModel.prod 𝓘(ℝ,NormalE2)

def capBoundaryNormalChart (q : CapNormalSource x) : CollarNormalSource x d :=
  (capIntrinsicCollarInverse x d q.1,capBoundaryNormalTransition x d q.1 q.2)

def capBoundaryNormalChartInverse (q : CollarNormalSource x d) : CapNormalSource x :=
  (capCollarParameter x d q.1,capBoundaryNormalInverse x d (capCollarParameter x d q.1) q.2)

theorem capBoundaryNormalChart_smooth :
    ContMDiffOn (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) (CollarNormalModel)
      ∞ (capBoundaryNormalChart x d) (capIntrinsicCollarRegion x d ×ˢ univ) := by
  have hb : ContMDiffOn (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) CapCollarModel ∞
      (fun q : CapNormalSource x => capIntrinsicCollarInverse x d q.1)
      (capIntrinsicCollarRegion x d ×ˢ univ) :=
    (capIntrinsicCollarInverse_smooth x d).comp contMDiff_fst.contMDiffOn (fun _ h => h.1)
  apply hb.prodMk
  intro q hq
  exact (((capBoundaryNormalTransition_smoothAt x d q.1 hq.1.1).comp
    (g := capBoundaryNormalTransition x d) (f := Prod.fst) q contMDiffAt_fst).clm_apply
      contMDiffAt_snd).contMDiffWithinAt

theorem capBoundaryNormalChartInverse_smooth :
    ContMDiff CollarNormalModel (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) ∞
      (capBoundaryNormalChartInverse x d) := by
  have hp : ContMDiff CollarNormalModel boundaryModel ∞
      (fun q : CollarNormalSource x d => capCollarParameter x d q.1) :=
    (capCollarParameter_smooth x d).comp contMDiff_fst
  intro q
  exact (hp q).prodMk (((capBoundaryNormalInverse_smoothAt x d
    (capCollarParameter x d q.1) (capCollarParameter_mem_region x d q.1)).comp
      (g := capBoundaryNormalInverse x d)
      (f := fun q : CollarNormalSource x d => capCollarParameter x d q.1) q (hp q)).clm_apply
        contMDiffAt_snd)

theorem capBoundaryNormalChart_left (q : CapNormalSource x)
    (hq : q∈capIntrinsicCollarRegion x d ×ˢ univ) :
    capBoundaryNormalChartInverse x d (capBoundaryNormalChart x d q)=q := by
  unfold capBoundaryNormalChartInverse capBoundaryNormalChart
  rw [capIntrinsicCollarInverse_right x d q.1 hq.1,
    capBoundaryNormalInverse_left x d q.1 hq.1.1]

theorem capBoundaryNormalChart_right (q : CollarNormalSource x d) :
    capBoundaryNormalChart x d (capBoundaryNormalChartInverse x d q)=q := by
  unfold capBoundaryNormalChartInverse capBoundaryNormalChart
  rw [capIntrinsicCollarInverse_left x d q.1,
    capBoundaryNormalInverse_right x d (capCollarParameter x d q.1)
      (capCollarParameter_mem_region x d q.1)]

def capBoundaryNormalTrivialization :
    PartialDiffeomorph (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) CollarNormalModel
      (CapNormalSource x) (CollarNormalSource x d) ∞ where
  toPartialEquiv := {
    toFun := capBoundaryNormalChart x d
    invFun := capBoundaryNormalChartInverse x d
    source := capIntrinsicCollarRegion x d ×ˢ univ
    target := capIntrinsicCollarSource x d ×ˢ univ
    map_source' := fun _ h => ⟨(capIntrinsicCollar x d).map_target h.1,mem_univ _⟩
    map_target' := fun _ h => ⟨(capIntrinsicCollar x d).map_source h.1,mem_univ _⟩
    left_inv' := capBoundaryNormalChart_left x d
    right_inv' := fun q _ => capBoundaryNormalChart_right x d q }
  open_source := (capIntrinsicCollarRegion_isOpen x d).prod isOpen_univ
  open_target := (capIntrinsicCollarSource_isOpen x d).prod isOpen_univ
  contMDiffOn_toFun := capBoundaryNormalChart_smooth x d
  contMDiffOn_invFun := (capBoundaryNormalChartInverse_smooth x d).contMDiffOn

#print axioms capBoundaryNormalInverse_smoothAt
#print axioms capBoundaryNormalTrivialization
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormalTrivialization
