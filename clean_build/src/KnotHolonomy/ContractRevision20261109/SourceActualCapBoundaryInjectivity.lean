import KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMap

/-!
Actual injective boundary neighborhoods of the relative normal-map germ.
Both the domain and its normal quotient alignment are generated from the
original prescribed tube and the already constructed boundary cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryInjectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff SourceActualCapRelativeNormalMap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryGermDomain : Set (CapSurface x × (ℝ × ℝ)) :=
  {q | q.1∈capBoundaryRegion x d ∧
    ‖capBoundaryNormalTransition x d q.1 q.2‖<KnotTubularNeighborhood.tubeRadius d.representative}

theorem capBoundaryGermDomain_isOpen : IsOpen (capBoundaryGermDomain x d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have ha : ContMDiffAt (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,NormalE2) ∞
      (fun r : CapSurface x × (ℝ × ℝ) => capBoundaryNormalTransition x d r.1 r.2) q :=
    ((capBoundaryNormalTransition_smoothAt x d q.1 hq.1).comp
      (g := capBoundaryNormalTransition x d) (f := Prod.fst) q
      contMDiffAt_fst).clm_apply contMDiffAt_snd
  have hR : {r : CapSurface x × (ℝ × ℝ) | r.1 ∈ capBoundaryRegion x d}∈𝓝 q :=
    ((capBoundaryRegion_isOpen x d).preimage continuous_fst).mem_nhds hq.1
  exact inter_mem hR (ha.continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds hq.2))

theorem capBoundaryGermDomain_zero (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    (p,(0 : ℝ × ℝ))∈capBoundaryGermDomain x d := by
  refine ⟨hp,?_⟩
  simpa only [map_zero,norm_zero] using KnotTubularNeighborhood.tubeRadius_pos d.representative

theorem capBoundaryGermDomain_tubeSource (q : CapSurface x × (ℝ × ℝ))
    (hq : q∈capBoundaryGermDomain x d) :
    (((capBoundaryCoordinates x d q.1).1.1,capBoundaryNormalTransition x d q.1 q.2),
      (capBoundaryCoordinates x d q.1).2)∈(capBoundaryTube x d).source :=
  (capBoundaryTube_source_iff x d _).mpr ⟨hq.2,
    ((capBoundaryTube_source_iff x d _).mp (capBoundaryCoordinates_source x d q.1 hq.1)).2⟩

theorem capAlignedBoundaryGerm_injOn :
    InjOn (fun q : CapSurface x × (ℝ × ℝ) => capAlignedBoundaryGerm x d q.1 q.2)
      (capBoundaryGermDomain x d) := by
  intro q hq r hr he
  have hB := (capBoundaryTube x d).injOn (capBoundaryGermDomain_tubeSource x d q hq)
    (capBoundaryGermDomain_tubeSource x d r hr) he
  have hk := congrArg (fun a : BoundaryTubeSource => a.1.1) hB
  have ht := congrArg (fun a : BoundaryTubeSource => a.2) hB
  have hcoord : capBoundaryCoordinates x d q.1=capBoundaryCoordinates x d r.1 := by
    apply Prod.ext
    · exact Prod.ext hk ((capBoundaryCoordinates_normal_zero x d q.1 hq.1).trans
        (capBoundaryCoordinates_normal_zero x d r.1 hr.1).symm)
    · exact ht
  have hp : q.1=r.1 := (sourceCap x d).map.isEmbedding.injective
    ((capBoundaryCoordinates_value x d q.1 hq.1).symm.trans
      ((congrArg (capBoundaryTube x d) hcoord).trans
        (capBoundaryCoordinates_value x d r.1 hr.1)))
  apply Prod.ext hp
  apply (capBoundaryNormalTransition_bijective x d q.1 hq.1).1
  have hn := congrArg (fun a : BoundaryTubeSource => a.1.2) hB
  change capBoundaryNormalTransition x d q.1 q.2=
    capBoundaryNormalTransition x d r.1 r.2 at hn
  rw [←hp] at hn
  exact hn

theorem capRelativeNormalMap_boundary_locally_injective (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    ∃ U : Set (CapSurface x × (ℝ × ℝ)), IsOpen U ∧ (p,0)∈U ∧
      InjOn (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) U := by
  have hone := actualCapBoundaryCutoff_one x d p hp
  obtain ⟨W,hWsub,hW,hpW⟩ := mem_nhds_iff.mp hone
  let U : Set (CapSurface x × (ℝ × ℝ)) := (W ×ˢ univ)∩capBoundaryGermDomain x d
  refine ⟨U,(hW.prod isOpen_univ).inter (capBoundaryGermDomain_isOpen x d),
    ⟨⟨hpW,mem_univ _⟩,capBoundaryGermDomain_zero x d p
      (capBoundaryRegion_contains_boundary x d p hp)⟩,?_⟩
  have hs (q : CapSurface x × (ℝ × ℝ)) (hq : q∈U) :
      capRelativeNormalMap x d q.1 q.2=capAlignedBoundaryGerm x d q.1 q.2 := by
    change capLinearNormalMap x d q.1 q.2+capBoundaryWeight x d q.1 •
      (capAlignedBoundaryGerm x d q.1 q.2-capLinearNormalMap x d q.1 q.2)=_
    rw [show capBoundaryWeight x d q.1=1 from hWsub hq.1.1,one_smul]
    abel
  intro q hq r hr he
  apply capAlignedBoundaryGerm_injOn x d hq.2 hr.2
  exact (hs q hq).symm.trans (he.trans (hs r hr))

#print axioms capAlignedBoundaryGerm_injOn
#print axioms capRelativeNormalMap_boundary_locally_injective
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryInjectivity
