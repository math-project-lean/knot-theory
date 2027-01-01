import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCoordinateSmooth

/-!
The prescribed canonical boundary tube read on the same actual cap collar.
The region and coordinates come from the actual partial diffeomorphism and
the original cap inclusion. The normal coordinate vanishes on the entire cap
inside this region; its derivative therefore annihilates the original tangent.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SeifertRadialPushIn (ballDefiner)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSphereCoordinates SourceActualCapBoundaryTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryRegion : Set (CapSurface x) :=
  (sourceCap x d).map ⁻¹' (capBoundaryTube x d).target

theorem capBoundaryRegion_isOpen : IsOpen (capBoundaryRegion x d) :=
  (capBoundaryTube x d).open_target.preimage (sourceCap x d).map.contMDiff.continuous

theorem capBoundaryRegion_contains_boundary (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) : p∈capBoundaryRegion x d := by
  have hP : (sourceCap x d).map p∈range (ambientKnot d.representative) :=
    sourceCap_exact_boundary x d ▸ ⟨p,hp,rfl⟩
  obtain ⟨z,hz⟩ := hP
  have hs : ((z,0),0)∈(capBoundaryTube x d).source := by
    rw [capBoundaryTube_source_iff]
    exact ⟨by simpa only [norm_zero] using KnotTubularNeighborhood.tubeRadius_pos d.representative,
      neg_neg_of_pos (actualCapSphereFlowData x d).width_pos,
      (actualCapSphereFlowData x d).width_pos⟩
  have h := (capBoundaryTube x d).map_source hs
  have he : capBoundaryTube x d ((z,0),0)=(sourceCap x d).map p := by
    rw [capBoundaryTube_time_zero,KnotTubeMap.tubeMap_zero]
    exact hz
  change (sourceCap x d).map p∈(capBoundaryTube x d).target
  rw [←he]
  exact h

def capBoundaryCoordinates (p : CapSurface x) : BoundaryTubeSource :=
  (capBoundaryTube x d).symm ((sourceCap x d).map p)

theorem capBoundaryCoordinates_source (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    capBoundaryCoordinates x d p∈(capBoundaryTube x d).source :=
  (capBoundaryTube x d).map_target hp

theorem capBoundaryCoordinates_value (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    capBoundaryTube x d (capBoundaryCoordinates x d p)=(sourceCap x d).map p :=
  (capBoundaryTube x d).right_inv hp

theorem capBoundaryCoordinates_normal_zero (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    (capBoundaryCoordinates x d p).1.2=0 := by
  have h := (capBoundaryTube_pair_iff x d _ (capBoundaryCoordinates_source x d p hp)).mp
    (show capBoundaryTube x d (capBoundaryCoordinates x d p)∈sourceCapDivisor x d from
      by rw [capBoundaryCoordinates_value x d p hp];exact mem_range_self p)
  exact h.1

theorem capBoundaryCoordinates_time (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    (capBoundaryCoordinates x d p).2=ballDefiner ((sourceCap x d).map p) := by
  have ht := ((capBoundaryTube_source_iff x d _).mp (capBoundaryCoordinates_source x d p hp)).2
  have he := capSphereTimeMap_time x d
    (KnotTubeMap.tubeMap d.representative (capBoundaryCoordinates x d p).1,
      (capBoundaryCoordinates x d p).2) ht
  change ballDefiner (capBoundaryTube x d (capBoundaryCoordinates x d p))=_ at he
  rw [capBoundaryCoordinates_value x d p hp] at he
  exact he.symm

theorem capBoundaryCoordinates_smooth :
    ContMDiffOn boundaryModel BoundaryTubeModel ∞ (capBoundaryCoordinates x d)
      (capBoundaryRegion x d) :=
  (capBoundaryTube x d).contMDiffOn_invFun.comp (sourceCap x d).map.contMDiff.contMDiffOn
    (fun _ h => h)

/-- Literal original normal coordinate, including its smooth full-axis value. -/
def boundaryTubeNormal (y : E4) : KnotNormalTwoFrame.E2 :=
  ((capBoundaryTube x d).symm y).1.2

theorem boundaryTubeNormal_smooth :
    ContDiffOn ℝ ∞ (boundaryTubeNormal x d) (capBoundaryTube x d).target := by
  have hproj : ContMDiff BoundaryTubeModel 𝓘(ℝ,KnotNormalTwoFrame.E2) ∞
      (fun u : BoundaryTubeSource => u.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hpOn : ContMDiffOn BoundaryTubeModel 𝓘(ℝ,KnotNormalTwoFrame.E2) ∞
      (fun u : BoundaryTubeSource => u.1.2) univ := hproj.contMDiffOn
  exact (hpOn.comp (capBoundaryTube x d).contMDiffOn_invFun
    (fun _ _ => mem_univ _)).contDiffOn

def capBoundaryNormalReadout (p : CapSurface x) : E4 →L[ℝ] KnotNormalTwoFrame.E2 :=
  fderiv ℝ (boundaryTubeNormal x d) ((sourceCap x d).map p)

theorem capBoundaryNormalReadout_tangent (p : CapSurface x) (hp : p∈capBoundaryRegion x d)
    (v : TangentSpace boundaryModel p) :
    capBoundaryNormalReadout x d p (mvfderiv boundaryModel (sourceCap x d).map p v)=0 := by
  have he : (boundaryTubeNormal x d ∘ (sourceCap x d).map)=ᶠ[𝓝 p]
      (fun _ : CapSurface x => (0 : KnotNormalTwoFrame.E2)) := by
    filter_upwards [(capBoundaryRegion_isOpen x d).mem_nhds hp] with q hq
    exact capBoundaryCoordinates_normal_zero x d q hq
  have hg : mvfderiv boundaryModel (boundaryTubeNormal x d ∘ (sourceCap x d).map) p v=0 := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    simp only [mfderiv_const,ContinuousLinearMap.comp_apply,zero_apply,map_zero]
  have hN := (boundaryTubeNormal_smooth x d).contDiffAt
    ((capBoundaryTube x d).open_target.mem_nhds hp)
  rw [mvfderiv_comp_apply p (hN.contMDiffAt.mdifferentiableAt (by simp))
    ((sourceCap x d).map.contMDiff.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv] at hg
  exact hg

theorem capBoundaryNormalReadout_smoothAt (p : CapSurface x) (hp : p∈capBoundaryRegion x d) :
    ContMDiffAt boundaryModel 𝓘(ℝ,E4 →L[ℝ] KnotNormalTwoFrame.E2) ∞
      (capBoundaryNormalReadout x d) p := by
  have hN := (boundaryTubeNormal_smooth x d).contDiffAt
    ((capBoundaryTube x d).open_target.mem_nhds hp)
  exact (hN.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp p
    (sourceCap x d).map.contMDiff.contMDiffAt

#print axioms capBoundaryCoordinates_normal_zero
#print axioms capBoundaryCoordinates_time
#print axioms capBoundaryNormalReadout_tangent
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCoordinates
