import KnotHolonomy.ContractRevision20261109.SourceActualCapPairCollar

/-!
Actual relative tube on the cap collar, obtained from the unchanged knot's
proved normal disk tube and the generated pair collar.  At time zero the
map is literally the original canonical knot tube; the cap locus is exactly
normal zero and nonnegative time.  No assertion identifies this canonical
boundary tube with an arbitrary Raw full-cover atlas without a further map.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open SourceActualCapPairCollar

abbrev BoundaryTubeSource := KnotTubeMap.Source × ℝ
abbrev BoundaryTubeModel := KnotTubeMap.sourceModel.prod 𝓘(ℝ,ℝ)

def knotTubeTimeHomeomorph (K : Representative) :
    OpenPartialHomeomorph BoundaryTubeSource (S3 × ℝ) :=
  (KnotTubularNeighborhood.tubularHomeomorph K).prod (OpenPartialHomeomorph.refl ℝ)

def knotTubeTimeDiffeomorph (K : Representative) :
    PartialDiffeomorph BoundaryTubeModel SphereTimeModel BoundaryTubeSource (S3 × ℝ) ∞ :=
  { toPartialEquiv := (knotTubeTimeHomeomorph K).toPartialEquiv
    open_source := (knotTubeTimeHomeomorph K).open_source
    open_target := (knotTubeTimeHomeomorph K).open_target
    contMDiffOn_toFun := by
      exact (KnotTubeMap.tubeMap_contMDiff K).contMDiffOn.prodMap contMDiff_id.contMDiffOn
    contMDiffOn_invFun := by
      exact (KnotTubularNeighborhood.tubularHomeomorph_contMDiffOn_symm K).prodMap
        contMDiff_id.contMDiffOn }

@[simp] theorem knotTubeTimeDiffeomorph_apply (K : Representative) (p : BoundaryTubeSource) :
    knotTubeTimeDiffeomorph K p=(KnotTubeMap.tubeMap K p.1,p.2) := rfl

theorem tubeMap_mem_knot_iff (K : Representative) (p : KnotTubeMap.Source)
    (hp : ‖p.2‖<KnotTubularNeighborhood.tubeRadius K) :
    KnotTubeMap.tubeMap K p∈range K ↔ p.2=0 := by
  constructor
  · rintro ⟨s,hs⟩
    have hzero : (s,0)∈(KnotTubularNeighborhood.tubeDomainOpen K : Set KnotTubeMap.Source) := by
      change ‖(0 : KnotNormalTwoFrame.E2)‖<KnotTubularNeighborhood.tubeRadius K
      simpa only [norm_zero] using KnotTubularNeighborhood.tubeRadius_pos K
    have he : KnotTubeMap.tubeMap K p=KnotTubeMap.tubeMap K (s,0) := by
      rw [KnotTubeMap.tubeMap_zero]
      exact hs.symm
    exact congrArg Prod.snd (KnotTubularNeighborhood.tubeMap_injOn K hp hzero he)
  · intro hz
    have hp0 : p=(p.1,0) := Prod.ext rfl hz
    rw [hp0,KnotTubeMap.tubeMap_zero]
    exact mem_range_self p.1

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryTube :
    PartialDiffeomorph BoundaryTubeModel 𝓘(ℝ,E4) BoundaryTubeSource E4 ∞ :=
  (knotTubeTimeDiffeomorph d.representative).trans (capSphereCollar x d)

@[simp] theorem capBoundaryTube_apply (p : BoundaryTubeSource) :
    capBoundaryTube x d p=capFlow x d (KnotTubeMap.tubeMap d.representative p.1).val p.2 := rfl

theorem capBoundaryTube_source_iff (p : BoundaryTubeSource) :
    p∈(capBoundaryTube x d).source ↔
      ‖p.1.2‖<KnotTubularNeighborhood.tubeRadius d.representative ∧
        p.2∈Ioo (-capFlowWidth x d) (capFlowWidth x d) := by
  change ((‖p.1.2‖<KnotTubularNeighborhood.tubeRadius d.representative ∧ p.2∈univ) ∧
    p.2∈Ioo (-capFlowWidth x d) (capFlowWidth x d)) ↔ _
  simp only [mem_univ,and_true]

/-- The original knot tube is retained pointwise on the original boundary. -/
theorem capBoundaryTube_time_zero (p : KnotTubeMap.Source) :
    capBoundaryTube x d (p,0)=(KnotTubeMap.tubeMap d.representative p : E4) :=
  (actualCapSphereFlowData x d).zero _

theorem capBoundaryTube_axis_value (z : Circle) (t : ℝ) :
    capBoundaryTube x d ((z,0),t)=capFlow x d (d.representative z).val t := by
  rw [capBoundaryTube_apply,KnotTubeMap.tubeMap_zero]

theorem capBoundaryTube_pair_iff (p : BoundaryTubeSource)
    (hp : p∈(capBoundaryTube x d).source) :
    capBoundaryTube x d p∈sourceCapDivisor x d ↔ p.1.2=0 ∧ 0≤p.2 := by
  obtain ⟨hn,ht⟩ := (capBoundaryTube_source_iff x d p).mp hp
  have h := capSphereTimeMap_pair_iff x d (KnotTubeMap.tubeMap d.representative p.1,p.2) ht
  rw [tubeMap_mem_knot_iff d.representative p.1 hn] at h
  exact h

theorem capBoundaryTube_ball_iff (p : BoundaryTubeSource)
    (hp : p∈(capBoundaryTube x d).source) :
    capBoundaryTube x d p∈closedBall (0 : E4) 1 ↔ 0≤p.2 :=
  capSphereTimeMap_closedBall_iff x d (KnotTubeMap.tubeMap d.representative p.1,p.2)
    ((capBoundaryTube_source_iff x d p).mp hp).2

theorem capBoundaryTube_sphere_iff (p : BoundaryTubeSource)
    (hp : p∈(capBoundaryTube x d).source) :
    capBoundaryTube x d p∈sphere (0 : E4) 1 ↔ p.2=0 :=
  capSphereTimeMap_boundary_iff x d (KnotTubeMap.tubeMap d.representative p.1,p.2)
    ((capBoundaryTube_source_iff x d p).mp hp).2

#print axioms capBoundaryTube
#print axioms capBoundaryTube_time_zero
#print axioms capBoundaryTube_pair_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryTube
