import KnotHolonomy.ContractRevision20261109.SourceOrientedAffineSphereHomotopy

/-! The SAME original finite cap normal map in normalized affine raw
coordinates. Both original raw loops pass through one globally injective
sphere-chart family; no loop-specific smallness is needed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapAffineChartPair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapSmallConePair SourceCapFiniteLocalNormal SourceCapRawNormalPair
open SourceCapRawChartPair SourceDisjointCircleConeHomotopy SourceJointCircleConeHomotopy
open SourceOrientedAffineSphereHomotopy

def affineChartCircle (L : C(Circle,RawSpace)) : C(Circle,S3) where
  toFun c:=affineSpherePoint 0 (L c)
  continuous_toFun:=by
    have h:Continuous (fun c:Circle=>((0:ℝ),L c)):=continuous_const.prodMk L.continuous
    exact affineSpherePoint_joint_continuous.comp (f:=fun c:Circle=>((0:ℝ),L c)) h

def stereoAffineCircleFamily (L : C(Circle,RawSpace)) : C(I×Circle,S3) :=
  rawAffineSphereHomotopy.comp ⟨fun q=>(q.1,L q.2),continuous_fst.prodMk (L.continuous.comp continuous_snd)⟩

theorem stereoAffineCircleFamily_zero (L : C(Circle,RawSpace)) :
    (stereoAffineCircleFamily L).curry 0=capChartCircle L := by
  apply ContinuousMap.ext
  intro c
  exact rawAffineSphereHomotopy_zero (L c)

theorem stereoAffineCircleFamily_one (L : C(Circle,RawSpace)) :
    (stereoAffineCircleFamily L).curry 1=affineChartCircle L := by
  apply ContinuousMap.ext
  intro c
  exact rawAffineSphereHomotopy_one (L c)

theorem stereoAffineCircleFamily_disjoint (L K : C(Circle,RawSpace))
    (h : ∀c e,L c≠K e) (s : I) (c e : Circle) :
    stereoAffineCircleFamily L (s,c)≠stereoAffineCircleFamily K (s,e) :=
  fun he=>h c e (rawAffineSphereHomotopy_injective s he)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAffineChartNormalPair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) : coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  quarterConePair (affineChartCircle (capRawFirstCircle x d γ positive))
    (affineChartCircle (capRawSecondCircle x d η))
    (fun c e he=>capRawCircles_disjoint x d γ η positive c e
      (affineSpherePoint_injective 0 le_rfl he))

def capStereoAffinePairHomotopy {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) : TopPair.Homotopy (capRawChartNormalPair x d γ η positive)
      (capAffineChartNormalPair x d γ η positive) := by
  have h:=quarterConeJointPairHomotopy
    (stereoAffineCircleFamily (capRawFirstCircle x d γ positive))
    (stereoAffineCircleFamily (capRawSecondCircle x d η))
    (stereoAffineCircleFamily_disjoint _ _ (capRawCircles_disjoint x d γ η positive))
  simpa only [stereoAffineCircleFamily_zero,stereoAffineCircleFamily_one,
    capRawChartNormalPair,capAffineChartNormalPair] using h

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capActualSmallDifference_homologyFour_affine (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capAffineChartNormalPair x d γ η (!other)) R 4 :=
  (capActualSmallDifference_homologyFour_rawChart x d R γ η positive other).trans
    ((capStereoAffinePairHomotopy x d γ η (!other)).congr_singularHomologyMap R 4)

#print axioms capStereoAffinePairHomotopy
#print axioms capActualSmallDifference_homologyFour_affine
end KnotHolonomy.ContractRevision20261109.SourceCapAffineChartPair
