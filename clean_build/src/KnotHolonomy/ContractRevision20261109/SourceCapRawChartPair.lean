import KnotHolonomy.ContractRevision20261109.SourceCapRawSphereMotion
import KnotHolonomy.ContractRevision20261109.SourceJointCircleConeHomotopy

/-! The actual cap raw normal pair is joined to the literal original
oriented stereographic pair by the internally selected identity-start
ambient motion, with both loops transported simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval Manifold ContDiff
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawChartPair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapAngularSphereClass SourceCapFiniteRepresentativeLocation SourceCapFiniteLocalNormal
open SourceCapSmallConePair SourceCapRawOffsetRibbon SourceCapRawComparisonParameters
open SourceCapRawNormalPair SourceCapRawSphereMotion SourceDisjointCircleConeHomotopy
open SourceJointCircleConeHomotopy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capMotionCircle (L : C(Circle,Space)) : C(I×Circle,S3) :=
  (capRawSphereFamily x d).comp ⟨fun q=>(q.1,L q.2),
    continuous_fst.prodMk (L.continuous.comp continuous_snd)⟩

def capChartCircle (L : C(Circle,Space)) : C(Circle,S3) :=
  ⟨fun c=>OrientedSphereChart.embedding (L c),
    OrientedSphereChart.embedding.contMDiff.continuous.comp L.continuous⟩

def capEmbeddingCircle (L : C(Circle,Space)) : C(Circle,S3) :=
  ⟨fun c=>capRawSphereEmbedding x d (L c),
    (capRawSphereEmbedding x d).contMDiff.continuous.comp L.continuous⟩

theorem capMotionCircle_zero (L : C(Circle,Space)) :
    (capMotionCircle x d L).curry 0=capChartCircle L := by
  apply ContinuousMap.ext
  intro c
  exact capRawSphereFamily_zero x d (L c)

theorem capMotionCircle_one (L : C(Circle,Space)) :
    (capMotionCircle x d L).curry 1=capEmbeddingCircle x d L := by
  apply ContinuousMap.ext
  intro c
  exact capRawSphereFamily_one x d (L c)

theorem capMotionCircles_disjoint (L K : C(Circle,Space))
    (h : ∀c e,L c≠K e) (s : I) (c e : Circle) :
    capMotionCircle x d L (s,c)≠capMotionCircle x d K (s,e) :=
  fun he=>h c e (capRawSphereFamily_injective x d s he)

def capRawFirstCircle {p : CapSurface x} (γ : Path p p) (positive : Bool) : C(Circle,Space) where
  toFun c:=capRawInclusion x (capOriginalInteriorCircle x d γ c)+
    capRawSignedStep x d positive•capRawNormal x (capOriginalInteriorCircle x d γ c)
  continuous_toFun:=((capRawInclusion_smooth x).continuous.comp (capOriginalInteriorCircle x d γ).continuous).add
    ((continuous_const : Continuous (fun _:Circle=>capRawSignedStep x d positive)).smul
      ((capRawNormal_smooth x).continuous.comp (capOriginalInteriorCircle x d γ).continuous))

def capRawSecondCircle {p : CapSurface x} (γ : Path p p) : C(Circle,Space) where
  toFun c:=capRawInclusion x (capOriginalInteriorCircle x d γ c)
  continuous_toFun:=(capRawInclusion_smooth x).continuous.comp (capOriginalInteriorCircle x d γ).continuous

theorem capEmbeddingCircle_first {p : CapSurface x} (γ : Path p p) (positive : Bool) :
    capEmbeddingCircle x d (capRawFirstCircle x d γ positive)=capRawOffsetCircle x d γ positive := by
  apply ContinuousMap.ext
  intro c
  rfl

theorem capEmbeddingCircle_second {p : CapSurface x} (γ : Path p p) :
    capEmbeddingCircle x d (capRawSecondCircle x d γ)=
      capAngularSphereLoop x d 0 (capOriginalInteriorCircle x d γ) := by
  apply ContinuousMap.ext
  intro c
  apply Subtype.ext
  change capRawAmbient x d (capRawInclusion x (capOriginalInteriorCircle x d γ c))=
    (curtainNormalRibbon x d (capOriginalInteriorCircle x d γ c,0):E4)
  rw [capRawAmbient_surface_value,curtainNormalRibbon_zero]
  rfl

theorem capRawCircles_disjoint {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) (c e : Circle) :
    capRawFirstCircle x d γ positive c≠capRawSecondCircle x d η e := by
  intro he
  apply capRawOffsetCircle_disjoint x d γ η positive c e
  rw [←capEmbeddingCircle_first,←capEmbeddingCircle_second]
  exact congrArg (capRawSphereEmbedding x d) he

def capRawChartNormalPair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) : coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  quarterConePair (capChartCircle (capRawFirstCircle x d γ positive))
    (capChartCircle (capRawSecondCircle x d η))
    (fun c e he=>capRawCircles_disjoint x d γ η positive c e
      (OrientedSphereChart.chartMap_injective he))

def capRawChartNormalPairHomotopy {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) :
    TopPair.Homotopy (capRawChartNormalPair x d γ η positive) (capRawNormalPair x d γ η positive) := by
  have h:=quarterConeJointPairHomotopy
    (capMotionCircle x d (capRawFirstCircle x d γ positive))
    (capMotionCircle x d (capRawSecondCircle x d η))
    (capMotionCircles_disjoint x d _ _ (capRawCircles_disjoint x d γ η positive))
  simpa only [capMotionCircle_zero,capMotionCircle_one,capEmbeddingCircle_first,
    capEmbeddingCircle_second,capRawChartNormalPair,capRawNormalPair] using h

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capRawChartNormalPair_homologyFour (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) :
    TopPair.singularHomologyMap (capRawChartNormalPair x d γ η positive) R 4=
      TopPair.singularHomologyMap (capRawNormalPair x d γ η positive) R 4 :=
  (capRawChartNormalPairHomotopy x d γ η positive).congr_singularHomologyMap R 4

theorem capActualSmallDifference_homologyFour_rawChart (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capRawChartNormalPair x d γ η (!other)) R 4 :=
  (capActualSmallDifference_homologyFour_raw x d R γ η positive other).trans
    (capRawChartNormalPair_homologyFour x d R γ η (!other)).symm

#print axioms capRawChartNormalPairHomotopy
#print axioms capActualSmallDifference_homologyFour_rawChart
end KnotHolonomy.ContractRevision20261109.SourceCapRawChartPair
