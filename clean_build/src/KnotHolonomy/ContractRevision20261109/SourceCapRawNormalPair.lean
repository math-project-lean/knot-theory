import KnotHolonomy.ContractRevision20261109.SourceCapRawAngularHomotopy
import KnotHolonomy.ContractRevision20261109.SourceDisjointCircleConeHomotopy

/-! The genuine original raw offset and the finite cap local normal map
are joined as maps of the SAME punctured four-dimensional pair. All
separation, finite radii and signs come from the original x,d. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawNormalPair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapAngularNormalBox SourceCapAngularSphereClass SourceCapFiniteRepresentativeLocation
open SourceCapFiniteLocalNormal SourceCapFiniteLocalSlide SourceCapSmallConePair
open SourceCapRawOffsetRibbon SourceCapRawComparisonParameters SourceCapRawAngularHomotopy
open SourceDisjointCircleConeHomotopy SourceCapFiniteSignedNormal

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRawOffsetCircle {p : CapSurface x} (γ : Path p p) (positive : Bool) : C(Circle,S3) where
  toFun c:=(capRawCoreOffset x d positive (capInteriorCoreCircle x d γ c)).val
  continuous_toFun:=continuous_subtype_val.comp
    ((capRawCoreOffset x d positive).continuous.comp (capInteriorCoreCircle x d γ).continuous)

theorem capRawOffsetCircle_original {p : CapSurface x} (γ : Path p p)
    (positive : Bool) (c : Circle) :
    capRawOffsetCircle x d γ positive c=capRawSphereEmbedding x d
      (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset x.m
        (capRawPositive x) (capRawSignedStep x d positive)
        (capOriginalInteriorCircle x d γ c)) := rfl

def capRawToAngularCircleHomotopy {p : CapSurface x} (γ : Path p p)
    (a : ℝ) (ha : 0<a) (haw : a≤curtainRibbonWidth x d) (positive : Bool) :
    (capRawOffsetCircle x d γ positive).Homotopy
      (capAngularSphereLoop x d (capFiniteBodyOffset a positive) (capOriginalInteriorCircle x d γ)) where
  toFun q:=(capRawAngularHomotopy x d a ha haw positive
    (q.1,capInteriorCoreCircle x d γ q.2)).val
  continuous_toFun:=continuous_subtype_val.comp
    ((capRawAngularHomotopy x d a ha haw positive).continuous.comp
      (continuous_fst.prodMk ((capInteriorCoreCircle x d γ).continuous.comp continuous_snd)))
  map_zero_left:=by
    intro c
    exact congrArg Subtype.val
      ((capRawAngularHomotopy x d a ha haw positive).map_zero_left (capInteriorCoreCircle x d γ c))
  map_one_left:=by
    intro c
    exact congrArg Subtype.val
      ((capRawAngularHomotopy x d a ha haw positive).map_one_left (capInteriorCoreCircle x d γ c))

theorem capRawToAngularCircleHomotopy_disjoint {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (a : ℝ) (ha : 0<a)
    (haw : a≤curtainRibbonWidth x d) (positive : Bool) (s : I) (c e : Circle) :
    capRawToAngularCircleHomotopy x d γ a ha haw positive (s,c)≠
      capAngularSphereLoop x d 0 (capOriginalInteriorCircle x d η) e := by
  intro he
  apply (capRawAngularHomotopy x d a ha haw positive
    (s,capInteriorCoreCircle x d γ c)).property
  exact ⟨capOriginalInteriorCircle x d η e,
    (curtainNormalRibbon_zero x d _).symm.trans he.symm⟩

theorem capRawOffsetCircle_disjoint {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) (c e : Circle) :
    capRawOffsetCircle x d γ positive c≠
      capAngularSphereLoop x d 0 (capOriginalInteriorCircle x d η) e := by
  intro he
  apply (capRawCoreOffset x d positive (capInteriorCoreCircle x d γ c)).property
  exact ⟨capOriginalInteriorCircle x d η e,
    (curtainNormalRibbon_zero x d _).symm.trans he.symm⟩

def capRawNormalPair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive : Bool) : coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  quarterConePair (capRawOffsetCircle x d γ positive)
    (capAngularSphereLoop x d 0 (capOriginalInteriorCircle x d η))
    (capRawOffsetCircle_disjoint x d γ η positive)

def capRawToAngularPairHomotopy {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (a : ℝ) (ha : 0<a)
    (haw : a≤curtainRibbonWidth x d) (positive : Bool) :
    TopPair.Homotopy (capRawNormalPair x d γ η positive)
      (capSmallConeDifferencePair x d (capFiniteBodyOffset a positive) 0
        (by rw [finiteBodyOffset_norm a ha.le];exact haw)
        (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
        (capFiniteBodyOffset_nonzero a ha positive)
        (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)) :=
  quarterConePairHomotopy (capRawToAngularCircleHomotopy x d γ a ha haw positive)
    (capAngularSphereLoop x d 0 (capOriginalInteriorCircle x d η))
    (capRawToAngularCircleHomotopy_disjoint x d γ η a ha haw positive)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capRawNormalPair_homologyFour (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (a : ℝ) (ha : 0<a)
    (haw : a≤curtainRibbonWidth x d) (positive : Bool) :
    TopPair.singularHomologyMap (capRawNormalPair x d γ η positive) R 4=
      TopPair.singularHomologyMap (capSmallConeDifferencePair x d (capFiniteBodyOffset a positive) 0
        (by rw [finiteBodyOffset_norm a ha.le];exact haw)
        (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
        (capFiniteBodyOffset_nonzero a ha positive)
        (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)) R 4 :=
  (capRawToAngularPairHomotopy x d γ η a ha haw positive).congr_singularHomologyMap R 4

theorem capRawNormalPair_homologyFour_signed (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (a : ℝ) (ha : 0<a)
    (haw : a≤curtainRibbonWidth x d) (other : Bool) :
    TopPair.singularHomologyMap (capRawNormalPair x d γ η (!other)) R 4=
      TopPair.singularHomologyMap (capSignedAngularNormalPair x d γ η a ha haw other) R 4 := by
  cases other <;>
    exact capRawNormalPair_homologyFour x d R γ η a ha haw _

/-- Every actual finite body choice reaches the original raw first-push
map with the opposite sign of the second body. This is an equality of
relative homology maps; no degree or intersection number is declared. -/
theorem capActualSmallDifference_homologyFour_raw (R : C) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capRawNormalPair x d γ η (!other)) R 4 := by
  exact (capActualSmallDifference_homologyFour_original_radius x d R γ η positive other).trans
    (capRawNormalPair_homologyFour_signed x d R γ η (capIntersectionAmplitude x d)
      (capIntersectionAmplitude_pos x d)
      ((capIntersectionAmplitude_bound x d).trans (capAngularBoxWidth_ribbon x d)) other).symm

#print axioms capRawToAngularPairHomotopy
#print axioms capActualSmallDifference_homologyFour_raw
end KnotHolonomy.ContractRevision20261109.SourceCapRawNormalPair
