import KnotHolonomy.ContractRevision20261109.SourceAffineConeGeometry

/-! Positive rescaling of the SAME actual normal map, including both cone
axes. The original quarter is cancelled by an explicit homotopy; the
endpoint is literally the unnormalized affine B-minus-A difference. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceAffineConePair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapSmallConePair SourceCapFiniteLocalNormal SourceCapRawNormalPair
open SourceCapRawChartPair SourceDisjointCircleConeHomotopy SourceJointCircleConeHomotopy
open SourceOrientedAffineSphereHomotopy SourceCapAffineChartPair SourceAffineConeGeometry

def affineConeDifference (L K : C(Circle,RawSpace)) : C(ℂ × ℂ,E4) where
  toFun z:=affineRadialCone K z.2-affineRadialCone L z.1
  continuous_toFun:=((affineRadialCone K).continuous.comp continuous_snd).sub
    ((affineRadialCone L).continuous.comp continuous_fst)

def affineRescaleFamily (L K : C(Circle,RawSpace)) : C(I × (ℂ × ℂ),E4) where
  toFun q:=(1/4:ℝ)•(affineWeightedCone K (q.1,q.2.2)-affineWeightedCone L (q.1,q.2.1))
  continuous_toFun:=(continuous_const : Continuous (fun _:I × (ℂ × ℂ)=>(1/4:ℝ))).smul
    (((affineWeightedCone K).continuous.comp
      (f:=fun q:I × (ℂ × ℂ)=>(q.1,q.2.2))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
      ((affineWeightedCone L).continuous.comp
        (f:=fun q:I × (ℂ × ℂ)=>(q.1,q.2.1))
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

theorem affineRescaleFamily_at_zero (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    affineRescaleFamily L K (0,z)=quarterConeDifference (affineChartCircle L)
      (affineChartCircle K) z := by
  change (1/4:ℝ)•(affineWeightedCone K (0,z.2)-affineWeightedCone L (0,z.1))=_
  rw [affineWeightedCone_at_zero,affineWeightedCone_at_zero]
  rfl

theorem affineRescaleFamily_at_one (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    affineRescaleFamily L K (1,z)=affineConeDifference L K z := by
  change (1/4:ℝ)•(affineWeightedCone K (1,z.2)-affineWeightedCone L (1,z.1))=_
  rw [affineWeightedCone_at_one,affineWeightedCone_at_one,←smul_sub,smul_smul]
  norm_num
  rfl

theorem affineRescaleFamily_zero_iff (L K : C(Circle,RawSpace))
    (hdisj:∀c e,L c≠K e) (s:I) (z:ℂ × ℂ) : affineRescaleFamily L K (s,z)=0 ↔ z=0 := by
  change (1/4:ℝ)•(affineWeightedCone K (s,z.2)-affineWeightedCone L (s,z.1))=0 ↔ z=0
  rw [smul_eq_zero]
  simp only [show (1/4:ℝ)≠0 by norm_num,false_or,sub_eq_zero]
  rw [eq_comm,affineWeightedCones_eq_iff L K hdisj]
  constructor
  · intro h
    exact Prod.ext h.1 h.2
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem affineConeDifference_zero_iff (L K : C(Circle,RawSpace))
    (hdisj:∀c e,L c≠K e) (z:ℂ × ℂ) : affineConeDifference L K z=0 ↔ z=0 := by
  rw [←affineRescaleFamily_at_one]
  exact affineRescaleFamily_zero_iff L K hdisj 1 z

def affineConePair (L K : C(Circle,RawSpace)) (hdisj:∀c e,L c≠K e) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (affineConeDifference L K)) (by
    intro z hz
    change z≠0 at hz
    change affineConeDifference L K z≠0
    exact fun he=>hz ((affineConeDifference_zero_iff L K hdisj z).mp he))

def affineRescaleHomotopy (L K : C(Circle,RawSpace)) :
    (quarterConeDifference (affineChartCircle L) (affineChartCircle K)).Homotopy
      (affineConeDifference L K) where
  toFun:=affineRescaleFamily L K
  continuous_toFun:=(affineRescaleFamily L K).continuous
  map_zero_left:=affineRescaleFamily_at_zero L K
  map_one_left:=affineRescaleFamily_at_one L K

def affineRescalePairHomotopy (L K : C(Circle,RawSpace))
    (hdisj:∀c e,L c≠K e) :
    TopPair.Homotopy (quarterConePair (affineChartCircle L) (affineChartCircle K)
      (fun c e he=>hdisj c e (affineSpherePoint_injective 0 le_rfl he)))
      (affineConePair L K hdisj) :=
  TopPair.ofSubsetHomotopy (affineRescaleHomotopy L K) (by
    intro s z hz
    change z≠0 at hz
    change affineRescaleFamily L K (s,z)≠0
    exact fun he=>hz ((affineRescaleFamily_zero_iff L K hdisj s z).mp he))

theorem affineConeDifference_first (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    affineConeDifference L K z 0=‖z.1‖-‖z.2‖ := by
  change affineRadialCone K z.2 0-affineRadialCone L z.1 0=_
  rw [affineRadialCone_first,affineRadialCone_first]
  ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAffineConePair {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive : Bool) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  affineConePair (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
    (capRawCircles_disjoint x d γ η positive)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capActualSmallDifference_homologyFour_affineCone (R:C) {p q:CapSurface x}
    (γ:Path p p) (η:Path q q) (positive other:Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capAffineConePair x d γ η (!other)) R 4 := by
  apply (capActualSmallDifference_homologyFour_affine x d R γ η positive other).trans
  exact (affineRescalePairHomotopy _ _ (capRawCircles_disjoint x d γ η (!other))).congr_singularHomologyMap R 4

#print axioms affineRescalePairHomotopy
#print axioms capActualSmallDifference_homologyFour_affineCone
end KnotHolonomy.ContractRevision20261109.SourceAffineConePair
