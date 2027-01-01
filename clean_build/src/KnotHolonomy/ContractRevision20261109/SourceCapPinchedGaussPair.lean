import KnotHolonomy.ContractRevision20261109.SourcePinchedAffineDifference

/-! The original four finite membrane normal maps have the SAME relative
H4 map as the explicit pinched raw Gauss difference. This is a map of
pairs and a literal coordinate readback, not a choice of local generator,
an evaluation of relative degree, or a supplied diagonal Thom class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapPinchedGaussPair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualSeifertCap
open SourceCapSmallConePair SourceCapFiniteLocalNormal SourceCapRawNormalPair
open SourceCapRawChartPair SourceOrientedAffineSphereHomotopy
open SourceAffineConePair SourcePinchedAffineDifference

theorem pinchedAffineDifference_literal (L K : C(Circle,RawSpace)) (z w:ℂ)
    (hz:z≠0) (hw:w≠0) :
    pinchedAffineDifference L K (z,w)=
      WithLp.toLp 2 ![‖z‖-‖w‖,
        (‖z‖*‖w‖)*(K (SourcePuncturedComplexRadial.puncturedRadial ⟨w,hw⟩) 0-
          L (SourcePuncturedComplexRadial.puncturedRadial ⟨z,hz⟩) 0),
        (‖z‖*‖w‖)*(K (SourcePuncturedComplexRadial.puncturedRadial ⟨w,hw⟩) 1-
          L (SourcePuncturedComplexRadial.puncturedRadial ⟨z,hz⟩) 1),
        -(‖z‖*‖w‖)*(K (SourcePuncturedComplexRadial.puncturedRadial ⟨w,hw⟩) 2-
          L (SourcePuncturedComplexRadial.puncturedRadial ⟨z,hz⟩) 2)] := by
  rw [pinchedAffineDifference_nonzero L K z w hz hw]
  ext i
  fin_cases i <;> simp [affineFirstVector,affineSphereVector] <;> ring

variable (x:TargetSpectralPoint) (d:SourceWorkingDisk x)

def capPinchedNormalMap {p q:CapSurface x} (γ:Path p p) (η:Path q q) (positive:Bool) :
    C(ℂ × ℂ,E4) :=
  pinchedAffineDifference (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)

def capPinchedNormalPair {p q:CapSurface x} (γ:Path p p) (η:Path q q) (positive:Bool) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  pinchedAffinePair (capRawFirstCircle x d γ positive) (capRawSecondCircle x d η)
    (capRawCircles_disjoint x d γ η positive)

theorem capPinchedNormalMap_first {p q:CapSurface x} (γ:Path p p) (η:Path q q)
    (positive:Bool) (z:ℂ × ℂ) : capPinchedNormalMap x d γ η positive z 0=‖z.1‖-‖z.2‖ :=
  pinchedAffineDifference_first _ _ z

theorem capPinchedNormalMap_zero_iff {p q:CapSurface x} (γ:Path p p) (η:Path q q)
    (positive:Bool) (z:ℂ × ℂ) : capPinchedNormalMap x d γ η positive z=0 ↔ z=0 := by
  change pinchedAffineDifference _ _ z=0 ↔ z=0
  rw [←affinePinchFamily_one]
  exact affinePinchFamily_zero_iff _ _ (capRawCircles_disjoint x d γ η positive) 1 z

variable {C:Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capActualSmallDifference_homologyFour_pinched (R:C) {p q:CapSurface x}
    (γ:Path p p) (η:Path q q) (positive other:Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capPinchedNormalPair x d γ η (!other)) R 4 := by
  apply (capActualSmallDifference_homologyFour_affineCone x d R γ η positive other).trans
  exact (affinePinchPairHomotopy _ _ (capRawCircles_disjoint x d γ η (!other))).congr_singularHomologyMap R 4

#print axioms capPinchedNormalMap_zero_iff
#print axioms capActualSmallDifference_homologyFour_pinched
end KnotHolonomy.ContractRevision20261109.SourceCapPinchedGaussPair
