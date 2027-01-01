import P015FullProductAtlas
import P015IncomingBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open GG41Product

/-- The incoming cylinder retains the native upstairs sphere as its own boundary carrier. -/
abbrev IncomingCylinder := IncomingBoundary × ℝ

def incomingCylinderChart (i : IncomingChartIndex) (a : ℝ) :
    OpenPartialHomeomorph IncomingCylinder GG41Product.Model :=
  chart (incomingFixedBoundaryChart i) a

def incomingCylinderAtlas : ChartedSpace GG41Product.Model IncomingCylinder :=
  translatedProductAtlas incomingFixedBoundaryChart incomingFixedBoundaryChart_cover

theorem incomingCylinderAtlas_smooth :
    letI := incomingCylinderAtlas
    IsManifold (modelWithCornersSelf ℝ GG41Product.Model) ∞ IncomingCylinder := by
  exact translatedProductAtlas_smooth incomingFixedBoundaryChart incomingFixedBoundaryChart_cover
    (fun i j => incomingBoundaryChart_transition_smooth i.val j.val)

theorem incomingCylinderChart_cover (a : IncomingChartIndex → ℝ) (p : IncomingCylinder) :
    ∃ i, p ∈ (incomingCylinderChart i (a i)).source :=
  chart_cover _ incomingFixedBoundaryChart_cover a p

theorem incomingCylinderChart_exact (i : IncomingChartIndex) (a : ℝ) :
    (incomingCylinderChart i a).source = (incomingFixedBoundaryChart i).source ×ˢ univ ∧
    (incomingCylinderChart i a).target = (incomingFixedBoundaryChart i).target ×ˢ univ ∧
    (∀ p, incomingCylinderChart i a p = (incomingFixedBoundaryChart i p.1,p.2+a)) ∧
    (∀ q, (incomingCylinderChart i a).symm q = ((incomingFixedBoundaryChart i).symm q.1,q.2-a)) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem incomingCylinder_transition_both_slots
    (i j : IncomingChartIndex) (a b : ℝ) (q u v : GG41Product.Model)
    (hq : q ∈ ((incomingCylinderChart i a).symm.trans (incomingCylinderChart j b)).source) :
    let B := fun z => incomingFixedBoundaryChart j ((incomingFixedBoundaryChart i).symm z)
    let F := fun z => ((incomingCylinderChart i a).symm.trans (incomingCylinderChart j b)) z
    fderiv ℝ F q u = (fderiv ℝ B q.1 u.1,u.2) ∧
    fderiv ℝ F q v = (fderiv ℝ B q.1 v.1,v.2) := by
  exact chart_transition_both_slots _ _ _ _ _ _ _
    (incomingBoundaryChart_transition_smooth i.val j.val) hq

#print axioms incomingCylinderAtlas_smooth
#print axioms incomingCylinderChart_cover
#print axioms incomingCylinder_transition_both_slots

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
