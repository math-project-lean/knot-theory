import P015FixedProductGeometry
import P015IncomingProductMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter MeasureTheory
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure GG41IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)

/-- Product tensor in each actual fixed native incoming boundary chart. -/
def incomingProductMetric (i : IncomingChartIndex) (p : GG41Product.Model) :
    GG41Product.Model →L[ℝ] GG41Product.Model →L[ℝ] ℝ :=
  productForm (incomingFixedBoundaryForm x d S hn i p.1)

theorem incomingProductMetric_actual_both_slots (i : IncomingChartIndex)
    (p u v : GG41Product.Model) :
    incomingProductMetric x d S hn i p u v =
      GG41.incomingNativeBoundaryTensor x d S hn ((incomingFixedBoundaryChart i).symm p.1)
        (incomingFixedBoundaryTangent i p.1 u.1)
        (incomingFixedBoundaryTangent i p.1 v.1) + u.2*v.2 := rfl

theorem incomingProductMetric_symmetric
    (i : IncomingChartIndex) (p u v : GG41Product.Model) :
    incomingProductMetric x d S hn i p u v = incomingProductMetric x d S hn i p v u :=
  productForm_symm _ (incomingFixedBoundaryForm_symmetric x d S hn i p.1) u v

theorem incomingProductMetric_positive
    (i : IncomingChartIndex) (p v : GG41Product.Model)
    (hp : p.1 ∈ (incomingFixedBoundaryChart i).target) (hv : v ≠ 0) :
    0 < incomingProductMetric x d S hn i p v v :=
  productForm_pos _ (incomingFixedBoundaryForm_positive x d S hn i p.1 hp) v hv

theorem incomingProductMetric_raw_time
    (i : IncomingChartIndex) (p : GG41Product.Model) (u : BoundaryCoord) (s : ℝ) :
    incomingProductMetric x d S hn i p (0,1) (0,1) = 1 ∧
    incomingProductMetric x d S hn i p (u,0) (0,s) = 0 ∧
    incomingProductMetric x d S hn i p (0,s) (u,0) = 0 := by
  simp [incomingProductMetric]

theorem incomingProductMetric_rawTranslate
    (i : IncomingChartIndex) (a : ℝ) (p u v : GG41Product.Model) :
    incomingProductMetric x d S hn i (rawTranslate a p)
      (fderiv ℝ (rawTranslate a : GG41Product.Model → GG41Product.Model) p u)
      (fderiv ℝ (rawTranslate a : GG41Product.Model → GG41Product.Model) p v) =
      incomingProductMetric x d S hn i p u v := by
  rw [rawTranslate_fderiv]
  rfl

theorem incomingProductMetric_allFinite_translation_jets
    (i : IncomingChartIndex) (a : ℝ) (k : ℕ)
    (U : Set GG41Product.Model) (p : GG41Product.Model) :
    iteratedFDerivWithin ℝ k (incomingProductMetric x d S hn i)
      (rawTranslate a '' U) (rawTranslate a p) =
    iteratedFDerivWithin ℝ k (incomingProductMetric x d S hn i) U p := by
  rw [←iteratedFDerivWithin_rawTranslate]
  rfl

def incomingFixedTailChart (i : IncomingChartIndex) (a c : ℝ) :
    OpenPartialHomeomorph (IncomingCylinder) GG41Product.Model :=
  tailChart (incomingFixedBoundaryChart i) a c

theorem incomingFixedTailChart_domain_inverse
    (i : IncomingChartIndex) (a c : ℝ) :
    (incomingFixedTailChart i a c).source =
      (incomingFixedBoundaryChart i).source ×ˢ Ioi c ∧
    (incomingFixedTailChart i a c).target =
      (incomingFixedBoundaryChart i).target ×ˢ Ioi (c+a) ∧
    (∀ p, incomingFixedTailChart i a c p =
      (incomingFixedBoundaryChart i p.1,p.2+a)) ∧
    (∀ q, (incomingFixedTailChart i a c).symm q =
      ((incomingFixedBoundaryChart i).symm q.1,q.2-a)) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem incomingFixedTailChart_left_inv
    (i : IncomingChartIndex) (a c : ℝ) (p : IncomingCylinder)
    (hp : p.1 ∈ (incomingFixedBoundaryChart i).source) (ht : c < p.2) :
    (incomingFixedTailChart i a c).symm
      (incomingFixedTailChart i a c p) = p :=
  (incomingFixedTailChart i a c).left_inv ⟨hp,ht⟩

theorem incomingFixedTailChart_right_inv
    (i : IncomingChartIndex) (a c : ℝ) (q : GG41Product.Model)
    (hq : q.1 ∈ (incomingFixedBoundaryChart i).target) (ht : c+a < q.2) :
    incomingFixedTailChart i a c
      ((incomingFixedTailChart i a c).symm q) = q :=
  (incomingFixedTailChart i a c).right_inv ⟨hq,ht⟩

#print axioms incomingProductMetric_actual_both_slots
#print axioms incomingProductMetric_positive
#print axioms incomingProductMetric_rawTranslate
#print axioms incomingProductMetric_allFinite_translation_jets
#print axioms incomingFixedTailChart_domain_inverse

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
