import P015OriginalProductMeasure
import P015ProductOrientation
import P015IncomingCylinder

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
open GG41Product GG41ProductMeasure
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- In each original fixed boundary chart the cylinder tensor uses the actual
inverse-chart pullback of g, with the raw-time unit block. -/
def outgoingProductMetric
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (p : GG41Product.Model) :
    GG41Product.Model →L[ℝ] GG41Product.Model →L[ℝ] ℝ :=
  productForm (outgoingFixedBoundaryForm x d n hn g i p.1)

theorem outgoingProductMetric_actual_both_slots
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (p u v : GG41Product.Model) :
    outgoingProductMetric x d n hn g i p u v =
      g (outgoingBoundaryParameter x d n hn i p.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 u.1)
        (outgoingBoundaryParameterTangent x d n hn i p.1 v.1) + u.2*v.2 := rfl

theorem outgoingProductMetric_symmetric
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hg : ∀ z u v, g z u v = g z v u)
    (i : OutgoingChartIndex x d n hn) (p u v : GG41Product.Model) :
    outgoingProductMetric x d n hn g i p u v = outgoingProductMetric x d n hn g i p v u :=
  productForm_symm _ (outgoingFixedBoundaryForm_symmetric x d n hn g hg i p.1) u v

theorem outgoingProductMetric_positive
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hg : ∀ z u, u ≠ 0 → 0 < g z u u)
    (i : OutgoingChartIndex x d n hn) (p v : GG41Product.Model)
    (hp : p.1 ∈ (outgoingFixedBoundaryChart x d n hn i).target) (hv : v ≠ 0) :
    0 < outgoingProductMetric x d n hn g i p v v :=
  productForm_pos _ (outgoingFixedBoundaryForm_positive_on_target x d n hn g hg i p.1 hp) v hv

theorem outgoingProductMetric_raw_time
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (p : GG41Product.Model) (u : BoundaryCoord) (s : ℝ) :
    outgoingProductMetric x d n hn g i p (0,1) (0,1) = 1 ∧
    outgoingProductMetric x d n hn g i p (u,0) (0,s) = 0 ∧
    outgoingProductMetric x d n hn g i p (0,s) (u,0) = 0 := by
  simp [outgoingProductMetric]

theorem outgoingProductMetric_rawTranslate
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (a : ℝ) (p u v : GG41Product.Model) :
    outgoingProductMetric x d n hn g i (rawTranslate a p)
      (fderiv ℝ (rawTranslate a : GG41Product.Model → GG41Product.Model) p u)
      (fderiv ℝ (rawTranslate a : GG41Product.Model → GG41Product.Model) p v) =
      outgoingProductMetric x d n hn g i p u v := by
  rw [rawTranslate_fderiv]
  rfl

theorem outgoingProductMetric_allFinite_translation_jets
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (i : OutgoingChartIndex x d n hn) (a : ℝ) (k : ℕ)
    (U : Set GG41Product.Model) (p : GG41Product.Model) :
    iteratedFDerivWithin ℝ k (outgoingProductMetric x d n hn g i)
      (rawTranslate a '' U) (rawTranslate a p) =
    iteratedFDerivWithin ℝ k (outgoingProductMetric x d n hn g i) U p := by
  rw [←iteratedFDerivWithin_rawTranslate]
  rfl

def outgoingFixedTailChart (i : OutgoingChartIndex x d n hn) (a c : ℝ) :
    OpenPartialHomeomorph (OutgoingCylinder x d n) GG41Product.Model :=
  tailChart (outgoingFixedBoundaryChart x d n hn i) a c

theorem outgoingFixedTailChart_domain_inverse
    (i : OutgoingChartIndex x d n hn) (a c : ℝ) :
    (outgoingFixedTailChart x d n hn i a c).source =
      (outgoingFixedBoundaryChart x d n hn i).source ×ˢ Ioi c ∧
    (outgoingFixedTailChart x d n hn i a c).target =
      (outgoingFixedBoundaryChart x d n hn i).target ×ˢ Ioi (c+a) ∧
    (∀ p, outgoingFixedTailChart x d n hn i a c p =
      (outgoingFixedBoundaryChart x d n hn i p.1,p.2+a)) ∧
    (∀ q, (outgoingFixedTailChart x d n hn i a c).symm q =
      ((outgoingFixedBoundaryChart x d n hn i).symm q.1,q.2-a)) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem outgoingFixedTailChart_left_inv
    (i : OutgoingChartIndex x d n hn) (a c : ℝ) (p : OutgoingCylinder x d n)
    (hp : p.1 ∈ (outgoingFixedBoundaryChart x d n hn i).source) (ht : c < p.2) :
    (outgoingFixedTailChart x d n hn i a c).symm
      (outgoingFixedTailChart x d n hn i a c p) = p :=
  (outgoingFixedTailChart x d n hn i a c).left_inv ⟨hp,ht⟩

theorem outgoingFixedTailChart_right_inv
    (i : OutgoingChartIndex x d n hn) (a c : ℝ) (q : GG41Product.Model)
    (hq : q.1 ∈ (outgoingFixedBoundaryChart x d n hn i).target) (ht : c+a < q.2) :
    outgoingFixedTailChart x d n hn i a c
      ((outgoingFixedTailChart x d n hn i a c).symm q) = q :=
  (outgoingFixedTailChart x d n hn i a c).right_inv ⟨hq,ht⟩

#print axioms outgoingProductMetric_actual_both_slots
#print axioms outgoingProductMetric_positive
#print axioms outgoingProductMetric_rawTranslate
#print axioms outgoingProductMetric_allFinite_translation_jets
#print axioms outgoingFixedTailChart_domain_inverse

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
