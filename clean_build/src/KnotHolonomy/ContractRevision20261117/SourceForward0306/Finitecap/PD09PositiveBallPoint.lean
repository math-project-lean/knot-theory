import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ActualConstantPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Explicit contraction keeps the entire path inside the given convex chart
domain. In particular the point appearing below is literally its center. -/
def convexContraction (S : Set E) (hs : Convex ℝ S) (p : S) :
    TopCat.Homotopy (constantEnd (TopCat.of S) p) (𝟙 (TopCat.of S)) where
  toFun x := ⟨(1-(x.1:ℝ)) • (p:E) + (x.1:ℝ) • (x.2:E),
    hs p.property x.2.property (sub_nonneg.mpr x.1.property.2) x.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp [constantEnd]
  map_one_left x := by apply Subtype.ext; simp
theorem ball_actual_point (p : E) (r : ℝ) (hr : 0 < r)
    (z : (awQChains (TopCat.of (Metric.ball p r))).X 0) :
    let c : Metric.ball p r := ⟨p,Metric.mem_ball_self hr⟩
    pointH0Class _ z = pointH0Class _
      ((includePoint (TopCat.of (Metric.ball p r)) c).hom ((pointCount _).hom z)) :=
  contracted_actual_point _ _ (convexContraction _ (convex_ball p r) _) z
/-- If the original top cochain evaluates to +1, the actual singular cap
class is the +1 point simplex (not just an augmentation equal to one). -/
theorem convex_normalized_cap {S : Set E} (hs : Convex ℝ S) (p : S) (A : Set S) (k : ℕ)
    (a : ((TopPair.toSSetPair.obj (TopPair.ofSubset (X:= TopCat.of S) A)).chainComplex coeff).X k ⟶ coeff)
    (z : ((TopPair.toSSetPair.obj (TopPair.ofSubset (X:= TopCat.of S) A)).chainComplex coeff).X k)
    (ha : a.hom z = ⟨1⟩) :
    pointH0Class _ ((relativeAWChains (TopPair.ofSubset (X:= TopCat.of S) A) k 0 a).hom z) =
      pointH0Class _ ((includePoint (TopCat.of S) p).hom ⟨1⟩) := by
  have h := contracted_actual_point _ p (convexContraction _ hs p)
    ((relativeAWChains (TopPair.ofSubset (X:= TopCat.of S) A) k 0 a).hom z)
  have he := ConcreteCategory.congr_hom (pointCount_relative_top_cap (TopPair.ofSubset (X:= TopCat.of S) A) k a) z
  change (pointCount (TopCat.of S)).hom ((relativeAWChains (TopPair.ofSubset (X:= TopCat.of S) A) k 0 a).hom z) = a.hom z at he
  exact h.trans (congrArg (fun b : coeff => pointH0Class (TopCat.of S) ((includePoint (TopCat.of S) p).hom b)) (he.trans ha))
#print axioms ball_actual_point
#print axioms convex_normalized_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
