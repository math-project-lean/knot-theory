import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingNativeBounded
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev ProductNormalChart (b : E) (B R : ℝ) := Metric.ball b B × PuncturedBall R

theorem base_contraction_mem (b v : E) (B : ℝ) (hv : v ∈ Metric.ball b B)
    (t : unitInterval) : b + (1-(t:ℝ)) • (v-b) ∈ Metric.ball b B := by
  have h0 : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.property.2
  have h1 : 1-(t:ℝ) ≤ 1 := by linarith [t.property.1]
  rw [Metric.mem_ball,dist_eq_norm] at hv ⊢
  simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0] using
    (mul_le_of_le_one_left (norm_nonneg (v-b)) h1).trans_lt hv

def flattenBase {b : E} {B R : ℝ} (hB : 0<B)
    (f : C(Circle,ProductNormalChart b B R)) : C(Circle,ProductNormalChart b B R) where
  toFun z := (⟨b,by simpa using hB⟩,(f z).2)
  continuous_toFun := continuous_const.prodMk (continuous_snd.comp f.continuous)

def flattenBaseHomotopy {b : E} {B R : ℝ} (hB : 0<B)
    (f : C(Circle,ProductNormalChart b B R)) : f.Homotopy (flattenBase hB f) where
  toFun x := (⟨b+(1-(x.1:ℝ)) • ((f x.2).1.val-b),
    base_contraction_mem b _ B (f x.2).1.property x.1⟩,(f x.2).2)
  continuous_toFun := by
    have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun x : unitInterval×Circle => (f x.2).1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp (f.continuous.comp continuous_snd))
    exact ((continuous_const.add ((continuous_const.sub ht).smul
      (hv.sub continuous_const))).subtype_mk _).prodMk
        (continuous_snd.comp (f.continuous.comp continuous_snd))
  map_zero_left z := by
    apply Prod.ext
    · apply Subtype.ext
      change b+(1-(0:ℝ)) • ((f z).1.val-b)=(f z).1.val
      simp
    · rfl
  map_one_left z := by
    apply Prod.ext
    · apply Subtype.ext
      change b+(1-(1:ℝ)) • ((f z).1.val-b)=b
      simp
    · rfl

theorem flattenBase_normal_fixed {b : E} {B R : ℝ} (hB : 0<B)
    (f : C(Circle,ProductNormalChart b B R)) (t : unitInterval) (z : Circle) :
    ((flattenBaseHomotopy hB f) (t,z)).2=(f z).2 := rfl

theorem flattenBase_tube_class {b : E} {B R : ℝ} (hB : 0<B)
    (f : C(Circle,ProductNormalChart b B R)) (X : Type) [TopologicalSpace X]
    (tube : C(ProductNormalChart b B R,X)) :
    integralSingularHomologyMap 1 (tube.comp f) positiveCircleClass =
      integralSingularHomologyMap 1 (tube.comp (flattenBase hB f)) positiveCircleClass := by
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp]
  have hh := congrArg (fun g => g positiveCircleClass)
    (integralSingularHomologyMap_homotopic 1 ⟨flattenBaseHomotopy hB f⟩)
  exact congrArg (integralSingularHomologyMap 1 tube) hh

def axisNormalInclusion (b : E) (B R : ℝ) (hB : 0<B) :
    C(PuncturedBall R,ProductNormalChart b B R) where
  toFun z := (⟨b,by simpa using hB⟩,z)
  continuous_toFun := continuous_const.prodMk continuous_id

theorem arbitrary_normal_coefficient_tube_class (b : E) (B R : ℝ) (hB : 0<B)
    (a : ℂ) (ha : a≠0) (haR : ‖a‖<R) (r : ℝ) (hr : 0<r) (hrR : r<R)
    (X : Type) [TopologicalSpace X] (tube : C(ProductNormalChart b B R,X)) :
    integralSingularHomologyMap 1 ((tube.comp (axisNormalInclusion b B R hB)).comp
      (coefficientBallCircle R a ha haR)) positiveCircleClass =
    integralSingularHomologyMap 1 ((tube.comp (axisNormalInclusion b B R hB)).comp
      (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have hh := congrArg (fun g => g positiveCircleClass)
    (integralSingularHomologyMap_homotopic 1 ⟨boundedCoefficientHomotopy R a ha haR r hr hrR⟩)
  simpa only [integralSingularHomologyMap_comp,LinearMap.comp_apply] using
    congrArg (integralSingularHomologyMap 1 (tube.comp (axisNormalInclusion b B R hB))) hh
#print axioms flattenBaseHomotopy
#print axioms flattenBase_tube_class
#print axioms arbitrary_normal_coefficient_tube_class
/-- A full chart curve with literal coefficient normal component is flattened,
then compared to the positive radius circle. The premise is pointwise coordinate
readback, not a homology or winding certificate. -/
theorem full_chart_coefficient_tube_class {b : E} {B R : ℝ} (hB : 0<B)
    (f : C(Circle,ProductNormalChart b B R))
    (a : ℂ) (ha : a≠0) (haR : ‖a‖<R)
    (hread : ∀ z, (f z).2.val=a*(z:ℂ))
    (r : ℝ) (hr : 0<r) (hrR : r<R)
    (X : Type) [TopologicalSpace X] (tube : C(ProductNormalChart b B R,X)) :
    integralSingularHomologyMap 1 (tube.comp f) positiveCircleClass =
    integralSingularHomologyMap 1 ((tube.comp (axisNormalInclusion b B R hB)).comp
      (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have he : flattenBase hB f = (axisNormalInclusion b B R hB).comp
      (coefficientBallCircle R a ha haR) := by
    apply ContinuousMap.ext
    intro z
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact hread z
  have hh := flattenBase_tube_class hB f X tube
  rw [he] at hh
  exact hh.trans (arbitrary_normal_coefficient_tube_class b B R hB a ha haR r hr hrR X tube)
#print axioms full_chart_coefficient_tube_class

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
