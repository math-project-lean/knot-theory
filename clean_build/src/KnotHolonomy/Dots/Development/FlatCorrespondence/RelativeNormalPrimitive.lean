import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare

/-! A genuine relative normal primitive of a closed form on a convex product.
It is constructed from the actual Bochner segment primitive, normalized at one
fixed normal point. The remaining longitudinal covector is retained explicitly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set Topology Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual derivative of retraction to a fixed normal point. -/
def normalBaseDerivative : (E × F) →L[ℝ] (E × F) :=
  (ContinuousLinearMap.fst ℝ E F).prod 0

/-- Normalize the actual full segment primitive at the same base coordinate
and a fixed normal point. No primitive is supplied as an extra certificate. -/
def relativeNormalPrimitive (α : (E × F) → (E × F) →L[ℝ] ℝ) (a : E) (z₀ : F)
    (x : E × F) : ℝ :=
  segmentPrimitive α (a, z₀) x - segmentPrimitive α (a, z₀) (x.1, z₀)

@[simp] theorem relativeNormalPrimitive_base
    (α : (E × F) → (E × F) →L[ℝ] ℝ) (a s : E) (z₀ : F) :
    relativeNormalPrimitive α a z₀ (s, z₀) = 0 := sub_self _

variable {S : Set E} {T : Set F} (hS : Convex ℝ S) (hT : Convex ℝ T)
  (hoS : IsOpen S) (hoT : IsOpen T)
  (α : (E × F) → (E × F) →L[ℝ] ℝ)
  (hα : DifferentiableOn ℝ α (S ×ˢ T))
  (hclosed : ∀ x ∈ S ×ˢ T, ∀ u v, fderiv ℝ α x u v = fderiv ℝ α x v u)
  {a : E} {z₀ : F} (ha : a ∈ S) (hz₀ : z₀ ∈ T)

include hS hT hoS hoT hα hclosed ha hz₀

/-- The genuine derivative of the normalized segment construction, with the
entire longitudinal remainder visible in the target continuous-linear map. -/
theorem relativeNormalPrimitive_hasFDerivAt {x : E × F} (hx : x ∈ S ×ˢ T) :
    HasFDerivAt (relativeNormalPrimitive α a z₀)
      (α x - (α (x.1, z₀)).comp normalBaseDerivative) x := by
  have hx₀ : (x.1, z₀) ∈ S ×ˢ T := ⟨hx.1, hz₀⟩
  have hf := segmentPrimitive_hasFDerivAt (hS.prod hT) (hoS.prod hoT) α hα hclosed (a := (a, z₀)) ⟨ha, hz₀⟩ hx
  have hf₀ := segmentPrimitive_hasFDerivAt (hS.prod hT) (hoS.prod hoT) α hα hclosed (a := (a, z₀)) ⟨ha, hz₀⟩ hx₀
  have hr : HasFDerivAt (fun y : E × F => (y.1, z₀)) normalBaseDerivative x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const z₀ x)
  have hc : HasFDerivAt (fun y : E × F => segmentPrimitive α (a, z₀) (y.1, z₀))
      ((α (x.1, z₀)).comp normalBaseDerivative) x := by
    simpa only [Function.comp_def] using
      hf₀.comp x (f := fun y : E × F => (y.1, z₀)) hr
  exact hf.sub hc

/-- Exact tangent evaluation of the actual relative primitive derivative. -/
theorem relativeNormalPrimitive_fderiv {x : E × F} (hx : x ∈ S ×ˢ T) (u : E) (v : F) :
    fderiv ℝ (relativeNormalPrimitive α a z₀) x (u, v) =
      α x (u, v) - α (x.1, z₀) (u, 0) := by
  rw [(relativeNormalPrimitive_hasFDerivAt hS hT hoS hoT α hα hclosed ha hz₀ hx).fderiv]
  rfl

/-- Every pure normal component is removed by the constructed primitive. -/
theorem relativeNormalPrimitive_normal_derivative {x : E × F} (hx : x ∈ S ×ˢ T) (v : F) :
    fderiv ℝ (relativeNormalPrimitive α a z₀) x (0, v) = α x (0, v) := by
  rw [relativeNormalPrimitive_fderiv hS hT hoS hoT α hα hclosed ha hz₀ hx]
  change α x (0, v) - α (x.1, z₀) 0 = α x (0, v)
  rw [map_zero, sub_zero]

/-- The full remainder is the base covector at the fixed normal point. Its
longitudinal period is unrestricted and need not vanish. -/
theorem relativeNormalPrimitive_remainder {x : E × F} (hx : x ∈ S ×ˢ T) (u : E) (v : F) :
    α x (u, v) - fderiv ℝ (relativeNormalPrimitive α a z₀) x (u, v) =
      α (x.1, z₀) (u, 0) := by
  rw [relativeNormalPrimitive_fderiv hS hT hoS hoT α hα hclosed ha hz₀ hx]
  ring

omit hα in
/-- Actual smoothness of the normalized construction follows from the proved
smooth segment primitive and the actual base retraction. -/
theorem relativeNormalPrimitive_contDiffOn
    (hsmooth : ContDiffOn ℝ ∞ α (S ×ˢ T)) :
    ContDiffOn ℝ ∞ (relativeNormalPrimitive α a z₀) (S ×ˢ T) := by
  have hf := segmentPrimitive_contDiffOn (hS.prod hT) (hoS.prod hoT) α hsmooth hclosed (a := (a, z₀)) ⟨ha, hz₀⟩
  have hr : ContDiff ℝ ∞ (fun y : E × F => (y.1, z₀)) := contDiff_fst.prodMk contDiff_const
  exact hf.sub (hf.comp hr.contDiffOn (fun y hy => ⟨hy.1, hz₀⟩))

end KnotHolonomy.Dots.Development.FlatCorrespondence
