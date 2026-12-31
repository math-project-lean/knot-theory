import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleConnection

/-! Native zero gauges of genuinely compatible local full-SU2 frames agree
on overlap. The proof differentiates actual constant transition germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Genuine equality of full-SU2 frame germs implies equality of their native
gauges of zero, including the actual derivative term. -/
theorem nativeZeroGauge_eq_of_germ (F G : M → SU2) {x : M} (he : F =ᶠ[𝓝 x] G) :
    manifoldGaugeTransform I 0 F x = manifoldGaugeTransform I 0 G x := by
  have hx := he.eq_of_nhds
  have hm := he.mono (fun y hy => congrArg (fun u : SU2 => (u : Matrix2)) hy)
  apply ContinuousLinearMap.ext
  intro v
  simp only [manifoldGaugeTransform_apply, Pi.zero_apply, zero_apply,
    mul_zero, zero_mul, zero_sub]
  rw [mvfderiv_eq_of_eventuallyEq I hm, hx]

/-- Right multiplication by a fixed actual SU2 matrix leaves a native zero
gauge unchanged, proved by the true pointwise matrix product derivative. -/
theorem nativeZeroGauge_right_constant [I.Boundaryless] (F : M → SU2) (c : SU2) {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (F y : Matrix2)) x) :
    manifoldGaugeTransform I 0 (fun y => F y * c) x = manifoldGaugeTransform I 0 F x := by
  apply ContinuousLinearMap.ext
  intro v
  have hi : (c : Matrix2) * ((c⁻¹ : SU2) : Matrix2) = 1 := by
    change ((c * c⁻¹ : SU2) : Matrix2) = 1
    simp
  simp only [manifoldGaugeTransform_apply, Pi.zero_apply, zero_apply,
    mul_zero, zero_mul, zero_sub, Submonoid.coe_mul, mul_inv_rev,
    matrix_mvfderiv_mul_apply I v hF mdifferentiableAt_const,
    mvfderiv_const, add_zero, mul_assoc]
  rw [← mul_assoc (c : Matrix2), hi, one_mul]

variable [I.Boundaryless] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x) (ρ : FundamentalGroup M b →* SU2)
  (F : ι → M → SU2)

/-- Actual representation transitions supply the constant frame germ needed
for native connection gluing. No assumed flatness or connection is an input. -/
theorem compatibleFrame_constant_germ
    (hF : ∀ i j y, F j y * representationTransition C p ρ i j y = F i y)
    (i j : ι) {x : M} (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    (F i) =ᶠ[𝓝 x] (fun y => F j y * representationTransition C p ρ i j x) := by
  filter_upwards [representationTransition_eventually_eq C p ρ i j hx] with y hy
  rw [← hy]
  exact (hF i j y).symm

/-- The native gauges of zero of actual compatible frames agree on overlap. -/
theorem compatibleFrame_zeroGauge_eq
    (hF : ∀ i j y, F j y * representationTransition C p ρ i j y = F i y)
    (hd : ∀ i x, x ∈ C.baseSet i →
      MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x)
    (i j : ι) {x : M} (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    manifoldGaugeTransform I 0 (F i) x = manifoldGaugeTransform I 0 (F j) x :=
  (nativeZeroGauge_eq_of_germ I _ _ (compatibleFrame_constant_germ C p ρ F hF i j hx)).trans
    (nativeZeroGauge_right_constant I (F j) _ (hd j x hx.2))

end KnotHolonomy.Dots.Development.FlatCorrespondence
