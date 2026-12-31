import KnotHolonomy.Dots.Development.FlatCorrespondence.CompatibleFrameTransport

/-! Parameter smoothness of genuine full transport along a fixed actual
continuous path class. It follows from the constructed compatible frame family
and genuine word smoothness, with no arbitrary continuous-path ODE assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ V H')
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : S → (FundamentalGroup M b →* SU2))
  (A : S → TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M × S → SU2)
  (hD : ∀ t i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x)
  (hPDE : ∀ t i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i (y, t) : Matrix2)) x v = -(A t x v * (F i (x, t) : Matrix2)))
  (hF : ∀ t i j x, F j (x, t) * representationTransition C p (ρ t) i j x = F i (x, t))
  (hFs : ∀ i z, z.1 ∈ C.baseSet i →
    ContMDiffAt ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, Matrix2) ∞ (fun w => (F i w : Matrix2)) z)
  (hρs : ∀ γ, ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))

include hFs in
/-- At a fixed spatial point of an actual patch, the local full frame is
genuinely smooth in the native parameter. -/
theorem familyFrame_fixedPoint_contMDiff (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t : S => (F i (x, t) : Matrix2)) := by
  intro t
  exact (hFs i (x, t) hx).comp t (contMDiffAt_const.prodMk contMDiffAt_id)

include hF hFs hρs in
/-- Full covering transport on each fixed actual endpoint-relative path
class is a smooth parameter function, including the SU2 central data. -/
theorem familyFrame_fixedPathTransport_contMDiff {x y : M}
    (γ : Path.Homotopic.Quotient x y) :
    ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t : S =>
      (parallelFrameTransport C (A t) (fun i z => F i (z, t)) (hD t) (hPDE t) γ : Matrix2)) := by
  have hy : ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t : S => (F (C.indexAt y) (y, t) : Matrix2)) :=
    familyFrame_fixedPoint_contMDiff J C F hFs (C.indexAt y) y (C.mem_baseSet_at y)
  have hx : ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t : S => (F (C.indexAt x) (x, t) : Matrix2)) :=
    familyFrame_fixedPoint_contMDiff J C F hFs (C.indexAt x) x (C.mem_baseSet_at x)
  have hr : ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t : S =>
      ((representationTransport (ρ t) (bundlePathFrame C p) γ : SU2) : Matrix2)) :=
    hρs (basedLoop (bundlePathFrame C p) γ)
  have he : (fun t : S =>
      (parallelFrameTransport C (A t) (fun i z => F i (z, t)) (hD t) (hPDE t) γ : Matrix2)) =
      (fun t => (F (C.indexAt y) (y, t) : Matrix2) *
        ((representationTransport (ρ t) (bundlePathFrame C p) γ : SU2) : Matrix2) *
        ((F (C.indexAt x) (x, t))⁻¹ : SU2)) := by
    funext t
    exact congrArg (fun U : SU2 => (U : Matrix2))
      (compatibleFrame_transport C p (ρ t) (A t) (fun i z => F i (z, t)) (hD t) (hPDE t) (hF t) γ)
  rw [he]
  intro t
  have hi : ContMDiffAt J 𝓘(ℝ, Matrix2) ∞
      (fun q : S => (((F (C.indexAt x) (x, q))⁻¹ : SU2) : Matrix2)) t :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt (hx t)
  have hm : ContDiff ℝ ∞ (fun z : Matrix2 × Matrix2 => z.1 * z.2) :=
    matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd
  exact hm.contDiffAt.comp_contMDiffAt
    ((hm.contDiffAt.comp_contMDiffAt ((hy t).prodMk_space (hr t))).prodMk_space hi)

end KnotHolonomy.Dots.Development.FlatCorrespondence
