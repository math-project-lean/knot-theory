import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFrameGerm

/-! Joint native smoothness of the constructed full parallel frame over a
genuine simply connected pullback source. The spatial neighborhood is uniform
in the parameter by the preceding actual path-component argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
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
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H'' : Type*} [TopologicalSpace H''] (L : ModelWithCorners ℝ W H'')
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (f : C(Y, M)) (hf : ContMDiff L 𝓘(ℝ, E) ∞ f)
  {a : Y} (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

include hF hFs hρs hf in
/-- The actual transported frame is jointly smooth on the native source
times the native parameter. Reference paths themselves need no continuity. -/
theorem familyPullbackFrame_contMDiff :
    ContMDiff (L.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z : Y × S => (familyPullbackFrame C A F hD hPDE f η q z : Matrix2)) := by
  intro z
  let i := C.indexAt (f z.1)
  have hi : f z.1 ∈ C.baseSet i := C.mem_baseSet_at _
  have hleft : ContMDiffAt (L.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun w : Y × S => (F i (f w.1, w.2) : Matrix2)) z :=
    (hFs i (f z.1, z.2) hi).comp (f := fun w : Y × S => (f w.1, w.2)) z
      (((hf z.1).comp z contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hfixed := familyFrame_fixedPoint_contMDiff J C F hFs i (f z.1) hi
  have hinv : ContMDiffAt (L.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun w : Y × S => (((F i (f z.1, w.2))⁻¹ : SU2) : Matrix2)) z :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt
      ((hfixed z.2).comp z contMDiffAt_snd)
  have htransport := familyFrame_fixedPathTransport_contMDiff J C p ρ A F hD hPDE hF hFs hρs
    (mappedReferencePath f η q z.1)
  have hright : ContMDiffAt (L.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun w : Y × S => (familyPullbackFrame C A F hD hPDE f η q (z.1, w.2) : Matrix2)) z :=
    (htransport z.2).comp z contMDiffAt_snd
  have hm : ContDiff ℝ ∞ (fun u : Matrix2 × Matrix2 => u.1 * u.2) :=
    matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd
  have hlocal := hm.contDiffAt.comp_contMDiffAt
    (hleft.prodMk_space (hm.contDiffAt.comp_contMDiffAt (hinv.prodMk_space hright)))
  apply hlocal.congr_of_eventuallyEq
  have hn := familyPullbackFrame_uniform_local_germ C A F hD hPDE f η q i hi
  have hp : Tendsto (fun w : Y × S => w.1) (𝓝 z) (𝓝 z.1) := continuous_fst.continuousAt
  filter_upwards [hp.eventually hn] with w hw
  exact congrArg (fun U : SU2 => (U : Matrix2)) (hw w.2)

end KnotHolonomy.Dots.Development.FlatCorrespondence
