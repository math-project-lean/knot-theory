import KnotHolonomy.Dots.Development.FlatCorrespondence.SimplyConnectedPullbackPaths
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyFixedPathTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameLocalTransport

/-! Actual full parallel frames pulled to a genuinely simply connected
source. A single spatial path-component neighborhood works for EVERY parameter;
the uniform local formula is proved before deriving joint smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι S : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : S → TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M × S → SU2)
  (hD : ∀ t i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x)
  (hPDE : ∀ t i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i (y, t) : Matrix2)) x v = -(A t x v * (F i (x, t) : Matrix2)))
  {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (f : C(Y, M)) {b : M} {a : Y} (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

/-- The full matrix frame is actual covering transport of the actual mapped
reference path with its fixed access whisker. -/
def familyPullbackFrame (z : Y × S) : SU2 :=
  parallelFrameTransport C (A z.2) (fun i x => F i (x, z.2)) (hD z.2) (hPDE z.2)
    (mappedReferencePath f η q z.1)

/-- Its actual base value is the genuine access-path transport. -/
theorem familyPullbackFrame_base (t : S) :
    familyPullbackFrame C A F hD hPDE f η q (a, t) =
      parallelFrameTransport C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t) η := by
  rw [familyPullbackFrame, mappedReferencePath_base]

/-- An actual spatial neighborhood supplies one parallel-frame formula for
all parameters. It is built from the path component of the true preimage patch;
no interchange of pointwise neighborhood quantifiers is used. -/
theorem familyPullbackFrame_uniform_local_germ (i : ι) {y : Y} (hy : f y ∈ C.baseSet i) :
    ∀ᶠ z in 𝓝 y, ∀ t : S,
      familyPullbackFrame C A F hD hPDE f η q (z, t) =
        F i (f z, t) * ((F i (f y, t))⁻¹ * familyPullbackFrame C A F hD hPDE f η q (y, t)) := by
  have hn : pathComponentIn (f ⁻¹' C.baseSet i) y ∈ 𝓝 y :=
    (((C.isOpen_baseSet i).preimage f.continuous).pathComponentIn y).mem_nhds
      (mem_pathComponentIn_self hy)
  filter_upwards [hn] with z hz
  rcases hz with ⟨γ, hγ⟩
  intro t
  change parallelFrameTransport C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t)
      (mappedReferencePath f η q z) = _
  rw [mappedReferencePath_append f η q (Path.Homotopic.Quotient.mk γ),
    parallelFrameTransport_trans, ← Path.Homotopic.Quotient.mk_map]
  have hl : parallelFrameTransport C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t)
      (Path.Homotopic.Quotient.mk (γ.map f.continuous)) = F i (f z, t) * (F i (f y, t))⁻¹ := by
    simpa only [Path.Homotopic.Quotient.mk''_eq_mk] using
      parallelFrameTransport_local C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t) i
        (γ.map f.continuous) (fun u => hγ u)
  rw [hl, mul_assoc]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
