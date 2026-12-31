import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameLocalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPicard

/-!
# Realization of the native frame covering in the original matrix bundle

Actual discrete chart germs express every continuous covering lift as the
original genuine parallel frame times a fixed full SU2 element. This proves
continuity and the actual native pullback parallel equation for the realized
matrix frame whenever the projected map is genuinely differentiable.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- Actual full-group local expression of any genuine continuous covering lift. -/
theorem parallelFrameCoverValue_local_germ {Y : Type*} [TopologicalSpace Y]
    (s : Y → (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (hs : Continuous s)
    (y : Y) (i : ι) (hy : (s y).proj ∈ C.baseSet i) :
    (fun z => parallelFrameCoverValue C A U hU hPDE (s z)) =ᶠ[𝓝 y]
      (fun z => U i (s z).proj * ((parallelFrameCoverCore C A U hU hPDE).localTriv i (s y)).2.value) := by
  filter_upwards [discreteCurve_local_germ (parallelFrameCoverCore C A U hU hPDE) s hs y i hy]
    with z hz
  rw [parallelFrameCoverValue_localTriv C A U hU hPDE i, hz]

/-- The native covering realization is genuinely continuous in the original matrix topology. -/
theorem parallelFrameCoverValue_matrix_continuous :
    Continuous (fun e => (parallelFrameCoverValue C A U hU hPDE e : Matrix2)) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  let i := C.indexAt e.proj
  have hi : e.proj ∈ C.baseSet i := C.mem_baseSet_at e.proj
  have hg := parallelFrameCoverValue_local_germ C A U hU hPDE (fun z => z) continuous_id e i hi
  have hu : ContinuousAt (fun z : (parallelFrameCoverCore C A U hU hPDE).TotalSpace =>
      (U i z.proj : Matrix2)) e :=
    (hU i e.proj hi).continuousAt.comp (parallelFrameCoverCore C A U hU hPDE).continuous_proj.continuousAt
  have hm := (matrixLeftMultiplication.continuous.continuousAt.comp hu).clm_apply
    (continuousAt_const (y :=
      (((parallelFrameCoverCore C A U hU hPDE).localTriv i e).2.value : Matrix2)))
  apply hm.congr_of_eventuallyEq
  exact hg.mono (fun z hz => congrArg (fun g : SU2 => (g : Matrix2)) hz)

section NativeRealization
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A genuinely differentiable projected map makes the actual realized lift
matrix differentiable, using the proved local frame germ. -/
theorem parallelFrameCoverValue_mdifferentiableAt
    (s : N → (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (hs : Continuous s) {y : N}
    (hf : MDifferentiableAt J 𝓘(ℝ, E) (fun z => (s z).proj) y) :
    MDifferentiableAt J 𝓘(ℝ, Matrix2)
      (fun z => (parallelFrameCoverValue C A U hU hPDE (s z) : Matrix2)) y := by
  let i := C.indexAt (s y).proj
  have hi : (s y).proj ∈ C.baseSet i := C.mem_baseSet_at (s y).proj
  have hg := parallelFrameCoverValue_local_germ C A U hU hPDE s hs y i hi
  have hu := (hU i (s y).proj hi).comp y hf
  have hm := matrix_mdifferentiableAt_mul J hu
    (mdifferentiableAt_const (c :=
      (((parallelFrameCoverCore C A U hU hPDE).localTriv i (s y)).2.value : Matrix2)))
  apply hm.congr_of_eventuallyEq
  exact hg.mono (fun z hz => congrArg (fun g : SU2 => (g : Matrix2)) hz)

/-- Every genuine continuous covering lift satisfies the original native pulled-back
parallel equation wherever its actual projected map is differentiable. -/
theorem parallelFrameCoverValue_native_parallel [J.Boundaryless]
    (s : N → (parallelFrameCoverCore C A U hU hPDE).TotalSpace) (hs : Continuous s) {y : N}
    (hf : MDifferentiableAt J 𝓘(ℝ, E) (fun z => (s z).proj) y) (v : TangentSpace J y) :
    mvfderiv J (fun z => (parallelFrameCoverValue C A U hU hPDE (s z) : Matrix2)) y v =
      -(A (s y).proj (mfderiv J 𝓘(ℝ, E) (fun z => (s z).proj) y v) *
        (parallelFrameCoverValue C A U hU hPDE (s y) : Matrix2)) := by
  let i := C.indexAt (s y).proj
  have hi : (s y).proj ∈ C.baseSet i := C.mem_baseSet_at (s y).proj
  have hg := parallelFrameCoverValue_local_germ C A U hU hPDE s hs y i hi
  have hgm := hg.mono (fun z hz => congrArg (fun g : SU2 => (g : Matrix2)) hz)
  have hu := (hU i (s y).proj hi).comp y hf
  rw [mvfderiv_eq_of_eventuallyEq J hgm]
  simp only [Submonoid.coe_mul]
  change MDifferentiableAt J 𝓘(ℝ, Matrix2) (fun z => (U i (s z).proj : Matrix2)) y at hu
  rw [matrix_mvfderiv_mul_apply J v hu mdifferentiableAt_const,
    mvfderiv_const, zero_apply, mul_zero, add_zero]
  have hcomp : mvfderiv J (fun z => (U i (s z).proj : Matrix2)) y v =
      mvfderiv 𝓘(ℝ, E) (fun z => (U i z : Matrix2)) (s y).proj
        (mfderiv J 𝓘(ℝ, E) (fun z => (s z).proj) y v) := by
    simpa only [Function.comp_def] using! mvfderiv_comp_apply y (hU i (s y).proj hi) hf v
  rw [hcomp, hPDE i (s y).proj hi]
  rw [parallelFrameCoverValue_localTriv C A U hU hPDE i]
  simp only [Submonoid.coe_mul, neg_mul, mul_assoc]

end NativeRealization
end KnotHolonomy.Dots.Development.FlatCorrespondence
