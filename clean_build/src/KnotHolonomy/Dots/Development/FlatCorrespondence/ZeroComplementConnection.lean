import KnotHolonomy.Dots.Development.FlatCorrespondence.GlobalParallelFrameTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy

/-! The actual zero canonical tangent form is smooth and flat, and its recovered
full-SU2 representation is literally trivial. The proof uses its genuine global
identity frame and native covering transport on all continuous path classes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def zeroComplementForm (K : Representative) : TangentMatrixForm (𝓡 3) (M := Complement K) := 0

theorem zeroComplementForm_su2 (K : Representative) (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    zeroComplementForm K x v ∈ su2 := su2.zero_mem

theorem zeroComplementForm_contMDiff (K : Representative) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => zeroComplementForm K z.proj z.2) :=
  contMDiff_const

theorem zeroComplementForm_chart (K : Representative) (a : Complement K) :
    complementChartForm K (zeroComplementForm K) a = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem zeroComplementForm_flat (K : Representative) (x : Complement K) :
    complementCurvature K (zeroComplementForm K) x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [complementCurvature_apply, zeroComplementForm_chart]
  simp [matrixFormCurvature]

/-- Full original holonomy, including its center, is exactly the identity
homomorphism for the genuine zero connection. -/
theorem complementFlatHolonomy_zero (K : Representative) (b : Complement K) :
    complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b = 1 := by
  let A := zeroComplementForm K
  let C := complementParallelCover K A (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K)
  have hI : ∀ x (v : TangentSpace (𝓡 3) x),
      mvfderiv (𝓡 3) (fun _ : Complement K => ((1 : SU2) : Matrix2)) x v =
        -(A x v * ((1 : SU2) : Matrix2)) := by
    intro x v
    change mvfderiv (𝓡 3) (fun _ : Complement K => (1 : Matrix2)) x v = -(0 * 1)
    simp [mvfderiv_const]
  exact parallelFrameHolonomy_eq_one_of_globalFrame C A (fun _ => 1) mdifferentiable_const hI
    (complementParallelFrame K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K))
    (complementParallelFrame_mdifferentiableAt K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K))
    (complementParallelFrame_mvfderiv K A (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K)) b

end KnotHolonomy.Dots.Development.FlatCorrespondence
