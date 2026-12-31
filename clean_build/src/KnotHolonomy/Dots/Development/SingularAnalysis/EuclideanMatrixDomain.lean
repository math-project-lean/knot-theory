import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph
import KnotHolonomy.Analysis.SU2AngularConnection

/-!
# The actual matrix-valued Euclidean weak domain

The coefficient type is the existing Matrix2 with its Elementwise norm.
This is obtained directly from the distributional graph, which works for
complete normed complex coefficients. It does not identify this norm with
a Hilbert/Frobenius norm, assert su(2)-valuedness, or impose gauge/end conditions.
-/
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise SchwartzMap
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace EuclideanMatrixDomain

abbrev Base := KnotHolonomy.Dots.SharedGeometry.E4
abbrev MatrixL2 := EuclideanDerivatives.L2 Base Matrix2
abbrev MatrixWeakH1 := EuclideanWeakGraph.WeakH1 (F := Matrix2) EuclideanWeakGraph.ambientDirections

theorem matrixWeakH1_complete : CompleteSpace MatrixWeakH1 := inferInstance

def value : MatrixWeakH1 →L[ℂ] MatrixL2 := EuclideanWeakGraph.value EuclideanWeakGraph.ambientDirections

def derivative (i : Fin 4) : MatrixWeakH1 →L[ℂ] MatrixL2 :=
  EuclideanWeakGraph.derivative EuclideanWeakGraph.ambientDirections i

theorem value_injective : Function.Injective value := EuclideanWeakGraph.value_injective _

theorem value_denseRange : DenseRange value := EuclideanWeakGraph.value_denseRange _

theorem graph_isClosed :
    IsClosed (EuclideanWeakGraph.weakGraph (F := Matrix2) EuclideanWeakGraph.ambientDirections :
      Set (MatrixL2 × (Fin 4 → MatrixL2))) := EuclideanWeakGraph.weakGraph_isClosed _

theorem derivative_toDistribution (i : Fin 4) (u : MatrixWeakH1) :
    Lp.toTemperedDistributionCLM Matrix2 (volume : Measure Base) 2 (derivative i u) =
      LineDeriv.lineDerivOp (EuclideanWeakGraph.ambientDirections i)
        (Lp.toTemperedDistributionCLM Matrix2 (volume : Measure Base) 2 (value u)) :=
  EuclideanWeakGraph.derivative_toDistribution _ _ _

theorem norm_value_le : ‖value‖ ≤ 1 := EuclideanWeakGraph.norm_value_le _

theorem norm_derivative_le (i : Fin 4) : ‖derivative i‖ ≤ 1 := EuclideanWeakGraph.norm_derivative_le _ _

/-- The actual smooth matrix core, with the existing matrix coefficient norm unchanged. -/
def fromSchwartz (f : 𝓢(Base, Matrix2)) : MatrixWeakH1 := EuclideanWeakGraph.fromSchwartz _ f

theorem derivative_fromSchwartz_ae (i : Fin 4) (f : 𝓢(Base, Matrix2)) :
    derivative i (fromSchwartz f) =ᵐ[volume]
      (fun x => fderiv ℝ (fun y => f y) x (EuclideanWeakGraph.ambientDirections i)) :=
  EuclideanWeakGraph.derivative_fromSchwartz_ae _ _ _

end EuclideanMatrixDomain
end KnotHolonomy.Dots.Development.SingularAnalysis
