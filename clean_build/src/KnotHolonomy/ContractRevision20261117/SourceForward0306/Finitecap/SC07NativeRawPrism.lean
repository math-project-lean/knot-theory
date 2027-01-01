import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07RectangularPrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
open Set MeasureTheory Function Manifold
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

theorem contractTime_eval (k : ℕ) (A : TimeForms (X := E) (k+1)) (v : Fin k → E) :
    contractTime k A v = A (Fin.cons (0,1) ((ContinuousLinearMap.inl ℝ E ℝ) ∘ v)) :=
  SC11.insertT_eval A _

/-- Literal integration of the pulled product form with the time vector
inserted first. This is the raw operation; passage to globally smooth
forms also needs within-chart differentiation and transport. -/
def nativeRawPrism (k : ℕ) (A : PointForms (M := M × ℝ) (I.prod 𝓘(ℝ,ℝ)) (k+1)) :
    PointForms (M := M) I k :=
  fun p =>
    let res : BaseForms (X := E) k := ∫ t in (0:ℝ)..1, contractTime (X := E) k (A (p,t))
    res

#print axioms nativeRawPrism
#print axioms contractTime_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
