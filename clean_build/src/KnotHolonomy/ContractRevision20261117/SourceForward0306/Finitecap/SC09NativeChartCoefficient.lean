import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open SC01 ContinuousAlternatingMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

/-- Genuine coordinate coefficient, without a chart-dependent renormalization. -/
def nativeChartCoefficient (k : ℕ) (p : M) (frame : Fin k → E) :
    NativeSmooth (M := M) I k →ₗ[ℂ] (E → ℂ) where
  toFun a z := nativeCoordinate I k a.val p z frame
  map_add' a b := by
    funext z
    change nativeCoordinate I k (a.val+b.val) p z frame = _
    rw [nativeCoordinate_add]
    rfl
  map_smul' c a := by
    funext z
    change nativeCoordinate I k (c • a.val) p z frame = _
    rw [nativeCoordinate_smul]
    rfl

theorem nativeChartCoefficient_continuousOn (k : ℕ) (p : M) (frame : Fin k → E)
    (a : NativeSmooth (M := M) I k) :
    ContinuousOn (nativeChartCoefficient I k p frame a) (extChartAt I p).target :=
  (ContinuousAlternatingMap.apply ℝ E ℂ frame).continuous.comp_continuousOn
    (a.property p).continuousOn

def weightCoefficient {X : Type*} (w : X → ℝ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun a x := w x • a x
  map_add' a b := by
    funext x
    exact smul_add (w x) (a x) (b x)
  map_smul' c a := by
    funext x
    exact smul_comm (w x) c (a x)

#print axioms nativeChartCoefficient
#print axioms nativeChartCoefficient_continuousOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
