import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09NativeCoordinateLines
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry
open GC01

theorem nativeLine_projection_self (i : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) :
    EuclideanSpace.proj i (nativeLine i y t) = t := by
  change (i.insertNth (α := fun _ => ℝ) t y) i = t
  exact Fin.insertNth_apply_same _ _ _

theorem nativeTangentLine_normal (i : Fin 3) (y : Fin 3 → ℝ) (t : ℝ) :
    EuclideanSpace.proj (0 : Fin 4) (nativeLine i.succ y t) = y 0 := by
  change (i.succ.insertNth (α := fun _ => ℝ) t y) 0 = y 0
  have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i.succ t y 0
  simpa using h

theorem nativeLine_zero_time (y : Fin 3 → ℝ) :
    nativeLine 0 y 0 = tangentialInsertCLM4 y := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

#print axioms nativeLine_projection_self
#print axioms nativeTangentLine_normal
#print axioms nativeLine_zero_time
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
