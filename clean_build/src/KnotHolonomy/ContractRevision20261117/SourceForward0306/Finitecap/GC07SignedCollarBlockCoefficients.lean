import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07AffineCollarGeodesic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Matrix
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03 GC04
def tailCoords {m : ℕ} (x : Coord (m+1)) : Coord m := fun i => x i.succ
def productCoefficients {m : ℕ} (B : Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ) : MetricCoeff (m+1) :=
  fun x i j => B (tailCoords x) (tailCoords (axisVector i)) (tailCoords (axisVector j)) +
    axisVector i 0 * axisVector j 0
theorem productCoefficients_normal {m : ℕ} (B : Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ)
    (x : Coord (m+1)) :
    (∀ j, productCoefficients B x 0 j = (1 : Mat (m+1)) 0 j) ∧
    ∀ t : ℝ, productCoefficients B (x + t • axisVector 0) = productCoefficients B x := by
  have zero : tailCoords (axisVector (0 : Fin (m+1))) = 0 := by
    ext k; simp [tailCoords,axisVector,Pi.single_apply,Fin.succ_ne_zero]
  constructor
  · intro j
    unfold productCoefficients; rw [zero]; simp [Matrix.one_apply,axisVector,Pi.single_apply,eq_comm]
  · intro t
    have e : tailCoords (x + t • axisVector 0) = tailCoords x := by
      funext k; simp [tailCoords,axisVector,Pi.single_apply,Fin.succ_ne_zero]
    ext i j; unfold productCoefficients; rw [e]
#print axioms productCoefficients_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
