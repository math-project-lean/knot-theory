import Joint860QualifiedV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MatrixFromTensor
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03
variable {m : ℕ}
inductive Unit866Length (g : MetricCoeff m) (U : Set (Coord m)) : Coord m → Coord m → ℝ → Prop where
  | seg (X : ℝ → Coord m) (reg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 X t)
      (inside : MapsTo X (Icc (0:ℝ) 1) U) :
      Unit866Length g U (X 0) (X 1) (pathLength g X 0 1)
  | join {x y z : Coord m} {l k : ℝ} :
      Unit866Length g U x y l → Unit866Length g U y z k → Unit866Length g U x z (l+k)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
