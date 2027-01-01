import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG09
import DG08961ActualPrism
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
open DG09965
/-- Literal V3 DG09 actual certificate is consumed, not an imported name probe. -/
theorem actual_common_coordinate_parameter (m:ℕ) (f:Fin m→Coord 4→Coord 4)
    (U:Fin m→Set (Coord 4)) (hU:∀j,IsOpen (U j))
    (hf:∀j,ContDiffOn ℝ 1 (f j) (U j)) (ε:ℝ) (hε:0<ε) :
    ∃y∈Metric.ball (0:Coord 4) ε,∀j x,x∈U j→f j x=y→Function.Bijective (fderiv ℝ (f j) x) :=
  DG09.actual.regular4 m f U hU hf 0 ε hε
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
