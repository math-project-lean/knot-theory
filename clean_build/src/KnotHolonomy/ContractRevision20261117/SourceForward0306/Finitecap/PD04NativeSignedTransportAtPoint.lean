import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ChartNormalizationReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ChartPacket
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open PD05
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem nativeCentered_eq_physical (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) (z : integralLocalHomology n p) :
    centeredChartPointZ n e p hp z = physicalChartToZero n e p hp z := (physicalChartToZero_readback n e p hp z).symm
theorem nativeClock_transport_positive (n : ℕ) (rank : Module.finrank ℝ E = n+1) (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source) (der : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det) (z : integralLocalHomology (n+1) p) :
    centeredChartPointZ (n+1) e p he z = physicalChartToZero (n+1) f p hf z :=
  (nativeCentered_eq_physical _ e p he z).trans (LinearMap.congr_fun (physicalChartToZero_positive_overlap e f p he hf der pos n rank) z)
#print axioms nativeClock_transport_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
