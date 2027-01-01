import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EmptySupportIntegral
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PhysicalRationalChartRanks
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
theorem empty_rational_homology (X : Type) [TopologicalSpace X] (k : ℕ) :
    Subsingleton (((qSubsetPair (univ : Set X)).chainComplex coeff).homology k) := by
  letI := empty_integral_homology X k
  exact qzero_of_positive_multiples (integerToRationalRelativeH (univ : Set X) k).hom.toAddMonoidHom (actual_relative_integer_to_rational (univ : Set X) k).1
#print axioms empty_rational_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
