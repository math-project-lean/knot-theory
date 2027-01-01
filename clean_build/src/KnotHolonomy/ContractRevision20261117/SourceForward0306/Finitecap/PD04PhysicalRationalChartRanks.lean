import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRelativeHomologyLocalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalLineFromActualIntegerRank
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ChartSupportRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem original_coefficient_chart_ranks (e : OpenPartialHomeomorph X E) {Z : Set X} (s : Z ⊆ e.source)
    (cp : IsCompact Z) (star : StarConvex ℝ 0 (e '' Z)) (j : ℕ) (rank : Module.finrank ℝ E = j+2) (ne : Z.Nonempty) :
    Nonempty ((((qSubsetPair Zᶜ).chainComplex coeff).homology (j+2)) ≃ₗ[ℚ] ℚ) ∧
      ∀ k, j+2 < k → Subsingleton (((qSubsetPair Zᶜ).chainComplex coeff).homology k) := by
  obtain ⟨⟨intTop⟩,intAbove⟩ := physical_chart_rank e s cp star j rank ne
  have H := actual_relative_integer_to_rational Zᶜ (j+2)
  refine ⟨⟨actual_rational_line (integerToRationalRelativeH Zᶜ (j+2)).hom.toAddMonoidHom H.1 H.2 intTop⟩,?_⟩
  intro k hk
  letI := intAbove k hk
  exact qzero_of_positive_multiples (integerToRationalRelativeH Zᶜ k).hom.toAddMonoidHom (actual_relative_integer_to_rational Zᶜ k).1
#print axioms original_coefficient_chart_ranks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
