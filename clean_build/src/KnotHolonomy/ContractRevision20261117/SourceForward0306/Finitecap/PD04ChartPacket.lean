import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalChartPositiveGenerator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04CompactStarStrongRetraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalEmptySupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Metric DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
abbrev HQ {X : Type} [TopologicalSpace X] (k : ℕ) (K : Set X) := ((qSubsetPair Kᶜ).chainComplex coeff).homology k
def RadialProof {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) : Prop :=
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ S,‖x‖ < R) ∧ ∃ H : C(unitInterval × ↥(Sᶜ),↥(Sᶜ)),
      (∀ x,H (0,x) = x) ∧ (∀ x,‖(H (1,x)).val‖ = R) ∧ (∀ t x,‖x.val‖ = R → H (t,x) = x) ∧
      ∀ t x,(H (t,x)).val = radialPath R t.val x.val
def PositiveSupportResult {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (μ : integralLocalHomology n (0:E)) (e : OpenPartialHomeomorph X E) (K : Set X) : Prop :=
    ∃ ins : K ⊆ e.source, (∀ j, n < j → Subsingleton (HQ j K)) ∧ RadialProof (e '' K) ∧
    ∃ z : integralRelativeHomology n Kᶜ, (∃ C : integralRelativeHomology n Kᶜ ≃ₗ[ℤ] ℤ,C z = 1) ∧
      (∀ p : K,centeredChartPointZ n e p.val (ins p.property) (chartRestrictZ n (singleton_subset_iff.mpr p.property) z) = μ) ∧
      ∃ G : (HQ n K) ≃ₗ[ℚ] ℚ,G ((integerToRationalRelativeH Kᶜ n).hom z) = 1
theorem calibrated_chart_packet {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (j : ℕ) (rank : Module.finrank ℝ E = j+2) (μ : integralLocalHomology (j+2) (0:E)) (clock : integralLocalHomology (j+2) (0:E) ≃ₗ[ℤ] ℤ) (cal : clock μ = 1)
    (e : OpenPartialHomeomorph X E) {K : Set X} (kc : IsCompact K) (ks : K ⊆ e.source) (star : StarConvex ℝ 0 (e '' K)) (ne : K.Nonempty) :
    PositiveSupportResult (j+2) μ e K :=
  ⟨ks,(original_coefficient_chart_ranks e ks kc star j rank ne).2,compact_star_strong_retraction star (star.mem (ne.image e)) (kc.image_of_continuousOn (e.continuousOn.mono ks)),
      original_chart_primitive _ μ clock cal e kc ks star ne⟩
#print axioms calibrated_chart_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
