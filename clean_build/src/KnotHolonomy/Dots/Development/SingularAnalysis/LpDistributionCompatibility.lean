import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolevEmbedding

/-!
# Cross-exponent Lp realizations of the same actual distribution

The uniqueness argument uses the pinned locally-integrable uniqueness theorem
against genuine real smooth compactly supported tests. It permits comparison of
L2 and L4 representatives without asserting a false global L4-to-L2 inclusion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap ENNReal ContDiff

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace LpDistributionCompatibility

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]

/-- Equal distributions from possibly different Lp exponents have equal actual fields a.e. -/
theorem ae_eq_of_distribution_eq (u : Lp F p (volume : Measure E)) (v : Lp F q (volume : Measure E))
    (h : (u : 𝓢'(E, F)) = (v : 𝓢'(E, F))) : (u : E → F) =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable hp.out)
    ((Lp.memLp v).locallyIntegrable hq.out)
  intro φ hφ hs
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hs.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  have he := congrArg (fun T : 𝓢'(E, F) => T (hc.toSchwartzMap hd)) h
  simpa using he

end LpDistributionCompatibility

namespace EuclideanSobolev
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
local instance distributionFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The constructed L4 embedding is the same physical-space function as the actual L2 value. -/
theorem embedding_ae_value (u : EuclideanDerivatives.H1 Base F) :
    (embedding u : Base → F) =ᵐ[volume] EuclideanDerivatives.value u := by
  apply LpDistributionCompatibility.ae_eq_of_distribution_eq
  rw [embedding_toDistribution, EuclideanDerivatives.value_toDistribution]

/-- The actual L2 representative, not a surrogate field, has finite critical L4 seminorm. -/
theorem value_memLp_four (u : EuclideanDerivatives.H1 Base F) :
    MemLp (EuclideanDerivatives.value u : Base → F) 4 volume :=
  (memLp_congr_ae (embedding_ae_value u)).mp (Lp.memLp (embedding u))

theorem embedding_injective : Function.Injective (embedding (F := F)) := by
  intro u v h
  apply BesselPotentialSpace.ext
  rw [← embedding_toDistribution u, ← embedding_toDistribution v, h]

/-- The actual critical seminorm estimate with the fully defined Euclidean constant. -/
theorem value_eLpNorm_four_le (u : EuclideanDerivatives.H1 Base F) :
    (eLpNorm (EuclideanDerivatives.value u : Base → F) 4 volume).toReal ≤ embeddingConstant * ‖u‖ := by
  rw [← eLpNorm_congr_ae (embedding_ae_value u), ← Lp.norm_def]
  exact norm_embedding_apply_le u

end EuclideanSobolev
end KnotHolonomy.Dots.Development.SingularAnalysis
