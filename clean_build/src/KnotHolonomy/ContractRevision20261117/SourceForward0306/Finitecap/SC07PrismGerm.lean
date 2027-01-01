import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CompactChartGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ProductChartDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07WithinIntegralSmooth
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set Manifold Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
local notation "IP" => I.prod 𝓘(ℝ,ℝ)

theorem extDerivWithin_restrict {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Set X} (hST : S ⊆ T) {x : X} (hx : UniqueDiffWithinAt ℝ S x)
    (k : ℕ) (f : X → X [⋀^Fin k]→L[ℝ] ℂ)
    (hf : DifferentiableWithinAt ℝ f T x) :
    extDerivWithin f S x = extDerivWithin f T x := by
  unfold extDerivWithin
  rw [fderivWithin_subset hST hx hf]

theorem timeCoordinate_nativeD_germ [IsManifold I ∞ M] {S : Set E} (p : M)
    (hST : S ⊆ (extChartAt I p).target) (hSU : UniqueDiffOn ℝ S)
    (k : ℕ) (A : NativeSmooth (M := M × ℝ) IP k) {z : E} (hz : z ∈ S) (t : ℝ) :
    nativeCoordinate IP (k+1) (nativeD IP k A).val (p,0) (z,t) =
      extDerivWithin (nativeCoordinate IP k A.val (p,0)) (subSlab S) (z,t) := by
  have hsub : subSlab S ⊆ (extChartAt IP (p,(0:ℝ))).target := by
    rw [timeChart_target I p]
    exact prod_mono hST Subset.rfl
  have hm : (z,t) ∈ subSlab S := ⟨hz,mem_univ _⟩
  rw [show (nativeD IP k A).val = nativeRawD IP k A.val from rfl,
    nativeCoordinate_nativeRawD IP k A (p,0) (z,t) (hsub hm)]
  exact (extDerivWithin_restrict hsub ((hSU.prod uniqueDiffOn_univ) _ hm) k _ 
    ((A.property (p,0)).differentiableOn (by simp) _ (hsub hm))).symm

#print axioms timeCoordinate_nativeD_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
