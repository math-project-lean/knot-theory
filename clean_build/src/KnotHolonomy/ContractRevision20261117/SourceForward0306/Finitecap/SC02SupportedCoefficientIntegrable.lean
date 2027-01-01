import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF02
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02

variable {M : Type*} [TopologicalSpace M]
local notation "E" => EuclideanSpace ℝ (Fin 4)

def chartSupportedCoefficient (e : OpenPartialHomeomorph M E) (χ : M → ℝ) (b : E → ℂ) : E → ℂ :=
  e.target.indicator (fun z => χ (e.symm z) • b z)

theorem chartSupportedCoefficient_support
    (e : OpenPartialHomeomorph M E) (χ : M → ℝ) (b : E → ℂ)
    (K : Set M) (hK : IsCompact K) (hKt : K ⊆ e.source)
    (hKzero : ∀ z ∈ e.target, e.symm z ∉ K → χ (e.symm z) • b z = 0) :
    tsupport (chartSupportedCoefficient e χ b) ⊆ e '' K := by
  have hi : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKt)
  apply closure_minimal _ hi.isClosed
  intro z hz
  by_cases ho : z ∈ e.target
  · have hm : e.symm z ∈ K := by
      by_contra hn
      exact hz (by rw [chartSupportedCoefficient,indicator_of_mem ho,hKzero z ho hn])
    exact ⟨e.symm z,hm,e.right_inv ho⟩
  · exact False.elim (hz (indicator_of_notMem ho _))

theorem chartSupportedCoefficient_continuous
    (e : OpenPartialHomeomorph M E) (χ : M → ℝ) (b : E → ℂ)
    (hχ : Continuous χ) (hb : ContinuousOn b e.target)
    (K : Set M) (hK : IsCompact K) (hKt : K ⊆ e.source)
    (hKzero : ∀ z ∈ e.target, e.symm z ∉ K → χ (e.symm z) • b z = 0) :
    Continuous (chartSupportedCoefficient e χ b) := by
  have hsupport := chartSupportedCoefficient_support e χ b K hK hKt hKzero
  have hi : IsClosed (e '' K) := (hK.image_of_continuousOn (e.continuousOn.mono hKt)).isClosed
  have ht : e '' K ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hKt hz)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ e.target
  · have hcont : ContinuousOn (fun t => χ (e.symm t) • b t) e.target :=
      (hχ.comp_continuousOn e.continuousOn_symm).smul hb
    apply (hcont.continuousAt (e.open_target.mem_nhds hz)).congr
    filter_upwards [e.open_target.mem_nhds hz] with t ht'
    exact (indicator_of_mem ht' (fun u : E => χ (e.symm u) • b u)).symm
  · have hn : z ∉ e '' K := fun hz' => hz (ht hz')
    have hconst : ContinuousAt (fun _ : E => (0 : ℂ)) z := continuousAt_const
    refine hconst.congr ?_
    filter_upwards [hi.isOpen_compl.mem_nhds hn] with t ht'
    symm
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => ht' (hsupport h)

theorem chartSupportedCoefficient_integrable
    (e : OpenPartialHomeomorph M E) (χ : M → ℝ) (b : E → ℂ)
    (hχ : Continuous χ) (hb : ContinuousOn b e.target)
    (K : Set M) (hK : IsCompact K) (hKt : K ⊆ e.source)
    (hKzero : ∀ z ∈ e.target, e.symm z ∉ K → χ (e.symm z) • b z = 0) :
    Integrable (chartSupportedCoefficient e χ b) volume := by
  have h := chartSupportedCoefficient_continuous e χ b hχ hb K hK hKt hKzero
  have ht := chartSupportedCoefficient_support e χ b K hK hKt hKzero
  have hi : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKt)
  exact h.integrable_of_hasCompactSupport (hi.of_isClosed_subset (by exact isClosed_closure) ht)

#print axioms chartSupportedCoefficient_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
