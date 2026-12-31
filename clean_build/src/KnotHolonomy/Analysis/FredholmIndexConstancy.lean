import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Index constancy for actual continuous Fredholm families

This is the reusable connectedness step, on actual fixed normed spaces.
It does not construct a singular cylinder operator, its domains, its
Fredholm property, or an identification with an instanton grading.
Those analytic inputs must be proved separately before application.
-/

noncomputable section
open Set Filter Topology

namespace KnotHolonomy.Analysis.FredholmIndexConstancy

variable {𝕜 E F X : Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]
  [TopologicalSpace X]

/-- Operator-norm continuity and genuine Fredholmness make the actual index
locally constant. No local index-equality hypothesis is supplied. -/
theorem index_isLocallyConstant (A : X → E →L[𝕜] F)
    (hA : Continuous A) (hFredholm : ∀ x, (A x).IsFredholm) :
    IsLocallyConstant (fun x => (A x).index) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact hA.continuousAt.tendsto.eventually (hFredholm x).eventually_nhds_index_eq

/-- Any two parameters in a preconnected parameter space have the same
actual Fredholm index. The operator family and Fredholmness remain explicit. -/
theorem index_eq [PreconnectedSpace X] (A : X → E →L[𝕜] F)
    (hA : Continuous A) (hFredholm : ∀ x, (A x).IsFredholm) (x y : X) :
    (A x).index = (A y).index :=
  (index_isLocallyConstant A hA hFredholm).apply_eq_of_preconnectedSpace x y

/-- On a connected nonempty parameter space, one integer is the index of
all the actual operators. This integer is not itself a Floer grading. -/
theorem exists_constant_index [ConnectedSpace X] (A : X → E →L[𝕜] F)
    (hA : Continuous A) (hFredholm : ∀ x, (A x).IsFredholm) :
    ∃ k : ℤ, ∀ x, (A x).index = k := by
  classical
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  exact ⟨(A x₀).index,fun x => index_eq A hA hFredholm x x₀⟩

/-- Restricted actual families need only be continuous and Fredholm on
the selected connected parameter set. -/
theorem index_eq_on (A : X → E →L[𝕜] F) {s : Set X}
    (hs : IsPreconnected s) (hA : ContinuousOn A s)
    (hFredholm : ∀ x ∈ s, (A x).IsFredholm)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (A x).index = (A y).index := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  exact index_eq (fun z : s => A z.val) hA.domRestrict
    (fun z => hFredholm z.val z.property) ⟨x,hx⟩ ⟨y,hy⟩

end KnotHolonomy.Analysis.FredholmIndexConstancy

