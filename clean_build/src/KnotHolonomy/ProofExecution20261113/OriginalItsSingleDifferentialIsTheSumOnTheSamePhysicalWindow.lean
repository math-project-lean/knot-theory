import KnotHolonomy.ProofExecution20261113.OriginalOneLocalDeckSumGivesASmoothCompactPhysicalTest

noncomputable section

open Set Filter Function
open scoped Classical Topology BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalItsSingleDifferentialIsTheSumOnTheSamePhysicalWindow

open KnotHolonomy.ProofExecution20261113.OriginalOneLocalDeckSumGivesASmoothCompactPhysicalTest

-- The chart identity is needed only when both points lie in V.
private theorem translated_chart_derivative
    {Γ : Type} (κ : Γ → E → E) (χ : E → F) (V : Set E)
    (hV : IsOpen V)
    (hfib : ∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y)
    (δ : Γ) (x : E) (hx : x ∈ V) (hy : κ δ x ∈ V)
    (hd : DifferentiableAt ℝ (κ δ) x)
    (hc : DifferentiableAt ℝ χ x) (hc' : DifferentiableAt ℝ χ (κ δ x)) :
    (fderiv ℝ χ (κ δ x)).comp (fderiv ℝ (κ δ) x) = fderiv ℝ χ x := by
  have hin : ∀ᶠ z in 𝓝 x, κ δ z ∈ V :=
    hd.continuousAt.preimage_mem_nhds (hV.mem_nhds hy)
  have heq : χ ∘ κ δ =ᶠ[𝓝 x] χ := by
    filter_upwards [hV.mem_nhds hx, hin] with z hz hδ
    exact ((hfib z hz (κ δ z) hδ).mpr ⟨δ, rfl⟩).symm
  exact (hc'.hasFDerivAt.comp x hd.hasFDerivAt).unique
    (hc.hasFDerivAt.congr_of_eventuallyEq heq)

private theorem translated_test_derivative
    {Γ : Type} (κ : Γ → E → E) (χ : E → F) (V K : Set E)
    (v : E → Q) (L : E → F →L[ℝ] Q)
    (hV : IsOpen V) (hKV : K ⊆ V) (hs : tsupport v ⊆ K)
    (hfib : ∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y)
    (hc : ∀ x ∈ V, DifferentiableAt ℝ χ x)
    (hzero : ∀ x ∉ K, L x = 0)
    (hdv : ∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x)
    (x : E) (hx : x ∈ V) (δ : Γ) (hd : DifferentiableAt ℝ (κ δ) x) :
    HasFDerivAt (fun z => v (κ δ z)) ((L (κ δ x)).comp (fderiv ℝ χ x)) x := by
  by_cases hy : κ δ x ∈ K
  · have hyV := hKV hy
    have hchain := translated_chart_derivative κ χ V hV hfib δ x hx hyV
      hd (hc x hx) (hc (κ δ x) hyV)
    have hcomp := (hdv (κ δ x) hyV).comp x hd.hasFDerivAt
    change HasFDerivAt (v ∘ κ δ)
      ((L (κ δ x)).comp ((fderiv ℝ χ (κ δ x)).comp (fderiv ℝ (κ δ) x))) x at hcomp
    rw [hchain] at hcomp
    exact hcomp
  · have ht : κ δ x ∉ tsupport v := fun h => hy (hs h)
    have heq : (fun z => v (κ δ z)) =ᶠ[𝓝 x] (0 : E → Q) :=
      (notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto hd.continuousAt
    rw [hzero (κ δ x) hy, ContinuousLinearMap.zero_comp]
    have hz : HasFDerivAt (0 : E → Q) (0 : E →L[ℝ] Q) x := hasFDerivAt_zero x
    exact hz.congr_of_eventuallyEq heq

private theorem cancel_chart_differential
    (χ : E → F) (x : E) (D : E ≃L[ℝ] F)
    (hD : HasFDerivAt χ (D : E →L[ℝ] F) x)
    (A B : F →L[ℝ] Q)
    (heq : A.comp (fderiv ℝ χ x) = B.comp (fderiv ℝ χ x)) :
    A = B := by
  rw [hD.fderiv] at heq
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := D.surjective w
  exact congrArg (fun T : E →L[ℝ] Q => T z) heq

theorem its_single_differential_is_the_sum_on_the_same_physical_window :
    ∀ (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (χ : E → F) (V K : Set E) (v : E → Q),
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) := by
  intro Γ _ _ κ χ V K v hV hK hKV hs hv hκ hmul hfib hchart L hzero hdv
  obtain ⟨U, hU, hsU, hu⟩ :=
    one_local_deck_sum_gives_a_smooth_compact_physical_test
      Γ κ χ V K v hV hK hKV hs hv hκ hmul hfib hchart
  refine ⟨U, hU, hsU, hu, ?_⟩
  intro x hx
  have hc : ∀ z ∈ V, DifferentiableAt ℝ χ z :=
    fun z hz => (hchart z hz).1.differentiableAt_one
  have hsum : HasFDerivAt (fun z => ∑ δ, v (κ δ z))
      ((∑ δ, L (κ δ x)).comp (fderiv ℝ χ x)) x := by
    rw [ContinuousLinearMap.finsetSum_comp]
    refine HasFDerivAt.fun_sum (A := fun δ z => v (κ δ z))
      (A' := fun δ => (L (κ δ x)).comp (fderiv ℝ χ x)) ?_
    intro δ _
    exact translated_test_derivative κ χ V K v L hV hKV hs hfib hc hzero hdv
      x hx δ (hκ δ).contDiffAt.differentiableAt_one
  have heq : U ∘ χ =ᶠ[𝓝 x] (fun z => ∑ δ, v (κ δ z)) := by
    filter_upwards [hV.mem_nhds hx] with z hz
    exact hu z hz
  obtain ⟨D, hD⟩ := (hchart x hx).2
  have hu' : DifferentiableAt ℝ U (χ x) := hU.contDiffAt.differentiableAt_one
  exact cancel_chart_differential χ x D hD _ _
    ((hu'.hasFDerivAt.comp x (hc x hx).hasFDerivAt).unique
      (hsum.congr_of_eventuallyEq heq))

private theorem checkedExpected :
  ∀ (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (χ : E → F) (V K : Set E) (v : E → Q),
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) := its_single_differential_is_the_sum_on_the_same_physical_window

end KnotHolonomy.ProofExecution20261113.OriginalItsSingleDifferentialIsTheSumOnTheSamePhysicalWindow
