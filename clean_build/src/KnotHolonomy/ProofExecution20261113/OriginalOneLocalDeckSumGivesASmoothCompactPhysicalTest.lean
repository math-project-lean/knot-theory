import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Support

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalDeckSumGivesASmoothCompactPhysicalTest

-- No invariance of V or K is assumed. Reindex the entire finite sum
-- even when only one of the translates meets K.
private theorem sum_on_translate
    {Γ : Type} [Fintype Γ] [Group Γ] (κ : Γ → E → E)
    (hmul : ∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x)
    (v : E → Q) (γ : Γ) (x : E) :
    (∑ δ, v (κ δ (κ γ x))) = ∑ δ, v (κ δ x) := by
  refine Fintype.sum_equiv (Equiv.mulRight γ)
    (fun δ => v (κ δ (κ γ x))) (fun δ => v (κ δ x)) ?_
  intro δ
  exact congrArg v (hmul δ γ x)

private theorem factors_on_window
    {Γ : Type} [Fintype Γ] [Group Γ] (κ : Γ → E → E)
    (χ : E → F) (V : Set E) (v : E → Q)
    (hmul : ∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x)
    (hfib : ∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) :
    FactorsThrough (V.domRestrict (fun x => ∑ δ, v (κ δ x))) (V.domRestrict χ) := by
  intro x y hxy
  change χ x.val = χ y.val at hxy
  obtain ⟨γ, hγ⟩ := (hfib x.val x.property y.val y.property).mp hxy
  change (∑ δ, v (κ δ x.val)) = ∑ δ, v (κ δ y.val)
  rw [← hγ]
  exact (sum_on_translate κ hmul v γ x.val).symm

-- For a representative in V, every translate meeting K has the same
-- image. The reverse implication of the fibre description suffices here.
private theorem sum_zero_off_compact_image
    {Γ : Type} [Fintype Γ] (κ : Γ → E → E)
    (χ : E → F) (V K : Set E) (v : E → Q)
    (hKV : K ⊆ V) (hs : tsupport v ⊆ K)
    (hfib : ∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y)
    (x : E) (hx : x ∈ V) (hout : χ x ∉ χ '' K) :
    (∑ δ, v (κ δ x)) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro δ _
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have hKδ : κ δ x ∈ K := hs ht
  have heq : χ x = χ (κ δ x) :=
    (hfib x hx (κ δ x) (hKV hKδ)).mpr ⟨δ, rfl⟩
  exact hout ⟨κ δ x, hKδ, heq.symm⟩

-- Close the support only after extending by zero. Compactness is
-- needed for the image of K, with no closedness requirement on χ '' V.
private theorem restricted_extension_support
    (χ : E → F) (V K : Set E) (S : E → Q)
    (hK : IsCompact K) (hc : ContinuousOn χ K)
    (hfac : FactorsThrough (V.domRestrict S) (V.domRestrict χ))
    (hz : ∀ x ∈ V, χ x ∉ χ '' K → S x = 0) :
    tsupport (Function.extend (V.domRestrict χ) (V.domRestrict S) (0 : F → Q)) ⊆
      χ '' K := by
  apply closure_minimal _ (hK.image_of_continuousOn hc).isClosed
  intro y hy
  change Function.extend (V.domRestrict χ) (V.domRestrict S) (0 : F → Q) y ≠ 0 at hy
  by_contra hout
  apply hy
  by_cases hex : ∃ z : V, V.domRestrict χ z = y
  · obtain ⟨z, rfl⟩ := hex
    rw [hfac.extend_apply]
    exact hz z.val z.property hout
  · exact Function.extend_apply' (V.domRestrict S) (0 : F → Q) y hex

-- A local section at this single representative can be shrunk into V.
-- Its differentiability is used only to transfer C¹ regularity.
private theorem smooth_section_in_window
    (χ : E → F) (V : Set E) (hV : IsOpen V)
    (x : E) (hx : x ∈ V) (hc : ContDiffAt ℝ 1 χ x)
    (D : E ≃L[ℝ] F) (hd : HasFDerivAt χ (D : E →L[ℝ] F) x) :
    ∃ σ : F → E, ContDiffAt ℝ 1 σ (χ x) ∧
      ∀ᶠ y in 𝓝 (χ x), σ y ∈ V ∧ χ (σ y) = y := by
  let σ : F → E := hc.localInverse hd one_ne_zero
  have hσ : ContDiffAt ℝ 1 σ (χ x) := hc.to_localInverse hd one_ne_zero
  have he : σ (χ x) = x := hc.localInverse_apply_image hd one_ne_zero
  have hin : σ (χ x) ∈ V := he.symm ▸ hx
  have hmem : ∀ᶠ y in 𝓝 (χ x), σ y ∈ V :=
    hσ.continuousAt.preimage_mem_nhds (hV.mem_nhds hin)
  have hr : ∀ᶠ y in 𝓝 (χ x), χ (σ y) = y :=
    (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
  exact ⟨σ, hσ, hmem.and hr⟩

private theorem smooth_descended_at_image
    (χ : E → F) (V : Set E) (S : E → Q) (U : F → Q)
    (hV : IsOpen V) (hS : ContDiff ℝ 1 S)
    (hu : ∀ x ∈ V, U (χ x) = S x)
    (x : E) (hx : x ∈ V) (hc : ContDiffAt ℝ 1 χ x)
    (D : E ≃L[ℝ] F) (hd : HasFDerivAt χ (D : E →L[ℝ] F) x) :
    ContDiffAt ℝ 1 U (χ x) := by
  obtain ⟨σ, hσ, hlocal⟩ := smooth_section_in_window χ V hV x hx hc D hd
  have heq : U =ᶠ[𝓝 (χ x)] S ∘ σ := by
    filter_upwards [hlocal] with y hy
    calc
      U y = U (χ (σ y)) := congrArg U hy.2.symm
      _ = S (σ y) := hu (σ y) hy.1
  have hcomp : ContDiffAt ℝ 1 (S ∘ σ) (χ x) :=
    (hS.contDiffAt (x := σ (χ x))).comp (χ x) hσ
  exact hcomp.congr_of_eventuallyEq heq

private theorem smooth_descended_globally
    (χ : E → F) (V K : Set E) (S : E → Q) (U : F → Q)
    (hV : IsOpen V) (hKV : K ⊆ V) (hS : ContDiff ℝ 1 S)
    (hs : tsupport U ⊆ χ '' K) (hu : ∀ x ∈ V, U (χ x) = S x)
    (hchart : ∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) :
    ContDiff ℝ 1 U := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ χ '' V
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hc, D, hd⟩ := hchart x hx
    exact smooth_descended_at_image χ V S U hV hS hu x hx hc D hd
  · have hout : y ∉ tsupport U := by
      intro ht
      exact hy (Set.image_mono hKV (hs ht))
    have heq : U =ᶠ[𝓝 y] (0 : F → Q) :=
      notMem_tsupport_iff_eventuallyEq.mp hout
    have hz : ContDiffAt ℝ 1 (fun _ : F => (0 : Q)) y := contDiffAt_const
    exact hz.congr_of_eventuallyEq heq

theorem one_local_deck_sum_gives_a_smooth_compact_physical_test :
    ∀ (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (χ : E → F) (V K : Set E) (v : E → Q),
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) := by
  intro Γ _ _ κ χ V K v hV hK hKV hs hv hκ hmul hfib hchart
  let S : E → Q := fun x => ∑ δ, v (κ δ x)
  let U : F → Q := Function.extend (V.domRestrict χ) (V.domRestrict S) 0
  have hfac : FactorsThrough (V.domRestrict S) (V.domRestrict χ) :=
    factors_on_window κ χ V v hmul hfib
  have hu : ∀ x ∈ V, U (χ x) = S x := by
    intro x hx
    exact hfac.extend_apply (0 : F → Q) ⟨x, hx⟩
  have hc : ContinuousOn χ K := by
    intro x hx
    exact (hchart x (hKV hx)).1.continuousAt.continuousWithinAt
  have hz : ∀ x ∈ V, χ x ∉ χ '' K → S x = 0 :=
    sum_zero_off_compact_image κ χ V K v hKV hs hfib
  have hsupport : tsupport U ⊆ χ '' K :=
    restricted_extension_support χ V K S hK hc hfac hz
  have hS : ContDiff ℝ 1 S :=
    ContDiff.sum (s := Finset.univ) (f := fun δ x => v (κ δ x))
      fun δ _ => hv.comp (hκ δ)
  exact ⟨U, smooth_descended_globally χ V K S U hV hKV hS hsupport hu hchart,
    hsupport, hu⟩

private theorem checkedExpected :
  ∀ (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (χ : E → F) (V K : Set E) (v : E → Q),
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) := one_local_deck_sum_gives_a_smooth_compact_physical_test

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalDeckSumGivesASmoothCompactPhysicalTest
