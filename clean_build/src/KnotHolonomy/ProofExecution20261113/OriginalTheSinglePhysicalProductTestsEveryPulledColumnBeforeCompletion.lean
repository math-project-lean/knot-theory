import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter Set
open scoped _root_.Topology InnerProductSpace Classical

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalProductTestsEveryPulledColumnBeforeCompletion

open private metric from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

private theorem compact_pairing
    (V : Set E₄) (hV : IsOpen V) (w v : E₄ → ℍᵣ)
    (hw : ∀ z ∈ V, ContDiffAt ℝ 1 w z)
    (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ V) :
    let f := fun z => ⟪w z, v z⟫_ℝ
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport v := by
  intro f
  have hfV : ContDiffOn ℝ 1 f V := by
    intro z hz
    exact ((hw z hz).inner ℝ (hv.contDiffAt (x := z))).contDiffWithinAt
  have hsub : tsupport f ⊆ tsupport v := by
    apply closure_mono
    intro x hx hzero
    apply hx
    change ⟪w x, v x⟫_ℝ = 0
    rw [hzero, inner_zero_right]
  have hcompact : IsCompact (tsupport v) := hk
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    hcompact.of_isClosed_subset (isClosed_tsupport f) hsub, hsub⟩
  intro z
  by_cases hz : z ∈ tsupport v
  · exact hfV.contDiffAt (hV.mem_nhds (hs hz))
  have heq : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from fun h => hy (hsub h))
  exact contDiffAt_const.congr_of_eventuallyEq heq

private theorem pairing_differential
    (χ : E₄ → F₃) (U : F₃ → ℍᵣ) (v : E₄ → ℍᵣ)
    (z : E₄) (L : F₃ →L[ℝ] ℍᵣ)
    (hχ : ContDiffAt ℝ 1 χ z) (hU : ContDiffAt ℝ 1 U (χ z))
    (hv : HasFDerivAt v (L.comp (fderiv ℝ χ z)) z) (e : E₄) :
    fderiv ℝ (fun y => ⟪U (χ y), v y⟫_ℝ) z e =
      ⟪fderiv ℝ U (χ z) (fderiv ℝ χ z e), v z⟫_ℝ +
      ⟪U (χ z), L (fderiv ℝ χ z e)⟫_ℝ := by
  have hcomp := (hU.differentiableAt (by simp)).hasFDerivAt.comp z
    (hχ.differentiableAt (by simp)).hasFDerivAt
  refine (fderiv_inner_apply ℝ hcomp.differentiableAt hv.differentiableAt e).trans ?_
  rw [hv.fderiv, hcomp.fderiv]
  exact add_comm _ _

private theorem pairing_column
    (q r : ℍᵣ) (G L : F₃ →L[ℝ] ℍᵣ)
    (m : Fin 4 → ℝ) (D : Fin 4 → F₃)
    (B A : Fin 4 → ℍᵣ) (R : ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (hBA : ∀ k, (B k).re = 0 ∧ (A k).re = 0) :
    ⟪G (∑ k, m k • D k), r⟫_ℝ + ⟪q, L (∑ k, m k • D k)⟫_ℝ =
      ⟪∑ k, m k • R (G (D k) + B k * q - q * A k), R r⟫_ℝ +
      ⟪R q, ∑ k, m k • R (L (D k) + B k * r - r * A k)⟫_ℝ := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, R.inner_map_map]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← mul_add, ← mul_add]
  exact congrArg (fun x => m k * x)
    (metric (B k) (A k) (hBA k).1 (hBA k).2 q r (G (D k)) (L (D k))).symm

theorem the_single_physical_product_tests_every_pulled_column_before_completion :
  ∀ (V : Set E₄) (χ : E₄ → F₃) (U : F₃ → ℍᵣ) (v : E₄ → ℍᵣ)
    (L : E₄ → F₃ →L[ℝ] ℍᵣ) (D : Fin 4 → E₄ → F₃)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) (B A : Fin 4 → E₄ → ℍᵣ)
    (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ),
    IsOpen V → (∀ z ∈ V, ContDiffAt ℝ 1 χ z) →
    (∀ z ∈ V, ContDiffAt ℝ 1 U (χ z)) →
    ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ V →
    (∀ z ∈ V, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    (∀ z ∈ V, ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D k z) →
    let f := fun z => ⟪U (χ z), v z⟫_ℝ
    let Z := fun k z => fderiv ℝ U (χ z) (D k z) + B k z * U (χ z) - U (χ z) * A k z
    let W := fun k z => L z (D k z) + B k z * v z - v z * A k z
    let T := fun (q : Fin 4 → E₄ → ℍᵣ) (i : Fin 4) (z : E₄) =>
      ∑ k, M k i z • R z (q k z)
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport v ∧
    ∀ z ∈ V, (∀ k, (B k z).re = 0 ∧ (A k z).re = 0) →
      ∀ i, fderiv ℝ f z (e i) =
        ⟪T Z i z, R z (v z)⟫_ℝ + ⟪R z (U (χ z)), T W i z⟫_ℝ := by
  intro V χ U v L D M B A R hV hχ hU hv hk hs hd e he f Z W T
  obtain ⟨hf, hfk, hfs⟩ := compact_pairing V hV (U ∘ χ) v
    (fun z hz => (hU z hz).comp z (hχ z hz)) hv hk hs
  refine ⟨hf, hfk, hfs, ?_⟩
  intro z hz hBA i
  refine (pairing_differential χ U v z (L z) (hχ z hz) (hU z hz) (hd z hz) (e i)).trans ?_
  rw [he z hz i]
  exact pairing_column (U (χ z)) (v z) (fderiv ℝ U (χ z)) (L z)
    (fun k => M k i z) (fun k => D k z) (fun k => B k z) (fun k => A k z) (R z) hBA

private theorem checkedExpected :
  ∀ (V : Set E₄) (χ : E₄ → F₃) (U : F₃ → ℍᵣ) (v : E₄ → ℍᵣ)
    (L : E₄ → F₃ →L[ℝ] ℍᵣ) (D : Fin 4 → E₄ → F₃)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) (B A : Fin 4 → E₄ → ℍᵣ)
    (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ),
    IsOpen V → (∀ z ∈ V, ContDiffAt ℝ 1 χ z) →
    (∀ z ∈ V, ContDiffAt ℝ 1 U (χ z)) →
    ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ V →
    (∀ z ∈ V, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    (∀ z ∈ V, ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D k z) →
    let f := fun z => ⟪U (χ z), v z⟫_ℝ
    let Z := fun k z => fderiv ℝ U (χ z) (D k z) + B k z * U (χ z) - U (χ z) * A k z
    let W := fun k z => L z (D k z) + B k z * v z - v z * A k z
    let T := fun (q : Fin 4 → E₄ → ℍᵣ) (i : Fin 4) (z : E₄) =>
      ∑ k, M k i z • R z (q k z)
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport v ∧
    ∀ z ∈ V, (∀ k, (B k z).re = 0 ∧ (A k z).re = 0) →
      ∀ i, fderiv ℝ f z (e i) =
        ⟪T Z i z, R z (v z)⟫_ℝ + ⟪R z (U (χ z)), T W i z⟫_ℝ := the_single_physical_product_tests_every_pulled_column_before_completion

end KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalProductTestsEveryPulledColumnBeforeCompletion
