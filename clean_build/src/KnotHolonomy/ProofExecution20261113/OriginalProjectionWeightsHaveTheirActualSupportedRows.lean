import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter
open scoped _root_.Topology ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectionWeightsHaveTheirActualSupportedRows

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (SupportedCutoffs actualWeight)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)

def ExpectedActualProjectionWeightsHaveTheirSameSupportedOrderedRows : Prop :=
  ∀ (I : Type u) [Fintype I] (U : I → Set E4) (η : I → E4 → ℝ) (K : Set E4),
    let Ω := {x : E4 | ∃ i, 0 < η i x}
    SupportedCutoffs U η → (∀ i, ContDiff ℝ ∞ (η i)) → IsCompact K → K ⊆ Ω →
    ∃ (χ : E4 → ℝ) (N : Set E4) (w : I → E4 → ℝ),
      IsOpen N ∧ K ⊆ N ∧ N ⊆ Ω ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧ (∀ x ∈ N, χ x = 1) ∧
      (∀ i x, w i x = χ x * actualWeight η i x) ∧
      (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ω ∩ U i) ∧
      (∀ i k, tsupport (D (w i) k) ⊆ tsupport (w i)) ∧
      (∀ i l k, tsupport (D (D (w i) k) l) ⊆ tsupport (w i)) ∧
      (∀ x ∈ N, ∑ i, (w i x)^2 = 1) ∧
      ∀ i x, x ∈ N →
        w i x = actualWeight η i x ∧
        (∀ k, D (w i) k x = D (actualWeight η i) k x) ∧
        ∀ l k, D (D (w i) k) l x = D (D (actualWeight η i) k) l x

open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_cutoffs_normalize_on_their_same_cover)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

theorem the_same_actual_projection_weights_have_their_supported_ordered_rows :
    ExpectedActualProjectionWeightsHaveTheirSameSupportedOrderedRows.{u} := by
  intro I _ U η K Ω hη hSmooth hK hKΩ
  have hΩ : IsOpen Ω := by
    have hUnion : Ω = ⋃ i, {x : E4 | 0 < η i x} := by
      ext x
      simp [Ω]
    rw [hUnion]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (hSmooth i).continuous
  have hCover : ∀ x ∈ Ω, ∃ i, 0 < η i x := fun _ hx => hx
  obtain ⟨_, _, _, hUnit, hWeightSupport, hWeightSmooth⟩ :=
    the_actual_finite_cutoffs_normalize_on_their_same_cover I U Ω η hη hCover
  obtain ⟨χ, N, hN, hKN, hNΩ, hχ, hχCompact, hχSupport, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K Ω hK hΩ hKΩ
  let w (i : I) (x : E4) := χ x * actualWeight η i x
  have hSmoothW (i : I) : ContDiff ℝ ∞ (w i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.mul ((hWeightSmooth hSmooth i x hx).contDiffAt (hΩ.mem_nhds hx))
    · have hxχ : x ∉ tsupport χ := fun hxχ => hx (hχSupport hxχ)
      have hZero : w i =ᶠ[𝓝 x] (fun _ : E4 => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ] with y hy
        have hχZero : χ y = 0 := by
          by_contra hχNonzero
          exact hy (subset_tsupport χ hχNonzero)
        simp [w, hχZero]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  have hSupportW (i : I) : tsupport (w i) ⊆ Ω ∩ U i :=
    fun _ hx => ⟨hχSupport (tsupport_mul_subset_left hx),
      hWeightSupport i (tsupport_mul_subset_right hx)⟩
  have hCompactW (i : I) : HasCompactSupport (w i) :=
    hχCompact.mul_right
  have hDerivativeSupport (f : E4 → ℝ) (k : Fin 4) : tsupport (D f k) ⊆ tsupport f :=
    tsupport_fderiv_apply_subset ℝ _
  have hValue (i : I) : EqOn (w i) (actualWeight η i) N := by
    intro x hx
    simp [w, hOne x hx]
  refine ⟨χ, N, w, hN, hKN, hNΩ, hχ, hχCompact, hχSupport, hOne, fun _ _ => rfl,
    fun i => ⟨hSmoothW i, hCompactW i, hSupportW i⟩,
    fun i k => hDerivativeSupport (w i) k,
    fun i l k => (hDerivativeSupport (D (w i) k) l).trans (hDerivativeSupport (w i) k),
    ?_, ?_⟩
  · intro x hx
    calc
      ∑ i, (w i x)^2 = ∑ i, (actualWeight η i x)^2 :=
        Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t^2) (hValue i hx)
      _ = 1 := hUnit x (hNΩ hx)
  · intro i x hx
    have hGerm : w i =ᶠ[𝓝 x] actualWeight η i := by
      filter_upwards [hN.mem_nhds hx] with y hy
      exact hValue i hy
    refine ⟨hValue i hx, fun k => ?_, fun l k => ?_⟩
    · exact DFunLike.congr_fun (hGerm.fderiv_eq (𝕜 := ℝ)) _
    · have hDerivativeGerm : D (w i) k =ᶠ[𝓝 x] D (actualWeight η i) k :=
        (hGerm.fderiv (𝕜 := ℝ)).mono fun _ hy => DFunLike.congr_fun hy _
      exact DFunLike.congr_fun (hDerivativeGerm.fderiv_eq (𝕜 := ℝ)) _


end KnotHolonomy.ProofExecution20261113.OriginalProjectionWeightsHaveTheirActualSupportedRows
