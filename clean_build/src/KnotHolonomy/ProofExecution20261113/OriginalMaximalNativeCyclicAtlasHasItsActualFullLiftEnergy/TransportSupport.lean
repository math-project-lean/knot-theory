import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
import KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal BigOperators Classical
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport

local notation "E4" => _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall (the_actual_affine_quartic_mass_uses_its_own_image)
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

theorem actual_quartic_read_of_every_measurable_moment
    (f q : E4 → ℝ) (c : E4) (r : ℝ) (hr : 0 < r)
    (hf : Integrable f (volume : Measure E4)) (hq : Integrable q (volume : Measure E4))
    (hMom : ∀ Q : Set E4, MeasurableSet Q →
      (∫ x in Q, q x) = ∫ x in (fun y : E4 => c + r • y) '' Q, f x) :
    q =ᵐ[(volume : Measure E4)] fun x => r^4 * f (c + r • x) := by
  have hAffine := the_actual_affine_quartic_mass_uses_its_own_image f c r hr hf
  apply Integrable.ae_eq_of_forall_setIntegral_eq q (fun x => r^4 * f (c + r • x)) hq hAffine.1
  intro Q hQ _
  exact (hMom Q hQ).trans (hAffine.2 Q hQ).symm

theorem original_orthogonal_deck_limit_fixes_the_same_basepoint
    (G : E4 ≃ₗᵢ[ℝ] E4) (x₀ : E4) (u v : ℕ → E4)
    (hu : Tendsto u atTop (𝓝 x₀)) (hv : Tendsto v atTop (𝓝 x₀))
    (hEq : ∀ n, v n = G (u n)) : G x₀ = x₀ := by
  have h1 : Tendsto (fun n => G (u n)) atTop (𝓝 (G x₀)) :=
    G.continuous.continuousAt.tendsto.comp hu
  have hfun : (fun n => G (u n)) = v := funext (fun n => (hEq n).symm)
  exact tendsto_nhds_unique h1 (by rwa [hfun])

theorem shrinking_affine_image_is_eventually_in_each_original_ball
    (c : ℕ → E4) (r : ℕ → ℝ) (x₀ : E4) (R d : ℝ)
    (hc : Tendsto c atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 0)) (hd : 0 < d) :
    ∀ᶠ n in atTop,
      (fun x : E4 => c n + r n • x) '' Metric.closedBall (0 : E4) R ⊆ Metric.ball x₀ d := by
  let S := max R 1
  have hS : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  have hDiv : 0 < (d/2)/(S+1) := div_pos (half_pos hd) (by linarith)
  filter_upwards [(Metric.tendsto_nhds.1 hc) (d/2) (half_pos hd),
    (Metric.tendsto_nhds.1 hr) ((d/2)/(S+1)) hDiv] with n hcn hrn
  rintro z ⟨x,hx,rfl⟩
  rw [Metric.mem_ball,dist_eq_norm]
  have hxnorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hdR : ‖r n‖ < (d/2)/(S+1) := by simpa only [dist_eq_norm,sub_zero] using hrn
  have hdC : ‖c n - x₀‖ < d/2 := by simpa only [dist_eq_norm] using hcn
  have hm : ‖r n‖ * ‖x‖ < d/2 :=
    (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ S+1 from
      (hxnorm.trans (le_max_left _ _)).trans (by linarith)) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ (show 0 < S+1 by linarith)).mp hdR)
  rw [show c n + r n • x - x₀ = (c n - x₀) + r n • x by abel]
  exact (norm_add_le _ _).trans_lt (by rw [norm_smul]; linarith)

theorem orthogonal_sheet_quartic_restrictions_are_the_same_native_read
    (G : E4 ≃ₗᵢ[ℝ] E4) (U : Set E4) (e : E4 → ℝ)
    (c : E4) (r R : ℝ) (hr : 0 < r)
    (he : Integrable e (volume : Measure E4))
    (hImage : ∀ P : Set E4, MeasurableSet P → P ⊆ U → G '' P ⊆ U →
      (∫ x in G '' P, e x) = ∫ x in P, e x)
    (hRep : (fun x : E4 => c + r • x) '' Metric.closedBall 0 R ⊆ U)
    (hSheet : (fun x : E4 => G c + r • x) '' Metric.closedBall 0 R ⊆ U) :
    (fun x : E4 => r^4 * e (G c + r • x))
      =ᵐ[(volume : Measure E4).restrict (Metric.closedBall (0 : E4) R)]
        fun x => r^4 * e (c + r • G.symm x) := by
  let μ : Measure E4 := volume
  let B := Metric.closedBall (0 : E4) R
  let ψ := fun x : E4 => c + r • x
  let ψ' := fun x : E4 => G c + r • x
  let q := fun x => r^4 * e (ψ x)
  let q' := fun x => r^4 * e (ψ' x)
  have hq := the_actual_affine_quartic_mass_uses_its_own_image e c r hr he
  have hq' := the_actual_affine_quartic_mass_uses_its_own_image e (G c) r hr he
  have hBall (x : E4) : G.symm x ∈ B ↔ x ∈ B := by
    simp only [B, Metric.mem_closedBall, dist_zero_right, G.symm.norm_map]
  change q' =ᵐ[μ.restrict B] (fun x => q (G.symm x))
  have hqi : Integrable q μ := hq.1
  have hqi' : Integrable q' μ := hq'.1
  apply Integrable.ae_eq_of_forall_setIntegral_eq q' (fun x => q (G.symm x))
    (hqi'.restrict (s := B)) ((G.symm.measurePreserving.integrable_comp_of_integrable hqi).restrict (s := B))
  intro T hT _
  rw [Measure.restrict_restrict hT]
  let P := G.symm '' (T ∩ B)
  have hPM : MeasurableSet P :=
    (G.symm.toMeasurableEquiv.measurableEmbedding.measurableSet_image).2
      (hT.inter Metric.isClosed_closedBall.measurableSet)
  have hPB : P ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hBall x).mpr hx.2
  have hTransport : G '' (ψ '' P) = ψ' '' (T ∩ B) := by
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      exact ⟨z,hz,by simp [ψ,ψ']⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨ψ (G.symm z),⟨G.symm z,⟨z,hz,rfl⟩,rfl⟩,by simp [ψ,ψ']⟩
  calc
    (∫ x in T ∩ B, q' x ∂μ) = ∫ x in ψ' '' (T ∩ B), e x ∂μ :=
      hq'.2 _ (hT.inter Metric.isClosed_closedBall.measurableSet)
    _ = ∫ x in ψ '' P, e x ∂μ := by
      rw [← hTransport]
      exact hImage _ ((affineHomeomorph c r hr.ne').measurableEmbedding.measurableSet_image.mpr hPM)
        ((Set.image_mono hPB).trans hRep)
        (by rw [hTransport]; exact (Set.image_mono Set.inter_subset_right).trans hSheet)
    _ = ∫ x in P, q x ∂μ := (hq.2 P hPM).symm
    _ = ∫ x in T ∩ B, q (G.symm x) ∂μ :=
      G.symm.measurePreserving.setIntegral_image_emb G.symm.toMeasurableEquiv.measurableEmbedding q _

theorem exact_full_cover_fibre_budget
    {N L ν : ℕ} (hν : 0 < ν) (physical : Fin L → Fin N)
    (axis : Fin N → Bool) (roundEnergy : Fin N → ℝ)
    (hCard : ∀ i : Fin N, ((Finset.univ : Finset (Fin L)).filter fun j => physical j = i).card =
      if axis i then 1 else ν) :
    (∑ j : Fin L, roundEnergy (physical j)) =
      (ν : ℝ) * ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i := by
  classical
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  calc
    (∑ j : Fin L, roundEnergy (physical j)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => physical j = i), roundEnergy (physical j) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (fun j _ => Finset.mem_univ (physical j)) (fun j => roundEnergy (physical j))
    _ = ∑ i : Fin N, ((if axis i then 1 else ν : ℕ) : ℝ) * roundEnergy i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hCard i, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases axis i
      · simp
      · simp
        field_simp [hνR]

theorem original_rotated_profile_keeps_its_exact_integral_and_ball_difference
    (G : E4 ≃ₗᵢ[ℝ] E4) (q f : E4 → ℝ) (R : ℝ) :
    (∫ x : E4, f (G.symm x)) = (∫ x : E4, f x) ∧
    (∫ x in Metric.closedBall (0 : E4) R, ‖q (G.symm x) - f (G.symm x)‖) =
      ∫ x in Metric.closedBall (0 : E4) R, ‖q x - f x‖ := by
  let phi := fun x : E4 => ‖q x - f x‖
  let B := Metric.closedBall (0 : E4) R
  have hB : G.symm ⁻¹' B = B := by
    ext x
    simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, G.symm.norm_map]
  have hWhole : (∫ x : E4, f (G.symm x)) = ∫ x : E4, f x := by
    have h := G.symm.measurePreserving.setIntegral_image_emb
      G.symm.toMeasurableEquiv.measurableEmbedding f Set.univ
    simpa only [Set.image_univ_of_surjective G.symm.surjective, setIntegral_univ] using h.symm
  refine ⟨hWhole, ?_⟩
  change (∫ x in B, phi (G.symm x)) = ∫ x in B, phi x
  calc
    (∫ x in B, phi (G.symm x)) = ∫ x in G.symm ⁻¹' B, phi (G.symm x) := by rw [hB]
    _ = ∫ x in B, phi x :=
      G.symm.measurePreserving.setIntegral_preimage_emb G.symm.toMeasurableEquiv.measurableEmbedding phi B

theorem disjoint_native_window_sum_is_below_its_actual_ball
    {L : ℕ} (B : Set E4) (e : E4 → ℝ) (W : Fin L → Set E4)
    (he : Integrable e (volume : Measure E4)) (hp : ∀ x, 0 ≤ e x)
    (hW : ∀ j, MeasurableSet (W j) ∧ W j ⊆ B)
    (hDis : Pairwise fun a b => Disjoint (W a) (W b)) :
    (∑ j : Fin L, ∫ x in W j, e x) ≤ ∫ x in B, e x := by
  rw [← integral_iUnion_fintype (fun j => (hW j).1) hDis (fun _ => he.integrableOn)]
  exact setIntegral_mono_set he.integrableOn (Eventually.of_forall hp)
    (Eventually.of_forall (by intro x hx; obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx; exact (hW j).2 hj))

section
set_option linter.unusedVariables false
def ExpectedB2793MomentToCanonical : Prop :=
  ∀ (f q : E4 → ℝ) (c : E4) (r : ℝ) (hr : 0 < r)
    (hf : Integrable f (volume : Measure E4)) (hq : Integrable q (volume : Measure E4))
    (hMom : ∀ Q : Set E4, MeasurableSet Q →
      (∫ x in Q, q x) = ∫ x in (fun y : E4 => c + r • y) '' Q, f x),
    q =ᵐ[(volume : Measure E4)] fun x => r^4 * f (c + r • x)

def ExpectedB2793RotatedNativeSheet : Prop :=
  ∀ (G : E4 ≃ₗᵢ[ℝ] E4) (U : Set E4) (e : E4 → ℝ)
    (c : E4) (r R : ℝ) (hr : 0 < r)
    (he : Integrable e (volume : Measure E4))
    (hImage : ∀ P : Set E4, MeasurableSet P → P ⊆ U → G '' P ⊆ U →
      (∫ x in G '' P, e x) = ∫ x in P, e x)
    (hRep : (fun x : E4 => c + r • x) '' Metric.closedBall 0 R ⊆ U)
    (hSheet : (fun x : E4 => G c + r • x) '' Metric.closedBall 0 R ⊆ U),
    (fun x : E4 => r^4 * e (G c + r • x))
      =ᵐ[(volume : Measure E4).restrict (Metric.closedBall (0 : E4) R)]
        fun x => r^4 * e (c + r • G.symm x)

def ExpectedB2793ExactFibreMass : Prop :=
  ∀ {N L ν : ℕ} (hν : 0 < ν) (physical : Fin L → Fin N)
    (axis : Fin N → Bool) (roundEnergy : Fin N → ℝ)
    (hCard : ∀ i : Fin N, ((Finset.univ : Finset (Fin L)).filter fun j => physical j = i).card =
      if axis i then 1 else ν),
    (∑ j : Fin L, roundEnergy (physical j)) =
      (ν : ℝ) * ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i

end

theorem checked_actual_quartic_read_of_every_measurable_moment : ExpectedB2793MomentToCanonical := actual_quartic_read_of_every_measurable_moment
theorem checked_orthogonal_sheet_quartic_restrictions_are_the_same_native_read : ExpectedB2793RotatedNativeSheet := orthogonal_sheet_quartic_restrictions_are_the_same_native_read
theorem checked_exact_full_cover_fibre_budget : ExpectedB2793ExactFibreMass := exact_full_cover_fibre_budget

end KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
