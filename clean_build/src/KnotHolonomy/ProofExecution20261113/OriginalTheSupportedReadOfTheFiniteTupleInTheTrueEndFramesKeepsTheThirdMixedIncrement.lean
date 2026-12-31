import KnotHolonomy.ProofExecution20261113.OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement
import KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
import KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxHeartbeats 46000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113
open private smooth_on_compact_convex from KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
open private translated_domain translated_derivative exact_rectangle from KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 460000000
set_option maxRecDepth 106000
set_option synthInstance.maxHeartbeats 3700000
open OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement
open private tuple_values tuple_derivatives cutoff_smooth from KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
open private increment_deriv from KnotHolonomy.ProofExecution20261113.OriginalUniformTranslationsOfTheMixedIncrementsRecoverTheStrongLipschitzDifferenceOnEveryInnerBall
set_option maxHeartbeats 610000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 5350000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSupportedReadOfTheFiniteTupleInTheTrueEndFramesKeepsTheThirdMixedIncrement

section

variable {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem smooth_graph_derivative {Ω : Set E} (ho : IsOpen Ω)
    {Q : E × V → H} (hQ : ContDiffOn ℝ ∞ Q (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : E × (V × (E →L[ℝ] V)) =>
      (fderiv ℝ Q (z.1,z.2.1)).comp ((ContinuousLinearMap.id ℝ E).prod z.2.2))
      (Ω ×ˢ Set.univ) := by
  let S := Ω ×ˢ (Set.univ : Set (V × (E →L[ℝ] V)))
  have hp : ContDiffOn ℝ ∞ (fun z : E × (V × (E →L[ℝ] V)) => (z.1,z.2.1)) S :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  have ha : ContDiffOn ℝ ∞ (fun z : E × (V × (E →L[ℝ] V)) => z.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ Q) (Ω ×ˢ Set.univ) :=
    hQ.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp)
  have hm : MapsTo (fun z : E × (V × (E →L[ℝ] V)) => (z.1,z.2.1)) S
      (Ω ×ˢ Set.univ) := fun _ hz => ⟨hz.1, Set.mem_univ _⟩
  have hb : ContDiffOn ℝ ∞ (fun z : E × (V × (E →L[ℝ] V)) =>
      (ContinuousLinearMap.id ℝ E).prod z.2.2) S := by
    have h₁ : ContDiffOn ℝ ∞ (fun _ => ContinuousLinearMap.inl ℝ E V) S :=
      contDiffOn_const
    have h₂ : ContDiffOn ℝ ∞ (fun _ => ContinuousLinearMap.inr ℝ E V) S :=
      contDiffOn_const
    have he : (fun z : E × (V × (E →L[ℝ] V)) =>
        (ContinuousLinearMap.id ℝ E).prod z.2.2) =
        (fun z => ContinuousLinearMap.inl ℝ E V +
          (ContinuousLinearMap.inr ℝ E V).comp z.2.2) := by
      funext z
      apply ContinuousLinearMap.ext
      intro t
      change (t, z.2.2 t) = (t + 0, 0 + z.2.2 t)
      rw [add_zero, zero_add]
    rw [he]
    exact h₁.add (h₂.clm_comp ha)
  exact (hd.comp hp hm).clm_comp hb

private theorem value_rectangle {K : Set E} (hc : Convex ℝ K)
    {L : ℝ} (hL : 0 ≤ L) {u : E → V}
    (hd : ∀ z ∈ K, HasFDerivAt u (fderiv ℝ u z) z)
    (hi : ∀ z ∈ K, ∀ t ∈ K,
      ‖fderiv ℝ u z - fderiv ℝ u t‖ ≤ L * dist z t ^ (1 : ℝ))
    {x y v : E} (hx : x ∈ K) (hy : y ∈ K) (hv : ‖v‖ ≤ 1)
    (hxv : x + v ∈ K) (hyv : y + v ∈ K) :
    ‖(u (x+v) - u x) - (u (y+v) - u y)‖ ≤ L * (dist x y * ‖v‖ ^ (1/4 : ℝ)) := by
  have he : y + (x-y) = x := by abel
  have hr := exact_rectangle (h := v) (k := x-y) hc hd hi hy hyv
    (by rwa [he]) (by rwa [he])
  rw [he, Real.rpow_one, ← dist_eq_norm x y, mul_comm ‖v‖] at hr
  have hp := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg v) hv
    (show (0 : ℝ) ≤ 1/4 by norm_num) (show (1/4 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at hp
  exact hr.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp dist_nonneg) hL)

-- Only the shift variable tends to zero. The four base points can sit
-- on the boundary of K, but each is an interior point of D.
private theorem derivative_rectangle {K D : Set E} (hs : K ⊆ interior D)
    {L : ℝ} (hL : 0 ≤ L) {u : E → V}
    (hd : ∀ z ∈ K, HasFDerivAt u (fderiv ℝ u z) z)
    {x y v : E} (hx : x ∈ K) (hy : y ∈ K)
    (hxv : x + v ∈ K) (hyv : y + v ∈ K)
    (ht : ∀ t : E, x+t ∈ D → y+t ∈ D → x+v+t ∈ D → y+v+t ∈ D →
      ‖((u (x+v+t) - u (x+v)) - (u (y+v+t) - u (y+v))) -
        ((u (x+t) - u x) - (u (y+t) - u y))‖ ≤
          L * (‖t‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))) :
    ‖(fderiv ℝ u (x+v) - fderiv ℝ u x) - (fderiv ℝ u (y+v) - fderiv ℝ u y)‖ ≤
      L * (dist x y * ‖v‖ ^ (1/4 : ℝ)) := by
  have near (z : E) (hz : z ∈ K) : ∀ᶠ t in 𝓝 (0 : E), z + t ∈ D := by
    have hc : ContinuousAt (fun t => z + t) (0 : E) :=
      continuousAt_const.add continuousAt_id
    have hn : D ∈ 𝓝 (z + 0) := by
      rw [add_zero]
      exact mem_interior_iff_mem_nhds.mp (hs hz)
    exact hc.tendsto hn
  have dh := ((increment_deriv (hd _ hxv).differentiableAt).sub
    (increment_deriv (hd _ hyv).differentiableAt)).sub
    ((increment_deriv (hd _ hx).differentiableAt).sub
      (increment_deriv (hd _ hy).differentiableAt))
  rw [sub_sub_sub_comm]
  apply dh.le_of_lip' (by positivity)
  filter_upwards [near _ hx, near _ hy, near _ hxv, near _ hyv] with t h₁ h₂ h₃ h₄
  simp only [Pi.sub_apply, add_zero, sub_self, sub_zero]
  refine (ht t h₁ h₂ h₃ h₄).trans_eq ?_
  ring

end

theorem the_actual_smooth_read_of_the_tuple_with_the_original_cutoff_keeps_the_translated_increment_at_every_point :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (m : ℕ) (ζ : E → ℝ) (P : E × (Fin m → F) → H),
    ContDiffOn ℝ ∞ ζ Ω → ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ D : Set E, K ⊆ interior D →
    let diff₀ := fun (f : E → F) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third₀ := fun (C : ℝ) (f : E → F) =>
      ∀ x ∈ D, ∀ y ∈ D, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ D → y+h ∈ D → x+v ∈ D → y+v ∈ D →
        x+v+h ∈ D → y+v+h ∈ D →
        ‖diff₀ f (x+v) (y+v) h - diff₀ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let diff := fun (f : E → H) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → H) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∀ h : Fin m → E → F,
      (∀ j, (∀ x ∈ K, ‖h j x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖h j x - h j y‖ ≤ L * dist x y) ∧
        (∀ x ∈ K, HasFDerivAt (h j) (fderiv ℝ (h j) x) x ∧ ‖fderiv ℝ (h j) x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ (h j) x - fderiv ℝ (h j) y‖ ≤ L * dist x y) ∧
        third₀ L (h j)) →
      ∀ Y : E → H,
        (∀ x ∈ K, ζ x = 0 → Y x = 0) →
        (∀ x ∈ K, ζ x ≠ 0 → Y x = ζ x • P (x, fun j => h j x)) →
        third C Y := by
  intro E F H _ _ _ _ _ _ _ _ Ω K ho hk hc hs m ζ P hz hP L hL
  let Q : E × (Fin m → F) → H := fun z => ζ z.1 • P z
  have hQ : ContDiffOn ℝ ∞ Q (Ω ×ˢ Set.univ) := cutoff_smooth hz hP
  let R := fun z : E × ((Fin m → F) × (E →L[ℝ] (Fin m → F))) =>
    (fderiv ℝ Q (z.1,z.2.1)).comp ((ContinuousLinearMap.id ℝ E).prod z.2.2)
  obtain ⟨C, hC, hread⟩ :=
    a_smooth_read_of_values_with_bounded_rectangles_as_the_true_derivative_gives_uniform_translated_increments
      Ω K ho hk hc hs R (smooth_graph_derivative ho hQ) L hL
  refine ⟨C, hC, ?_⟩
  intro D hD diff₀ third₀ diff third h hh Y hzero hne
  let u : E → Fin m → F := fun x j => h j x
  obtain ⟨hu, hui⟩ := tuple_values (K := K) (p := 1) hL h (fun j => (hh j).1)
    (fun j x hx y hy => by
      rw [Real.rpow_one]
      exact (hh j).2.1 x hx y hy)
  obtain ⟨hdu, hdi⟩ := tuple_derivatives (K := K) (p := 1) hL h (fun j => (hh j).2.2.1)
    (fun j x hx y hy => by
      rw [Real.rpow_one]
      exact (hh j).2.2.2.1 x hx y hy)
  have hd : ∀ z ∈ K, HasFDerivAt u (fderiv ℝ u z) z :=
    fun z hz' => (hdu z hz').1
  let w := fun z => (u z, fderiv ℝ u z)
  let f := fun z => Q (z,u z)
  have hf : ∀ z ∈ K, HasFDerivAt f (R (z,w z)) z := by
    intro z hz'
    have hg : HasFDerivAt (fun x => (x,u x))
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u z)) z :=
      (hasFDerivAt_id z).prodMk (hd z hz')
    have hp : DifferentiableAt ℝ Q (z,u z) :=
      (hQ.differentiableOn (by simp)).differentiableAt
        ((ho.prod isOpen_univ).mem_nhds ⟨hs hz', Set.mem_univ _⟩)
    exact hp.hasFDerivAt.comp z hg
  have he : ∀ z ∈ K, Y z = f z := by
    intro z hz'
    by_cases hζ : ζ z = 0
    · change Y z = ζ z • P (z,u z)
      rw [hzero z hz' hζ, hζ, zero_smul]
    · exact hne z hz' hζ
  have hthird : third C f := by
    refine hread w ⟨?_, ?_, ?_⟩ f hf
    · intro z hz'
      exact max_le (hu z hz') (hdu z hz').2
    · intro z hz' t ht
      have ha := hui z hz' t ht
      have hb := hdi z hz' t ht
      rw [Real.rpow_one] at ha hb
      exact max_le ha hb
    · intro x hx y hy v hv hxv hyv
      change max ‖(u (x+v) - u x) - (u (y+v) - u y)‖
        ‖(fderiv ℝ u (x+v) - fderiv ℝ u x) - (fderiv ℝ u (y+v) - fderiv ℝ u y)‖ ≤ _
      refine max_le (value_rectangle hc hL hd hdi hx hy hv hxv hyv)
        (derivative_rectangle hD hL hd hx hy hxv hyv ?_)
      intro t hxt hyt hxvt hyvt
      apply (pi_norm_le_iff_of_nonneg (by positivity :
        0 ≤ L * (‖t‖ * dist x y * ‖v‖ ^ (1/4 : ℝ)))).2
      intro j
      have hsub : K ⊆ D := hD.trans interior_subset
      exact (hh j).2.2.2.2 x (hsub hx) y (hsub hy) t v hv hxt hyt
        (hsub hxv) (hsub hyv) hxvt hyvt
  intro x hx y hy t v hv hxt hyt hxv hyv hxvt hyvt
  dsimp only [diff]
  rw [he _ hxvt, he _ hxv, he _ hyvt, he _ hyv, he _ hxt, he _ hx, he _ hyt, he _ hy]
  exact hthird x hx y hy t v hv hxt hyt hxv hyv hxvt hyvt

end KnotHolonomy.ProofExecution20261113.OriginalTheSupportedReadOfTheFiniteTupleInTheTrueEndFramesKeepsTheThirdMixedIncrement
