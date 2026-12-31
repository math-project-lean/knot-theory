import KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheSupportedReadOfTheFiniteTupleInTheTrueEndFramesKeepsTheThirdMixedIncrement
import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Matrix
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113
open OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff OriginalTheSupportedReadOfTheFiniteTupleInTheTrueEndFramesKeepsTheThirdMixedIncrement
set_option maxRecDepth 125000
set_option maxHeartbeats 627000000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrefixAndPeriodLimitsGiveBothBoundsForOneTimedGradientReading

private theorem cancel_middle (a b t : Matrix2) (hb : bᴴ * b = 1) :
    (a * bᴴ) * (b * t * bᴴ) * (a * bᴴ)ᴴ = a * t * aᴴ := by
  have h : a * bᴴ * b = a := by rw [mul_assoc, hb, mul_one]
  have hpair : (a * bᴴ) * (b * t * bᴴ) = a * t * bᴴ := by
    rw [← mul_assoc, ← mul_assoc, h]
  rw [hpair, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc,
    mul_assoc (a * t) bᴴ b, hb, mul_one]

private theorem smooth_read {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m r : ℕ} {Ω : Set E}
    (e : Option (Fin m) ≃ Fin r)
    {J : E → Matrix2 →L[ℝ] G} {Φ : (Fin m → Matrix2) → Matrix2}
    (hJ : ContDiffOn ℝ ∞ J Ω) (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiffOn ℝ ∞ (fun z : E × (Fin r → Matrix2) =>
      J z.1 (Φ (fun i => z.2 (e none) * z.2 (e (some i)) * (z.2 (e none))ᴴ)))
      (Ω ×ˢ Set.univ) := by
  have he : ∀ v, ContDiff ℝ ∞ (fun z : E × (Fin r → Matrix2) => z.2 (e v)) :=
    fun v => (contDiff_apply ℝ Matrix2 (e v)).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun z : E × (Fin r → Matrix2) =>
      fun i : Fin m => z.2 (e none) * z.2 (e (some i)) * (z.2 (e none))ᴴ) := by
    apply contDiff_pi.mpr
    intro i
    exact KnotHolonomy.Dots.Development.GaugeGeometry.matrix_contDiff_mul_coordinates
      (KnotHolonomy.Dots.Development.GaugeGeometry.matrix_contDiff_mul_coordinates
        (he none) (he (some i)))
      (KnotHolonomy.Dots.Development.GaugeGeometry.matrix_conjTranspose_contDiff.comp (he none))
  have hj : ContDiffOn ℝ ∞ (fun z : E × (Fin r → Matrix2) => J z.1) (Ω ×ˢ Set.univ) :=
    hJ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  exact hj.clm_apply (hΦ.comp ht).contDiffOn

theorem the_same_true_conjugation_limit_has_low_and_translated_estimates_for_every_supported_signed_prefix :
  ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (m : ℕ) (ζ : E → ℝ) (J : E → Matrix2 →L[ℝ] G) (Φ : (Fin m → Matrix2) → Matrix2),
    ContDiffOn ℝ ∞ ζ Ω → ContDiffOn ℝ ∞ J Ω → ContDiff ℝ ∞ Φ →
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ nextStep lastStep : Prop, (lastStep → p = 1 ∧ nextStep) →
    ∀ D : Set E, K ⊆ interior D →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (W : Set E) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff₀ := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third₀ := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ D, ∀ y ∈ D, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ D → y+h ∈ D → x+v ∈ D → y+v ∈ D →
        x+v+h ∈ D → y+v+h ∈ D →
        ‖diff₀ f (x+v) (y+v) h - diff₀ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let diff := fun (f : E → G) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set E) (C : ℝ) (f : E → G) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∀ (g B : E → Matrix2) (U : ℕ → E → Matrix2) (H : ℕ → E → Fin m → Matrix2),
      (∀ x ∈ K, (B x)ᴴ * B x = 1) →
      let A := fun (v : Option (Fin m)) n x => match v with
        | none => g x * U n x * (B x)ᴴ
        | some i => B x * H n x i * (B x)ᴴ
      (∀ v, ∃ h : E → Matrix2, (∀ x ∈ K, Tendsto (fun n => A v n x) atTop (𝓝 (h x))) ∧
        control K L h ∧ (lastStep → third₀ L h)) →
      ∀ Y : ℕ → E → G,
        (∀ n, ∀ x ∈ K, Y n x = ζ x • J x (Φ (fun i =>
          (g x * U n x) * H n x i * (g x * U n x)ᴴ))) →
      ∃ f : E → G, (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
        control K C f ∧ (lastStep → third K C f) := by
  intro E G _ _ _ _ _ Ω K ho hk hc hs m ζ J Φ hz hJ hΦ L hL
  let r := Fintype.card (Option (Fin m))
  let e : Option (Fin m) ≃ Fin r := Fintype.equivFin _
  let P := fun z : E × (Fin r → Matrix2) =>
    J z.1 (Φ (fun i => z.2 (e none) * z.2 (e (some i)) * (z.2 (e none))ᴴ))
  have hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) := smooth_read e hJ hΦ
  obtain ⟨C, hC, low⟩ :=
    finite_component_estimates_control_the_smooth_tuple_read_after_cutoff_even_where_the_parameter_is_not_based
      r Ω K ho hk hc hs ζ P hz hP L hL
  obtain ⟨T, hT, high⟩ :=
    the_actual_smooth_read_of_the_tuple_with_the_original_cutoff_keeps_the_translated_increment_at_every_point
      Ω K ho hk hc hs r ζ P hz hP L hL
  refine ⟨max C T, hC.trans_le (le_max_left _ _), ?_⟩
  intro p hp hp1 nextStep lastStep hl D hD control diff₀ third₀ diff third g B U H hB A hA Y hY
  let h := fun j : Fin r => Classical.choose (hA (e.symm j))
  have hh := fun j : Fin r => Classical.choose_spec (hA (e.symm j))
  let u := fun x : E => fun j : Fin r => h j x
  let f := fun x : E => ζ x • P (x, u x)
  have hf0 : ∀ x, ζ x = 0 → f x = 0 := by
    intro x hx
    unfold f
    rw [hx, zero_smul]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    let z := fun n : ℕ => fun j : Fin r => A (e.symm j) n x
    have hu : Tendsto z atTop (𝓝 (u x)) :=
      tendsto_pi_nhds.mpr (fun j => (hh j).1 x hx)
    have hp' : ContinuousAt P (x, u x) :=
      hP.continuousOn.continuousAt
        ((ho.prod isOpen_univ).mem_nhds ⟨hs hx, Set.mem_univ _⟩)
    have ht : Tendsto (fun n => P (x, z n)) atTop (𝓝 (P (x, u x))) :=
      hp'.tendsto.comp ((tendsto_const_nhds (x := x)).prodMk_nhds hu)
    have hy : (fun n => Y n x) = (fun n => ζ x • P (x, z n)) := by
      funext n
      rw [hY n x hx]
      simp only [P, z, Equiv.symm_apply_apply, A, cancel_middle _ _ _ (hB x hx)]
    rw [hy]
    exact (tendsto_const_nhds (x := ζ x)).smul ht
  · have hc' : control K C f :=
      low p hp hp1 nextStep h (fun j => (hh j).2.1) f
        (fun x _ => hf0 x) (fun _ _ _ => rfl)
    have hle : C ≤ max C T := le_max_left _ _
    refine ⟨fun x hx => (hc'.1 x hx).trans hle, ?_, ?_⟩
    · intro x hx y hy
      exact (hc'.2.1 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · intro hn
      obtain ⟨hd, hi⟩ := hc'.2.2 hn
      refine ⟨fun x hx => ⟨(hd x hx).1, (hd x hx).2.trans hle⟩, ?_⟩
      intro x hx y hy
      exact (hi x hx y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · intro last
    obtain ⟨he, hn⟩ := hl last
    have ht : third K T f := by
      refine high D hD h ?_ f (fun x _ => hf0 x) (fun _ _ _ => rfl)
      intro j
      have hj : control K L (h j) := (hh j).2.1
      obtain ⟨hd, hi⟩ := hj.2.2 hn
      refine ⟨hj.1, ?_, hd, ?_, (hh j).2.2 last⟩
      · intro x hx y hy
        simpa only [he, Real.rpow_one] using hj.2.1 x hx y hy
      · intro x hx y hy
        simpa only [he, Real.rpow_one] using hi x hx y hy
    intro x hx y hy a v hv hxa hya hxv hyv hxva hyva
    exact (ht x hx y hy a v hv hxa hya hxv hyv hxva hyva).trans
      (mul_le_mul_of_nonneg_right (le_max_right C T) (by positivity))

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrefixAndPeriodLimitsGiveBothBoundsForOneTimedGradientReading
