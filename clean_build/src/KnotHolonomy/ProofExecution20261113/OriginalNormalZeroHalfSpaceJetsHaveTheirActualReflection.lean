import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection

universe u

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E := ℝ × E3

def half : Set E := {x | 0 < x.1}
def plane : Set E := {x | x.1 = 0}
def reflect (x : E) : E := (-x.1, x.2)
def atBoundary (y : E3) : E := (0, y)
def reflectionSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def flatBasis (i : Fin 4) : E :=
  Fin.cases (1, 0) (fun k : Fin 3 => (0, WithLp.toLp 2 (Pi.single k (1 : ℝ)))) i

def reflectedSlot {V : Type u} [Zero V] [SMul ℝ V]
    (s : ℝ) (f : E → V) (x : E) : V :=
  if 0 < x.1 then f x else if x.1 < 0 then s • f (reflect x) else 0

def ExpectedActualFlatReflection : Prop :=
  Function.Involutive reflect ∧
  ContDiff ℝ ∞ reflect ∧
  MeasurePreserving reflect (volume : Measure E) volume ∧
  (volume : Measure E) plane = 0 ∧
  reflect ⁻¹' half = {x : E | x.1 < 0} ∧
  (∀ y : E3, reflect (atBoundary y) = atBoundary y) ∧
  ∀ x i,
    fderiv ℝ reflect x (flatBasis i) = reflectionSign i • flatBasis i

def ExpectedSameNormalZeroReflectedWeakJets : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let μ := (volume : Measure E).restrict half
    let σ : Measure E3 := volume
    let d := fun (ψ : E → ℝ) (j : Fin 4) (x : E) =>
      fderiv ℝ ψ x (flatBasis j)
    ∀ (a : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V) (tr : Fin 4 → E3 → V),
      (∀ i, MemLp (a i) p μ ∧ MemLp (tr i) p σ) →
      (∀ j i, MemLp (J j i) p μ) →
      (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
        Integrable (fun x : E => ψ x • J j i x) μ ∧
        Integrable (fun x : E => d ψ j x • a i x) μ ∧
        Integrable (fun y : E3 => ψ (atBoundary y) • tr i y) σ ∧
        (∫ x : E, ψ x • J j i x ∂μ) + (∫ x : E, d ψ j x • a i x ∂μ) =
          if j = 0 then -(∫ y : E3, ψ (atBoundary y) • tr i y ∂σ) else 0) →
      tr 0 =ᵐ[σ] (0 : E3 → V) →
      let F := fun i => reflectedSlot (reflectionSign i) (a i)
      let G := fun j i => reflectedSlot (reflectionSign j * reflectionSign i) (J j i)
      let factor := (2 : ℝ≥0∞) ^ (p.toReal⁻¹)
      (∀ i, MemLp (F i) p volume ∧ (F i =ᵐ[μ] a i) ∧
        (∀ x, F i (reflect x) = reflectionSign i • F i x) ∧
        eLpNorm (F i) p volume = factor * eLpNorm (a i) p μ) ∧
      (∀ j i, MemLp (G j i) p volume ∧ (G j i =ᵐ[μ] J j i) ∧
        eLpNorm (G j i) p volume = factor * eLpNorm (J j i) p μ) ∧
      (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
        Integrable (fun x : E => ψ x • G j i x) ∧
        Integrable (fun x : E => d ψ j x • F i x) ∧
        (∫ x : E, ψ x • G j i x) = -(∫ x : E, d ψ j x • F i x)) ∧
      (∀ j i, (fun x : E => G j i x - G i j x) =
        reflectedSlot (reflectionSign j * reflectionSign i) (fun x : E => J j i x - J i j x)) ∧
      ((fun x : E => ∑ i : Fin 4, G i i x) =
        reflectedSlot 1 (fun x : E => ∑ i : Fin 4, J i i x)) ∧
      ∀ K : Set E, IsCompact K →
        (∀ i, Function.support (a i) ∩ half ⊆ K) →
        (∀ j i, Function.support (J j i) ∩ half ⊆ K) →
        (∀ i, Function.support (F i) ⊆ K ∪ reflect '' K ∧ HasCompactSupport (F i)) ∧
        ∀ j i, Function.support (G j i) ⊆ K ∪ reflect '' K ∧ HasCompactSupport (G j i)

private abbrev measureE : Measure E := volume
private abbrev muPlus : Measure E := measureE.restrict half
private def negativeHalf : Set E := {x | x.1 < 0}
private abbrev muMinus : Measure E := measureE.restrict negativeHalf

private theorem half_measurable : MeasurableSet half :=
  measurableSet_lt measurable_const measurable_fst

private theorem negativeHalf_measurable : MeasurableSet negativeHalf :=
  measurableSet_lt measurable_fst measurable_const

private theorem reflect_involutive : Function.Involutive reflect := by
  intro x
  simp [reflect]

private def reflectCLM : E →L[ℝ] E :=
  (-(ContinuousLinearMap.fst ℝ ℝ E3)).prod (ContinuousLinearMap.snd ℝ ℝ E3)

private theorem reflect_smooth : ContDiff ℝ ∞ reflect :=
  reflectCLM.contDiff

private def reflectHomeomorph : E ≃ₜ E where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involutive
  right_inv := reflect_involutive
  continuous_toFun := reflect_smooth.continuous
  continuous_invFun := reflect_smooth.continuous

private theorem reflect_embedding : MeasurableEmbedding reflect :=
  reflectHomeomorph.measurableEmbedding

private theorem reflect_preserving : MeasurePreserving reflect measureE measureE :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure E3))

private theorem plane_null : measureE plane = 0 := by
  have hPlane : plane = ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set E3) := by
    ext x
    simp [plane]
  change ((volume : Measure ℝ).prod (volume : Measure E3)) plane = 0
  rw [hPlane, Measure.prod_prod]
  simp

private theorem reflect_preimage_half : reflect ⁻¹' half = negativeHalf := by
  ext x
  simp [half, negativeHalf, reflect]

private theorem reflect_boundary (y : E3) : reflect (atBoundary y) = atBoundary y := by
  simp [atBoundary, reflect]

private theorem reflect_derivative (x : E) (i : Fin 4) :
    fderiv ℝ reflect x (flatBasis i) = reflectionSign i • flatBasis i := by
  change fderiv ℝ (⇑reflectCLM) x (flatBasis i) = _
  rw [reflectCLM.fderiv]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [reflectCLM, reflectionSign, flatBasis]
  · simp [reflectCLM, reflectionSign, flatBasis]

theorem the_original_flat_collar_reflection_preserves_its_volume_and_directions :
    ExpectedActualFlatReflection :=
  ⟨reflect_involutive, reflect_smooth, reflect_preserving, plane_null, reflect_preimage_half,
    reflect_boundary, reflect_derivative⟩

private theorem reflect_restricted : MeasurePreserving reflect muMinus muPlus := by
  have h := reflect_preserving.restrict_preimage_emb reflect_embedding half
  rw [reflect_preimage_half] at h
  exact h

private theorem volume_split : measureE = muPlus + muMinus := by
  have hOff : ∀ᵐ x ∂measureE, x ∉ plane := measure_eq_zero_iff_ae_notMem.mp plane_null
  have hSet : halfᶜ =ᵐ[measureE] negativeHalf := by
    filter_upwards [hOff] with x hx
    change (¬ 0 < x.1) = (x.1 < 0)
    change x.1 ≠ 0 at hx
    exact propext ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hx, fun h => not_lt_of_ge h.le⟩
  calc
    measureE = muPlus + measureE.restrict halfᶜ := (Measure.restrict_add_restrict_compl half_measurable).symm
    _ = muPlus + muMinus := congrArg (muPlus + ·) (Measure.restrict_congr_set hSet)

private theorem sign_options (i : Fin 4) : reflectionSign i = 1 ∨ reflectionSign i = -1 := by
  by_cases hi : i = 0 <;> simp [reflectionSign, hi]

private theorem sign_square (i : Fin 4) : reflectionSign i * reflectionSign i = 1 := by
  rcases sign_options i with hi | hi <;> simp [hi]

private theorem paired_sign_options (j i : Fin 4) :
    reflectionSign j * reflectionSign i = 1 ∨ reflectionSign j * reflectionSign i = -1 := by
  rcases sign_options j with hj | hj <;> rcases sign_options i with hi | hi <;> simp [hj, hi]

private theorem slot_positive {V : Type u} [Zero V] [SMul ℝ V] (s : ℝ) (f : E → V)
    (x : E) (hx : 0 < x.1) : reflectedSlot s f x = f x := by
  simp [reflectedSlot, hx]

private theorem slot_negative {V : Type u} [Zero V] [SMul ℝ V] (s : ℝ) (f : E → V)
    (x : E) (hx : x.1 < 0) : reflectedSlot s f x = s • f (reflect x) := by
  simp [reflectedSlot, hx, not_lt_of_ge hx.le]

private theorem slot_plane {V : Type u} [Zero V] [SMul ℝ V] (s : ℝ) (f : E → V)
    (x : E) (hx : x.1 = 0) : reflectedSlot s f x = 0 := by
  simp [reflectedSlot, hx]

private theorem slot_parity {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℝ) (hs : s * s = 1) (f : E → V) (x : E) :
    reflectedSlot s f (reflect x) = s • reflectedSlot s f x := by
  rcases lt_trichotomy x.1 0 with hneg | heq | hpos
  · rw [slot_positive s f _ (neg_pos.mpr hneg), slot_negative s f _ hneg, smul_smul, hs,
      one_smul]
  · rw [slot_plane s f _ (show (reflect x).1 = 0 by simp [reflect, heq]),
      slot_plane s f _ heq, smul_zero]
  · rw [slot_negative s f _ (neg_neg_of_pos hpos), slot_positive s f _ hpos,
      reflect_involutive x]

private theorem slot_lp {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) (hp : p = 2 ∨ p = 3) (s : ℝ) (hs : s = 1 ∨ s = -1) (f : E → V)
    (hf : MemLp f p muPlus) :
    MemLp (reflectedSlot s f) p volume ∧ (reflectedSlot s f =ᵐ[muPlus] f) ∧
      eLpNorm (reflectedSlot s f) p volume = (2 : ℝ≥0∞) ^ (p.toReal⁻¹) * eLpNorm f p muPlus := by
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have hpTop : p ≠ (∞ : ℝ≥0∞) := by rcases hp with rfl | rfl <;> norm_num
  have hplus : reflectedSlot s f =ᵐ[muPlus] f :=
    (ae_restrict_mem half_measurable).mono (fun x hx => slot_positive s f x hx)
  have hminus : reflectedSlot s f =ᵐ[muMinus] ((s • f) ∘ reflect) :=
    (ae_restrict_mem negativeHalf_measurable).mono (fun x hx => slot_negative s f x hx)
  have hmeas : AEStronglyMeasurable (reflectedSlot s f) measureE := by
    rw [volume_split]
    exact (hf.aestronglyMeasurable.congr hplus.symm).add_measure
      (((hf.const_smul s).comp_measurePreserving reflect_restricted).aestronglyMeasurable.congr
        hminus.symm)
  let density := fun x => ‖f x‖ₑ ^ p.toReal
  let extended := fun x => ‖reflectedSlot s f x‖ₑ ^ p.toReal
  have hNorm (v : V) : ‖s • v‖ₑ = ‖v‖ₑ := by rcases hs with rfl | rfl <;> simp
  have hLPlus : (∫⁻ x, extended x ∂muPlus) = ∫⁻ x, density x ∂muPlus :=
    lintegral_congr_ae (hplus.mono (fun x hx => congrArg (fun v : V => ‖v‖ₑ ^ p.toReal) hx))
  have hLMinus : (∫⁻ x, extended x ∂muMinus) = ∫⁻ x, density x ∂muPlus := by
    calc
      (∫⁻ x, extended x ∂muMinus) = ∫⁻ x, density (reflect x) ∂muMinus := by
        apply lintegral_congr_ae
        filter_upwards [hminus] with x hx
        change ‖reflectedSlot s f x‖ₑ ^ p.toReal = ‖f (reflect x)‖ₑ ^ p.toReal
        change reflectedSlot s f x = s • f (reflect x) at hx
        rw [hx, hNorm]
      _ = _ := reflect_restricted.lintegral_comp_emb reflect_embedding density
  have hL : (∫⁻ x, extended x ∂measureE) = (2 : ℝ≥0∞) * ∫⁻ x, density x ∂muPlus := by
    rw [volume_split, lintegral_add_measure, hLPlus, hLMinus, two_mul]
  have hExp : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hNormEq :
      eLpNorm (reflectedSlot s f) p volume =
        (2 : ℝ≥0∞) ^ (p.toReal⁻¹) * eLpNorm f p muPlus := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop hmeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop hf.aestronglyMeasurable]
    change (∫⁻ x, extended x) ^ (1 / p.toReal) = _
    rw [hL, one_div, ENNReal.mul_rpow_of_nonneg _ _ hExp]
  have hFinite : eLpNorm (reflectedSlot s f) p volume < (∞ : ℝ≥0∞) := by
    rw [hNormEq]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hExp (by norm_num)) hf.eLpNorm_lt_top
  have hMem : MemLp (reflectedSlot s f) p volume := hFinite
  exact ⟨hMem, hplus, hNormEq⟩

private theorem slot_support {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℝ) (f : E → V) (K : Set E) (hK : IsCompact K)
    (hSupport : Function.support f ∩ half ⊆ K) :
    Function.support (reflectedSlot s f) ⊆ K ∪ reflect '' K ∧
      HasCompactSupport (reflectedSlot s f) := by
  have hs : Function.support (reflectedSlot s f) ⊆ K ∪ reflect '' K := by
    intro x hx
    change reflectedSlot s f x ≠ 0 at hx
    rcases lt_trichotomy x.1 0 with hneg | heq | hpos
    · apply Or.inr
      refine ⟨reflect x, hSupport ⟨?_, neg_pos.mpr hneg⟩, reflect_involutive x⟩
      intro hz
      exact hx (by rw [slot_negative s f x hneg, hz, smul_zero])
    · exact (hx (slot_plane s f x heq)).elim
    · apply Or.inl
      exact hSupport ⟨fun hz => hx ((slot_positive s f x hpos).trans hz), hpos⟩
  exact ⟨hs, HasCompactSupport.of_support_subset_isCompact
    (hK.union (hK.image reflect_smooth.continuous)) hs⟩

private theorem slot_sub {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℝ) (f g : E → V) (x : E) :
    reflectedSlot s f x - reflectedSlot s g x = reflectedSlot s (fun y => f y - g y) x := by
  rcases lt_trichotomy x.1 0 with hneg | heq | hpos
  · simp only [slot_negative _ _ _ hneg, smul_sub]
  · simp only [slot_plane _ _ _ heq, sub_zero]
  · simp only [slot_positive _ _ _ hpos]

private theorem slot_diagonal_sum {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Fin 4 → Fin 4 → E → V) (x : E) :
    (∑ i : Fin 4, reflectedSlot (reflectionSign i * reflectionSign i) (J i i) x) =
      reflectedSlot 1 (fun y => ∑ i : Fin 4, J i i y) x := by
  rcases lt_trichotomy x.1 0 with hneg | heq | hpos
  · simp only [slot_negative _ _ _ hneg, sign_square, one_smul]
  · simp only [slot_plane _ _ _ heq, Finset.sum_const_zero]
  · simp only [slot_positive _ _ _ hpos]

private def directional (ψ : E → ℝ) (j : Fin 4) (x : E) : ℝ :=
  fderiv ℝ ψ x (flatBasis j)

private theorem directional_comp_reflect (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (j : Fin 4) (x : E) :
    directional (ψ ∘ reflect) j x = reflectionSign j * directional ψ j (reflect x) := by
  have hF := ((hψ.differentiable (by simp) (reflect x)).hasFDerivAt.comp x
    (reflect_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold directional
  rw [hF, ContinuousLinearMap.comp_apply, reflect_derivative, map_smul]
  rfl

private theorem combine_halves {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f g h : E → V}
    (hfg : f =ᵐ[muPlus] g) (hfh : f =ᵐ[muMinus] (h ∘ reflect))
    (hg : Integrable g muPlus) (hh : Integrable h muPlus) :
    Integrable f measureE ∧ (∫ x, f x ∂measureE) = (∫ x, g x ∂muPlus) + (∫ x, h x ∂muPlus) := by
  have hplus : Integrable f muPlus := hg.congr hfg.symm
  have hminus : Integrable f muMinus :=
    ((reflect_restricted.integrable_comp_emb reflect_embedding).mpr hh).congr hfh.symm
  constructor
  · rw [volume_split]
    exact hplus.add_measure hminus
  · rw [volume_split, integral_add_measure hplus hminus, integral_congr_ae hfg,
      integral_congr_ae hfh]
    rw [show (∫ x, (h ∘ reflect) x ∂muMinus) = ∫ x, h x ∂muPlus from
      reflect_restricted.integral_comp reflect_embedding h]

private theorem fold_scalar_test {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (j i : Fin 4)
    (a J : E → V) (tr : E3 → V)
    (tzero : i = 0 → tr =ᵐ[(volume : Measure E3)] (0 : E3 → V))
    (green : ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Integrable (fun x => χ x • J x) muPlus ∧
      Integrable (fun x => directional χ j x • a x) muPlus ∧
      Integrable (fun y => χ (atBoundary y) • tr y) (volume : Measure E3) ∧
      (∫ x, χ x • J x ∂muPlus) + (∫ x, directional χ j x • a x ∂muPlus) =
        if j = 0 then -(∫ y, χ (atBoundary y) • tr y) else 0)
    (hψc : HasCompactSupport ψ) :
    let F := reflectedSlot (reflectionSign i) a
    let G := reflectedSlot (reflectionSign j * reflectionSign i) J
    Integrable (fun x => ψ x • G x) ∧
    Integrable (fun x => directional ψ j x • F x) ∧
    (∫ x, ψ x • G x) = -(∫ x, directional ψ j x • F x) := by
  intro F G
  let t := reflectionSign j * reflectionSign i
  let χ : E → ℝ := ψ ∘ reflect
  have hχ : ContDiff ℝ ∞ χ := hψ.comp reflect_smooth
  have hχc : HasCompactSupport χ := hψc.comp_homeomorph reflectHomeomorph
  obtain ⟨hL₁, hR₁, _, hGreen₁⟩ := green ψ hψ hψc
  obtain ⟨hL₂, hR₂, _, hGreen₂⟩ := green χ hχ hχc
  have hLPlus : (fun x => ψ x • G x) =ᵐ[muPlus] (fun x => ψ x • J x) :=
    (ae_restrict_mem half_measurable).mono (fun x hx =>
      congrArg (fun y : V => ψ x • y) (slot_positive t J x hx))
  have hRPlus : (fun x => directional ψ j x • F x) =ᵐ[muPlus]
      (fun x => directional ψ j x • a x) :=
    (ae_restrict_mem half_measurable).mono (fun x hx =>
      congrArg (fun y : V => directional ψ j x • y) (slot_positive (reflectionSign i) a x hx))
  have hLMinus : (fun x => ψ x • G x) =ᵐ[muMinus]
      ((fun x => t • (χ x • J x)) ∘ reflect) := by
    filter_upwards [ae_restrict_mem negativeHalf_measurable] with x hx
    change ψ x • reflectedSlot t J x = t • (ψ (reflect (reflect x)) • J (reflect x))
    rw [slot_negative t J x hx, reflect_involutive x, smul_smul, smul_smul, mul_comm]
  have hRMinus : (fun x => directional ψ j x • F x) =ᵐ[muMinus]
      ((fun x => t • (directional χ j x • a x)) ∘ reflect) := by
    filter_upwards [ae_restrict_mem negativeHalf_measurable] with x hx
    change directional ψ j x • reflectedSlot (reflectionSign i) a x =
      t • (directional (ψ ∘ reflect) j (reflect x) • a (reflect x))
    rw [slot_negative (reflectionSign i) a x hx, directional_comp_reflect ψ hψ,
      reflect_involutive x, smul_smul, smul_smul]
    have hCoeff : directional ψ j x * reflectionSign i =
        t * (reflectionSign j * directional ψ j x) := by
      calc
        _ = (reflectionSign j * reflectionSign j) *
            (directional ψ j x * reflectionSign i) := by rw [sign_square, one_mul]
        _ = _ := by dsimp [t]; ring
    rw [hCoeff]
  obtain ⟨hLint, hL⟩ := combine_halves hLPlus hLMinus hL₁ (hL₂.smul t)
  obtain ⟨hRint, hR⟩ := combine_halves hRPlus hRMinus hR₁ (hR₂.smul t)
  have hBoundary : (∫ y, χ (atBoundary y) • tr y) = ∫ y, ψ (atBoundary y) • tr y := by
    simp only [χ, Function.comp_apply, reflect_boundary]
  rw [hL, hR, integral_smul t (fun x => χ x • J x),
    integral_smul t (fun x => directional χ j x • a x)]
  refine ⟨hLint, hRint, eq_neg_of_add_eq_zero_left ?_⟩
  calc
    _ = ((∫ x, ψ x • J x ∂muPlus) + (∫ x, directional ψ j x • a x ∂muPlus)) +
        t • ((∫ x, χ x • J x ∂muPlus) + (∫ x, directional χ j x • a x ∂muPlus)) := by
      rw [smul_add]
      abel
    _ = 0 := by
      rw [hGreen₁, hGreen₂, hBoundary]
      by_cases hj : j = 0
      · by_cases hi : i = 0
        · have hz : (∫ y, ψ (atBoundary y) • tr y) = 0 := by
            calc
              _ = ∫ _y : E3, (0 : V) := integral_congr_ae
                ((tzero hi).mono (fun y hy => by simp [hy]))
              _ = 0 := by simp
          simp [hj, hz]
        · simp [t, reflectionSign, hj, hi]
      · simp [hj]

theorem the_same_normal_zero_half_space_field_has_its_actual_reflected_weak_jets :
    ExpectedSameNormalZeroReflectedWeakJets := by
  intro V hV hNorm hComplete p hpFact hp μ σ d a J tr hA hJ hGreen hTr F G factor
  have hValues (i : Fin 4) := slot_lp p hp (reflectionSign i) (sign_options i) (a i) (hA i).1
  have hJets (j i : Fin 4) :=
    slot_lp p hp (reflectionSign j * reflectionSign i) (paired_sign_options j i) (J j i) (hJ j i)
  refine ⟨?_, hJets, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hValues i).1, (hValues i).2.1,
      slot_parity (reflectionSign i) (sign_square i) (a i), (hValues i).2.2⟩
  · intro ψ hψ hψc j i
    exact fold_scalar_test ψ hψ j i (a i) (J j i) (tr i)
      (fun hi => hi.symm ▸ hTr) (fun χ hχ hχc => hGreen χ hχ hχc j i) hψc
  · intro j i
    funext x
    change reflectedSlot (reflectionSign j * reflectionSign i) (J j i) x -
      reflectedSlot (reflectionSign i * reflectionSign j) (J i j) x = _
    rw [mul_comm (reflectionSign i) (reflectionSign j)]
    exact slot_sub _ _ _ _
  · exact funext (slot_diagonal_sum J)
  · intro K hK hASupport hJSupport
    exact ⟨fun i => slot_support (reflectionSign i) (a i) K hK (hASupport i),
      fun j i => slot_support (reflectionSign j * reflectionSign i) (J j i) K hK (hJSupport j i)⟩

#print axioms the_original_flat_collar_reflection_preserves_its_volume_and_directions
#print axioms the_same_normal_zero_half_space_field_has_its_actual_reflected_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
