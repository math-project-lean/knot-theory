import KnotHolonomy.ProofExecution20261113.OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder)
open OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis
open private dx dx_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource

private abbrev Op := C4 →L[ℂ] C4
private abbrev Row := Fin 4 → E4 → Op
private abbrev Field := E4 → C4
private abbrev Cut := E4 → ℝ
private abbrev System := Fin 4 → Fin 4 → E4 → Op
private abbrev Fields := Fin 4 → Field

private def correction (A : Row) (ρ : Cut) (x : E4) : Op :=
  ∑ i : Fin 4, dx ρ i x • A i x

private def coeff (A : Row) (H : System) (ρ : Cut)
    (l s : Fin 4) (x : E4) : Op :=
  ρ x • H l s x + (if l = s then correction A ρ x else 0)

private def cutField (ρ : Cut) (v : Field) : Field :=
  fun x => ρ x • v x

private def forcing (H : System) (v : Fields) (l : Fin 4) : Field :=
  fun x => ∑ s : Fin 4, H l s x (v s x)

private def inputSize (U : Set E4) (v : Fields) : ℝ :=
  ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal

private def coupled (A : Row) (H : System) (ρ ξ : Cut)
    (v : Fields) (l : Fin 4) : Field :=
  fun x => ∑ s : Fin 4, coeff A H ρ l s x (cutField ξ (v s) x)

private theorem input_nonneg (U : Set E4) (v : Fields) :
    0 ≤ inputSize U v :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem row_le_input (U : Set E4) (v : Fields) (l : Fin 4) :
    (eLpNorm (v l) 2 (volume.restrict U)).toReal ≤ inputSize U v := by
  unfold inputSize
  exact Finset.single_le_sum
    (f := fun s => (eLpNorm (v s) 2 (volume.restrict U)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)

-- The coefficient bound is required only with respect to the restricted
-- measure. No extension of v across the boundary of U is used here.
private theorem entry_measurable {μ : Measure E4} {T : E4 → Op} {u : Field}
    (hT : Continuous T) (hu : MemLp u 2 μ) :
    AEStronglyMeasurable (fun x => T x (u x)) μ := by
  have hc : Continuous (fun p : E4 × C4 => T p.1 p.2) :=
    (hT.comp continuous_fst).clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)

private theorem entry_ae_bound {U : Set E4} {D : ℝ} {T : E4 → Op}
    (hU : IsOpen U) (hb : ∀ x ∈ U, ‖T x‖ ≤ D) (u : Field) :
    ∀ᵐ x ∂volume.restrict U, ‖T x (u x)‖ ≤ D * ‖u x‖ := by
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact ((T x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))

private theorem entry_bound {U : Set E4} {D : ℝ}
    (hU : IsOpen U) (hD : 0 ≤ D)
    {T : E4 → Op} (hT : Continuous T) (hb : ∀ x ∈ U, ‖T x‖ ≤ D)
    {u : Field} (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => T x (u x)) 2 (volume.restrict U) ∧
    (eLpNorm (fun x => T x (u x)) 2 (volume.restrict U)).toReal ≤
      D * (eLpNorm u 2 (volume.restrict U)).toReal := by
  have hm := entry_measurable hT hu
  have hle := entry_ae_bound hU hb u
  refine ⟨hu.of_le_mul hm hle, ?_⟩
  have hnorm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at hnorm
  exact hnorm

private theorem square_sum {μ : Measure E4} {g : Fields}
    (hg : ∀ s, MemLp (g s) 2 μ) :
    MemLp (fun x => ∑ s, g s x) 2 μ ∧
    (eLpNorm (fun x => ∑ s, g s x) 2 μ).toReal ≤
      ∑ s, (eLpNorm (g s) 2 μ).toReal := by
  have hfin : ∀ s ∈ Finset.univ, eLpNorm (g s) 2 μ ≠ ⊤ :=
    fun s _ => (hg s).eLpNorm_ne_top
  have hsum : ∑ s, eLpNorm (g s) 2 μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  refine ⟨memLp_finsetSum Finset.univ (f := g) (fun s _ => hg s), ?_⟩
  have hfun : (fun x => ∑ s, g s x) = ∑ s, g s := by
    funext x
    rw [Finset.sum_apply]
  rw [hfun, ← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono hsum (eLpNorm_sum_le (by norm_num))

private theorem forcing_bound {U : Set E4} {D : ℝ}
    (hU : IsOpen U) (hD : 0 ≤ D)
    {H : System} (hH : ∀ l s, Continuous (H l s))
    (hb : ∀ l s x, x ∈ U → ‖H l s x‖ ≤ D)
    {v : Fields} (hv : ∀ s, MemLp (v s) 2 (volume.restrict U))
    (l : Fin 4) :
    MemLp (forcing H v l) 2 (volume.restrict U) ∧
    (eLpNorm (forcing H v l) 2 (volume.restrict U)).toReal ≤ D * inputSize U v := by
  let g : Fields := fun s x => H l s x (v s x)
  have hentry (s : Fin 4) := entry_bound hU hD (hH l s) (hb l s) (hv s)
  have hg : ∀ s, MemLp (g s) 2 (volume.restrict U) := fun s => (hentry s).1
  obtain ⟨hm, hsum⟩ := square_sum hg
  refine ⟨hm, hsum.trans ?_⟩
  unfold inputSize
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => (hentry s).2

private theorem correction_smooth {A : Row} {ρ : Cut}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (correction A ρ) := by
  unfold correction
  exact ContDiff.sum (f := fun (i : Fin 4) (x : E4) => dx ρ i x • A i x)
    (fun i _ => (dx_smooth hρ i).smul (hA i))

private theorem real_zero_smul_op (T : Op) : (0 : ℝ) • T = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change (0 : ℝ) • T u = (0 : C4)
  exact zero_smul ℝ _

private theorem correction_zero (A : Row) {ρ : Cut} {x : E4}
    (hx : x ∉ tsupport ρ) :
    correction A ρ x = 0 := by
  unfold correction
  apply Finset.sum_eq_zero
  intro i _
  have hi : dx ρ i x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) h)
  rw [hi, real_zero_smul_op]

private theorem correction_support (A : Row) (ρ : Cut) :
    tsupport (correction A ρ) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport ρ)
  intro x hx
  by_contra hn
  exact hx (correction_zero A hn)

private theorem correction_regular {A : Row} {ρ : Cut}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (correction A ρ) ∧
    tsupport (correction A ρ) ⊆ tsupport ρ ∧
    HasCompactSupport (correction A ρ) := by
  have hs := correction_support A ρ
  exact ⟨correction_smooth hA hρ, hs,
    hc.of_isClosed_subset (isClosed_tsupport _) hs⟩

-- Differentiating the scalar cut adds a single diagonal term. Here the
-- test row is fixed, but the four arguments of the operator are independent.
private theorem diagonal_action (A : Row) (ρ : Cut) (v : Fields)
    (l : Fin 4) (x : E4) :
    (∑ s : Fin 4, (if l = s then correction A ρ x else (0 : Op)) (v s x)) =
      ∑ i : Fin 4, dx ρ i x • A i x (v l x) := by
  rw [Finset.sum_eq_single l]
  · rw [ite_eq_left rfl]
    simp only [correction, _root_.sum_apply,
      _root_.smul_apply]
  · intro s _ hs
    rw [ite_eq_right (Ne.symm hs), _root_.zero_apply]
  · intro hn
    exact False.elim (hn (Finset.mem_univ l))

private theorem full_action (A : Row) (H : System) (ρ : Cut)
    (v : Fields) (l : Fin 4) (x : E4) :
    (∑ s : Fin 4, coeff A H ρ l s x (v s x)) =
      ρ x • forcing H v l x + ∑ i : Fin 4, dx ρ i x • A i x (v l x) := by
  simp only [coeff, _root_.add_apply, _root_.smul_apply,
    Finset.sum_add_distrib]
  rw [diagonal_action A ρ v l x, forcing, Finset.smul_sum]

private theorem coeff_zero (A : Row) (H : System) {ρ : Cut}
    (l s : Fin 4) {x : E4} (hx : x ∉ tsupport ρ) :
    coeff A H ρ l s x = 0 := by
  unfold coeff
  rw [image_eq_zero_of_notMem_tsupport hx, correction_zero A hx, real_zero_smul_op]
  simp

private theorem insert_outer (A : Row) (H : System) {ρ ξ : Cut}
    (hone : EqOn ξ 1 (tsupport ρ)) (v : Fields) (l : Fin 4) (x : E4) :
    coupled A H ρ ξ v l x = ∑ s : Fin 4, coeff A H ρ l s x (v s x) := by
  unfold coupled
  apply Finset.sum_congr rfl
  intro s _
  by_cases hx : x ∈ tsupport ρ
  · have hξ : ξ x = 1 := hone hx
    rw [cutField, hξ, one_smul]
  · rw [coeff_zero A H l s hx]
    simp only [_root_.zero_apply]

-- Match the source in the inhomogeneous theorem before comparing L² costs.
-- ξ may be completely arbitrary away from the closed support of ρ.
private theorem source_formula (A : Row) (H : System) {ρ ξ : Cut}
    (hone : EqOn ξ 1 (tsupport ρ)) (v : Fields) (l : Fin 4) :
    (fun x => ρ x • (forcing H v l x + (0 : Op) (v l x)) +
      ∑ i : Fin 4, dx ρ i x • A i x (v l x)) = coupled A H ρ ξ v l := by
  funext x
  rw [insert_outer A H hone v l x, full_action A H ρ v l x,
    _root_.zero_apply, add_zero]

private theorem cut_norm {ρ : Cut} {v : Field} {U : Set E4}
    (hU : IsOpen U) (hs : tsupport ρ ⊆ U)
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp (cutField ρ v) 2 volume)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ x ∈ tsupport ρ, ‖ρ x‖ ≤ L) :
    (eLpNorm (cutField ρ v) 2 volume).toReal ≤
      L * (eLpNorm v 2 (volume.restrict U)).toReal := by
  have hv' : MemLp (U.indicator v) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet).mpr hv
  have hle : ∀ᵐ x ∂volume, ‖cutField ρ v x‖ ≤ L * ‖U.indicator v x‖ := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport ρ
    · rw [Set.indicator_of_mem (hs hx), cutField, norm_smul]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    · rw [cutField, image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
  have hmul := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv'.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw.aestronglyMeasurable hle 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
    eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet] at hmul
  exact hmul

private theorem source_cost {U : Set E4} {v : Fields} {D B : ℝ}
    (hB : 0 ≤ B) {g : Field} (l : Fin 4)
    (hg : (eLpNorm g 2 (volume.restrict U)).toReal ≤ D * inputSize U v) :
    B * ((eLpNorm g 2 (volume.restrict U)).toReal +
      (eLpNorm (v l) 2 (volume.restrict U)).toReal) ≤
      B * (D + 1) * inputSize U v := by
  calc
    B * ((eLpNorm g 2 (volume.restrict U)).toReal +
        (eLpNorm (v l) 2 (volume.restrict U)).toReal)
        ≤ B * (D * inputSize U v + inputSize U v) :=
      mul_le_mul_of_nonneg_left (add_le_add hg (row_le_input U v l)) hB
    _ = B * (D + 1) * inputSize U v := by
      rw [mul_assoc B, add_mul, one_mul]

private theorem field_cost {U : Set E4} {v : Fields} {ρ : Cut} {L : ℝ}
    (hU : IsOpen U) (hs : tsupport ρ ⊆ U)
    (hL : 0 ≤ L) (hb : ∀ x ∈ tsupport ρ, ‖ρ x‖ ≤ L)
    (l : Fin 4) (hv : MemLp (v l) 2 (volume.restrict U))
    (hw : MemLp (cutField ρ (v l)) 2 volume) :
    (eLpNorm (cutField ρ (v l)) 2 volume).toReal ≤ L * inputSize U v :=
  (cut_norm hU hs hv hw hL hb).trans
    (mul_le_mul_of_nonneg_left (row_le_input U v l) hL)

theorem one_inhomogeneous_cut_keeps_every_actual_coupled_source :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (ρ ξ : E4 → ℝ), IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) →
    ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
    EqOn ξ 1 (tsupport ρ) →
    ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4,
    (∀ l s, Continuous (H l s)) → (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let b := fun (x : E4) =>
      ∑ i : Fin 4, fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x
    let L := fun (l s : Fin 4) (x : E4) => ρ x • H l s x + (if l = s then b x else 0)
    let w := fun (l : Fin 4) (x : E4) => ρ x • v l x
    let p := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, L l s x (ξ x • v s x)
    ContDiff ℝ ∞ b ∧ tsupport b ⊆ tsupport ρ ∧ HasCompactSupport b ∧
    ∀ l, MemLp (f l) 2 (volume.restrict U) ∧
      (eLpNorm (f l) 2 (volume.restrict U)).toReal ≤ C * E ∧
      Function.support (w l) ⊆ tsupport ρ ∧ Function.support (p l) ⊆ tsupport ρ ∧
      MemLp (w l) 2 volume ∧ MemLp (p l) 2 volume ∧
      (eLpNorm (w l) 2 volume).toReal ≤ C * E ∧
      (eLpNorm (p l) 2 volume).toReal ≤ C * E ∧
      weakFirstOrder A (fun _ => 0) (w l) (p l) := by
  intro split normal Z U A ρ ξ hU hA hρ hc hs hone D hD
  -- Fix all bounds on the cut and principal coefficients first. In
  -- particular no bound depends on the four fields or on the outer ξ.
  have hparent := one_compact_cut_gives_the_exact_weak_signed_row_across_the_axis
    split U A (fun _ => 0) ρ hU hA continuous_const hρ hc hs
  obtain ⟨T, hT, hbounds⟩ := hparent.1
  obtain ⟨B, hB, _, solve⟩ := hparent.2 T hT hbounds
  let C := max D (max T (B * (D + 1)))
  have hDC : D ≤ C := le_max_left _ _
  have hTC : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B * (D + 1) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hD.trans hDC, ?_⟩
  intro H hH hb v hv f E he b L w p
  obtain ⟨hbd, hbs, hbc⟩ := correction_regular hA hρ hc
  refine ⟨hbd, hbs, hbc, ?_⟩
  intro l
  obtain ⟨hm, hfn⟩ := forcing_bound hU hD hH hb hv l
  -- Only the already assembled source is supplied as the inhomogeneous
  -- part. The lower order endomorphism in the parent is identically zero.
  have hrow := solve (v l) (forcing H v l) (hv l) hm (by
    simp only [_root_.zero_apply, add_zero]
    exact he l)
  obtain ⟨hsw, hsp, hmw, hmp, hweak, hpn⟩ := hrow
  have heq := source_formula A H hone v l
  have hp : MemLp (coupled A H ρ ξ v l) 2 volume := by
    rw [← heq]
    exact hmp
  have hpweak : weakFirstOrder A (fun _ => 0)
      (cutField ρ (v l)) (coupled A H ρ ξ v l) := by
    rw [← heq]
    exact hweak
  have hwcost := field_cost (v := v) hU hs hT
    (fun x hx => (hbounds x hx).1) l (hv l) hmw
  have hcost {c : ℝ} (hle : c ≤ C) : c * inputSize U v ≤ C * E :=
    mul_le_mul_of_nonneg_right hle (input_nonneg U v)
  refine ⟨hm, hfn.trans (hcost hDC), hsw, ?_, hmw, hp,
    hwcost.trans (hcost hTC), ?_, hpweak⟩
  · change Function.support (coupled A H ρ ξ v l) ⊆ tsupport ρ
    rw [← heq]
    exact hsp
  · change (eLpNorm (coupled A H ρ ξ v l) 2 volume).toReal ≤ C * E
    rw [← heq]
    exact hpn.trans ((source_cost (v := v) hB l hfn).trans (hcost hBC))

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (ρ ξ : E4 → ℝ), IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) →
    ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
    EqOn ξ 1 (tsupport ρ) →
    ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4,
    (∀ l s, Continuous (H l s)) → (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let b := fun (x : E4) =>
      ∑ i : Fin 4, fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x
    let L := fun (l s : Fin 4) (x : E4) => ρ x • H l s x + (if l = s then b x else 0)
    let w := fun (l : Fin 4) (x : E4) => ρ x • v l x
    let p := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, L l s x (ξ x • v s x)
    ContDiff ℝ ∞ b ∧ tsupport b ⊆ tsupport ρ ∧ HasCompactSupport b ∧
    ∀ l, MemLp (f l) 2 (volume.restrict U) ∧
      (eLpNorm (f l) 2 (volume.restrict U)).toReal ≤ C * E ∧
      Function.support (w l) ⊆ tsupport ρ ∧ Function.support (p l) ⊆ tsupport ρ ∧
      MemLp (w l) 2 volume ∧ MemLp (p l) 2 volume ∧
      (eLpNorm (w l) 2 volume).toReal ≤ C * E ∧
      (eLpNorm (p l) 2 volume).toReal ≤ C * E ∧
      weakFirstOrder A (fun _ => 0) (w l) (p l) := one_inhomogeneous_cut_keeps_every_actual_coupled_source

end KnotHolonomy.ProofExecution20261113.OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource
