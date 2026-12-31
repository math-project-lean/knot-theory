import KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsCarryANullPhysicalDefect
import KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
import Mathlib.Tactic.Linarith

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTwoUncutEndsGlueToTheirActualBody
open OriginalTwoCutEndsCarryANullPhysicalDefect
open OriginalAxialCutHasItsPhysicalSixCoordinates
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private split_transport_of_integrable_read from
  KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody
open private cut_memLp bounded_multiplier derivative_bound pack_zero from
  KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalCutTriplesCarryANullPhysicalDefect

universe u

private abbrev Triple := EuclideanSpace ℝ (Fin 3)

/-- The bound for the unsigned multiplier is independent of the index
and of either sequence. No limit for the second sequence is used. -/
private theorem multiplier_limit {B : Type} [MeasurableSpace B]
    {ρ : Measure (ℝ × B)} (χ' : ℝ → ℝ) (hd : Continuous χ')
    (hl : ∀ t ≤ (5 : ℝ) / 4, χ' t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, χ' t = 0)
    (a : ℕ → ℝ × B → Triple) (ha : ∀ n, MemLp (a n) 2 ρ)
    (hlim : Tendsto (fun n => ∫ x, ‖a n x‖ ^ 2 ∂ρ) atTop (𝓝 0)) :
    let E := fun n (x : ℝ × B) => χ' x.1 • a n x
    (∀ n, MemLp (E n) 2 ρ) ∧
    Tendsto (fun n => ∫ x, ‖E n x‖ ^ 2 ∂ρ) atTop (𝓝 0) := by
  intro E
  obtain ⟨L, hL⟩ := derivative_bound 1 (5 / 4) (7 / 4) hd hl hr
  have hb (t : ℝ) : ‖χ' t‖ ≤ L := by simpa only [one_mul] using hL t
  have hE (n : ℕ) : MemLp (E n) 2 ρ := bounded_multiplier (ha n) hd hb
  refine ⟨hE, ?_⟩
  have hup := hlim.const_mul (L ^ 2)
  rw [mul_zero] at hup
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) ?_ hup
  intro n
  rw [← integral_const_mul]
  apply integral_mono (hE n).norm.integrable_sq ((ha n).norm.integrable_sq.const_mul _)
  intro x
  change ‖χ' x.1 • a n x‖ ^ 2 ≤ L ^ 2 * ‖a n x‖ ^ 2
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hb x.1) 2) (sq_nonneg _)

section Coordinates

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)

/-- The inverse coordinate read is only asserted on the pushed measure.
The retraction used to define the cylinder away from valid times need
not preserve the time coordinate there. -/
private theorem read_inverse (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) :
    ∀ᵐ z ∂uncutRealTimeProduct K ν e,
      endTimeProduct K e (endTimeCylinder K e z) = z := by
  obtain ⟨_, hT, _, hMapT, _⟩ := hc
  rw [← hMapT, hT.ae_map_iff]
  apply Eventually.of_forall
  intro w
  rw [endTimeCylinder_endTimeProduct]

/-- Subtract the unweighted physical energy before splitting the integral.
The core then contributes zero and on each end only the product error
remains in the upper bound. -/
private theorem defect_integral_bound
    (hOpen : ∀ e, IsOpen (nativeEndRegion S.completion e))
    (hsep : Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true))
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ∀ e, ActualUncutEndRead S e (c e))
    (χ : ℝ → ℝ) (hrange : ∀ t, χ t ∈ Icc (0 : ℝ) 1) :
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let r := fun e x => (c e (endTimeCylinder K e x)).val
    ∀ (δ : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
      (E : ∀ e, ℝ × EndBase K e → Triple) (D : P → ℝ),
    (∀ e, MemLp (E e) 2 (ρ e)) → Integrable D μ →
    (∀ q ∈ C, D q = 2 * ‖δ q‖ ^ 2) →
    (∀ e, ∀ᵐ x ∂ρ e, D (r e x) =
      2 * ((1 - χ x.1) ^ 2 * ‖δ (r e x)‖ ^ 2 + ‖E e x‖ ^ 2)) →
    (∫ q, D q ∂μ) ≤ 2 * ‖δ‖ ^ 2 +
      (2 * (∫ x, ‖E false x‖ ^ 2 ∂ρ false) +
       2 * (∫ x, ‖E true x‖ ^ 2 ∂ρ true)) := by
  intro P
  let _ : MeasurableSpace P := borel _
  intro μ ρ C r δ E D hE hD hcore htail
  let g := fun q => D q - 2 * ‖δ q‖ ^ 2
  have hδ := (Lp.memLp δ).norm.integrable_sq
  have hg : Integrable g μ := hD.sub (hδ.const_mul 2)
  have hzero (q : P) (hq : q ∈ C) : g q = 0 := sub_eq_zero.mpr (hcore q hq)
  obtain ⟨_, hi, hsplit⟩ :=
    split_transport_of_integrable_read S hOpen hsep c hc g (fun _ => 0)
      (fun e x => g (r e x)) hzero (fun _ => Eventually.of_forall fun _ => rfl) hg
  rw [integral_zero, zero_add] at hsplit
  have hbound (e : Bool) :
      (∫ x, g (r e x) ∂ρ e) ≤ 2 * (∫ x, ‖E e x‖ ^ 2 ∂ρ e) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hi e) ((hE e).norm.integrable_sq.const_mul 2)
    filter_upwards [htail e] with x hx
    have hw : (1 - χ x.1) ^ 2 ≤ 1 := by
      have hz := sub_nonneg.mpr (hrange x.1).2
      have hu : 1 - χ x.1 ≤ 1 := sub_le_self _ (hrange x.1).1
      exact (pow_le_pow_left₀ hz hu 2).trans_eq (one_pow _)
    have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖δ (r e x)‖)
    change D (r e x) - 2 * ‖δ (r e x)‖ ^ 2 ≤ 2 * ‖E e x‖ ^ 2
    rw [hx]
    linarith only [hmul]
  have hsq : (∫ q, ‖δ q‖ ^ 2 ∂μ) = ‖δ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq δ, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => (real_inner_self_eq_norm_sq (δ q)).symm
  have hdiff : (∫ q, D q ∂μ) - 2 * ‖δ‖ ^ 2 = ∫ q, g q ∂μ := by
    unfold g
    rw [integral_sub hD (hδ.const_mul 2), integral_const_mul, hsq]
  rw [add_comm (2 * ‖δ‖ ^ 2), ← sub_le_iff_le_add, hdiff, hsplit]
  exact add_le_add (hbound false) (hbound true)

end Coordinates

/-- Both end fields are formed from the given triples. The physical paste
uses the actual representatives throughout, including its pointwise
values on the core and on every end cylinder. -/
theorem cut_triples_carry_a_null_physical_defect :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let U := EuclideanSpace ℝ (Fin 3)
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    ∀ χ χ' : ℝ → ℝ, Continuous χ → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let six : U → U → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
    let d := fun t => 1 - χ t
    ∀ v : ℕ → Lp V₂ 2 μ,
    ∀ δ : ℕ → Lp V₁ 2 μ, Tendsto δ atTop (𝓝 0) →
    ∀ An Bn Cn : ∀ e, ℕ → ℝ × EndBase K e → U,
    (∀ e n, MemLp (An e n) 2 (ρ e)) →
    (∀ e n, MemLp (Bn e n) 2 (ρ e)) →
    (∀ e n, MemLp (Cn e n) 2 (ρ e)) →
    (∀ e, Tendsto (fun n => ∫ x, ‖An e n x - Cn e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
    let f := fun e n (x : ℝ × EndBase K e) =>
      six (d x.1 • An e n x - (ASDGeometry.endTimeSign e * χ' x.1) • Bn e n x)
        (d x.1 • An e n x)
    let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (An e n x - Cn e n x)
    (∀ e n, MemLp (f e n) 2 (ρ e)) ∧
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) ∧
    (∀ e n, MemLp (E e n) 2 (ρ e)) ∧
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) ∧
    (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) ∧
    ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
      (∀ n, MemLp (u n) 2 μ) ∧
      (∀ n, ∀ q ∈ C, u n q = v n q) ∧
      (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
      (∀ n, Integrable (D n) μ) ∧
      (∀ n q, 0 ≤ D n q) ∧
      Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
      (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
        ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
      (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
        u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
      (∀ n, ∀ᵐ q ∂μ.restrict C, u n q = v n q) ∧
      (∀ n, ∀ᵐ q ∂μ,
        (q ∈ C → u n q = v n q ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
        (∀ e w, q = j e w → u n q = f e n (endTimeProduct K e w) ∧
          D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n q‖ ^ 2 +
            ‖E e n (endTimeProduct K e w)‖ ^ 2))) ∧
      (∀ n e, ∀ᵐ x ∂ρ e, D n (endRead e x) =
        2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2)) ∧
      (∀ n, (∫ q, D n q ∂μ) ≤ 2 * ‖δ n‖ ^ 2 +
        (2 * (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) +
         2 * (∫ x, ‖E true n x‖ ^ 2 ∂ρ true))) := by
  intro K disk ν omega S hS c hc P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ V₂ V₁ U ρ C R j endRead χ χ' hχ hd hrange hl hr six d
    v δ hδ An Bn Cn hAn hBn hCn hAC f E
  have hf (e : Bool) (n : ℕ) : MemLp (f e n) 2 (ρ e) :=
    cut_memLp (μ := endBaseVolume K ν e) (hAn e n) (hBn e n)
      (ASDGeometry.endTimeSign e) (5 / 4) (7 / 4) hχ hd hrange hl hr
  have hf0 (e : Bool) (n : ℕ) (x : ℝ × EndBase K e)
      (hx : (7 : ℝ) / 4 ≤ x.1) : f e n x = 0 := by
    obtain ⟨h1, h0⟩ := hr x.1 hx
    change six ((1 - χ x.1) • An e n x -
      (ASDGeometry.endTimeSign e * χ' x.1) • Bn e n x) ((1 - χ x.1) • An e n x) = 0
    rw [h1, h0, sub_self, mul_zero, zero_smul, zero_smul, sub_zero]
    exact pack_zero
  have hpair (e : Bool) :
      (∀ n, MemLp (E e n) 2 (ρ e)) ∧
      Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0) :=
    multiplier_limit (ρ := ρ e) χ' hd (fun t ht => (hl t ht).2)
      (fun t ht => (hr t ht).2) (fun n x => An e n x - Cn e n x)
      (fun n => (hAn e n).sub (hCn e n)) (hAC e)
  have hE := fun e => (hpair e).1
  have hElim := fun e => (hpair e).2
  have hE0 (e : Bool) (n : ℕ) (x : ℝ × EndBase K e)
      (hx : (7 : ℝ) / 4 ≤ x.1) : E e n x = 0 := by
    change χ' x.1 • (An e n x - Cn e n x) = 0
    rw [(hr x.1 hx).2, zero_smul]
  obtain ⟨u, D, hu, huC, huR, hpres, hread, hD, hpos, hDlim, hDC, hDR, hfar⟩ :=
    two_cut_ends_carry_a_null_physical_defect S hS c hc v f hf hf0 δ hδ
      E hE hElim hE0 χ hχ hrange (fun t ht => (hr t ht).1)
  obtain ⟨hOpen, hsep, _⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  have hC : MeasurableSet C :=
    ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  have hac (n : ℕ) : ∀ᵐ q ∂μ.restrict C, u n q = v n q :=
    (ae_restrict_mem hC).mono (fun q hq => huC n q hq)
  have hproduct (n : ℕ) (e : Bool) :
      ∀ᵐ x ∂ρ e, D n (endRead e x) =
        2 * ((1 - χ x.1) ^ 2 * ‖δ n (endRead e x)‖ ^ 2 + ‖E e n x‖ ^ 2) := by
    filter_upwards [read_inverse S e (c e) (hc e)] with x hx
    have ht : (endTimeCylinder K e x).2.val = x.1 := congrArg Prod.fst hx
    have he := hDR n e (endTimeCylinder K e x)
    rw [ht, hx] at he
    exact he
  refine ⟨hf, hf0, hE, hE0, hElim, u, D, hu, huC, huR, hpres, hread, hD,
    hpos, hDlim, hDC, hDR, hfar, hac, ?_, hproduct, ?_⟩
  · intro n
    apply Eventually.of_forall
    intro q
    refine ⟨fun hq => ⟨huC n q hq, hDC n q hq⟩, ?_⟩
    intro e w heq
    rw [heq]
    exact ⟨huR n e w, hDR n e w⟩
  · intro n
    exact defect_integral_bound S hOpen hsep c hc χ hrange (δ n)
      (fun e => E e n) (D n) (fun e => hE e n) (hD n) (hDC n) (hproduct n)

end KnotHolonomy.ProofExecution20261113.OriginalCutTriplesCarryANullPhysicalDefect
