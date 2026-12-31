import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace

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
open private split_actual_body_and_end_measures uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody

universe u

private theorem join_two_L2_measures {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {m n : Measure X} {h : X → E}
    (hm : MemLp h 2 m) (hn : MemLp h 2 n) :
    MemLp h 2 (m + n) := by
  have ha := hm.aestronglyMeasurable.add_measure hn.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  exact hm.norm.integrable_sq.add_measure hn.norm.integrable_sq

private theorem integrable_mixed_pairing {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Measure X} {h a : X → E} (J : E ≃ₗᵢ[ℝ] E)
    (hh : MemLp h 2 m) (ha : MemLp a 2 m) :
    Integrable (fun q => inner ℝ (h q) (J (a q))) m := by
  have hb : MemLp (fun q => J (a q)) 2 m :=
    J.isometry.lipschitzWith.comp_memLp (map_zero J) ha
  have hi := L2.integrable_inner (𝕜 := ℝ) (hh.toLp h) (hb.toLp (fun q => J (a q)))
  apply hi.congr
  filter_upwards [hh.coeFn_toLp, hb.coeFn_toLp] with q hq bq
  exact congrArg₂ (inner ℝ) hq bq

/- The choice of values outside the two ends is fixed pointwise. No
   measurable representative is selected when defining the pasted map. -/
private theorem paste_on_disjoint_images {P E : Type*} {W : Bool → Type*}
    (R : Bool → Set P) (hsep : Disjoint (R false) (R true))
    (c : ∀ e, W e ≃ ↥(R e)) (z : P → E) (b : ∀ e, W e → E) :
    ∃ h : P → E, (∀ q ∈ (R false ∪ R true)ᶜ, h q = z q) ∧
      (∀ e w, h (c e w).val = b e w) := by
  classical
  let h := fun q : P =>
    if hL : q ∈ R false then b false ((c false).symm ⟨q, hL⟩)
    else if hU : q ∈ R true then b true ((c true).symm ⟨q, hU⟩)
    else z q
  refine ⟨h, ?_, ?_⟩
  · intro q hq
    have hL : q ∉ R false := fun hq' => hq (Or.inl hq')
    have hU : q ∉ R true := fun hq' => hq (Or.inr hq')
    simp only [h, dite_eq_right hL, dite_eq_right hU]
  · intro e w
    cases e with
    | false =>
      have hL := (c false w).property
      simp only [h, dite_eq_left hL, Subtype.coe_eta, Equiv.symm_apply_apply]
    | true =>
      have hU := (c true w).property
      have hL : (c true w).val ∉ R false := fun hq => Set.disjoint_left.mp hsep hq hU
      simp only [h, dite_eq_right hL, dite_eq_left hU, Subtype.coe_eta, Equiv.symm_apply_apply]

private theorem measurable_time_cylinder (K : Representative) (e : Bool) :
    Measurable (endTimeCylinder K e) := by
  let T : ℝ → NativeEndTime := fun t => if ht : 1 < t then ⟨t, ht⟩ else ⟨2, by norm_num⟩
  have hT : Measurable T := by
    have hm : Measurable (fun t : ↥(Ioi (1 : ℝ)) => (t : NativeEndTime)) := measurable_id
    have hc : Measurable (fun _ : ↥((Ioi (1 : ℝ))ᶜ : Set ℝ) =>
        (⟨2, by norm_num⟩ : NativeEndTime)) := measurable_const
    exact hm.dite hc measurableSet_Ioi
  exact measurable_snd.prodMk (hT.comp measurable_fst)

section Coordinates

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)

private theorem transport_one_pasted_end (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    {E : Type*} [NormedAddCommGroup E]
    (h : NativeP S → E) (f : ℝ × EndBase K e → E)
    (hf : MemLp f 2 (uncutRealTimeProduct K ν e))
    (hval : ∀ w, h (c w).val = f (endTimeProduct K e w)) :
    letI : MeasurableSpace (NativeP S) := borel _
    let read := fun x => (c (endTimeCylinder K e x)).val
    let m := S.measure.restrict (nativeEndRegion S.completion e)
    let ρ := uncutRealTimeProduct K ν e
    MemLp h 2 m ∧ MeasurePreserving read ρ m ∧ (∀ᵐ x ∂ρ, h (read x) = f x) := by
  let _ : MeasurableSpace (NativeP S) := borel _
  let read := fun x => (c (endTimeCylinder K e x)).val
  let j := fun w => (c w).val
  let T := endTimeProduct K e
  obtain ⟨_, hT, hj, hMapT, hMapJ⟩ := hc
  have hinv : read ∘ T = j := by
    funext w
    change (c (endTimeCylinder K e (endTimeProduct K e w))).val = (c w).val
    rw [endTimeCylinder_endTimeProduct]
  have hread : Measurable read := hj.measurable.comp (measurable_time_cylinder K e)
  refine ⟨?_, ⟨hread, ?_⟩, ?_⟩
  · rw [← hMapJ, hj.memLp_map_measure_iff]
    rw [← hMapT, hT.memLp_map_measure_iff] at hf
    exact hf.ae_eq (Eventually.of_forall fun w => (hval w).symm)
  · rw [← hMapT, Measure.map_map hread hT.measurable]
    change Measure.map (read ∘ T) _ = _
    rw [hinv]
    exact hMapJ
  · rw [← hMapT, hT.ae_map_iff]
    exact Eventually.of_forall fun w => (congrArg h (congrFun hinv w)).trans (hval w)

private theorem split_transport_of_integrable_read
    (hOpen : ∀ e, IsOpen (nativeEndRegion S.completion e))
    (hsep : Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true))
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ∀ e, ActualUncutEndRead S e (c e))
    (g b : NativeP S → ℝ) (r : ∀ e, ℝ × EndBase K e → ℝ)
    (hbody : ∀ q ∈ nativeCore S.completion, g q = b q)
    (htail : ∀ e, ∀ᵐ x ∂uncutRealTimeProduct K ν e,
      g (c e (endTimeCylinder K e x)).val = r e x) :
    letI : MeasurableSpace (NativeP S) := borel _
    let ρ := uncutRealTimeProduct K ν
    Integrable g S.measure →
    Integrable b (S.measure.restrict (nativeCore S.completion)) ∧
    (∀ e, Integrable (r e) (ρ e)) ∧
    (∫ q, g q ∂S.measure) =
      (∫ q in nativeCore S.completion, b q ∂S.measure) +
      ((∫ x, r false x ∂ρ false) + (∫ x, r true x ∂ρ true)) := by
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro ρ hg
  let C := nativeCore S.completion
  let R := nativeEndRegion S.completion
  let m := S.measure
  have hC : MeasurableSet C :=
    ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  have hgb : g =ᵐ[m.restrict C] b :=
    (ae_restrict_mem hC).mono (fun q hq => hbody q hq)
  have hEnd (e : Bool) : Integrable (r e) (ρ e) ∧
      (∫ q in R e, g q ∂m) = ∫ x, r e x ∂ρ e := by
    obtain ⟨hi, heq⟩ := uncut_signed_curvature_transport S e (c e) (hc e) g hg
    exact ⟨hi.congr (htail e), heq.trans (integral_congr_ae (htail e))⟩
  have hCore : Integrable g (m.restrict C) := hg.integrableOn
  have hL : Integrable g (m.restrict (R false)) := hg.integrableOn
  have hU : Integrable g (m.restrict (R true)) := hg.integrableOn
  refine ⟨hCore.congr hgb, fun e => (hEnd e).1, ?_⟩
  calc
    (∫ q, g q ∂S.measure) =
        ∫ q, g q ∂(m.restrict C + (m.restrict (R false) + m.restrict (R true))) :=
      congrArg (fun n => ∫ q, g q ∂n) (split_actual_body_and_end_measures S hOpen hsep)
    _ = (∫ q in C, g q ∂m) +
        ((∫ q in R false, g q ∂m) + (∫ q in R true, g q ∂m)) := by
      rw [integral_add_measure hCore (hL.add_measure hU), integral_add_measure hL hU]
    _ = _ := by rw [integral_congr_ae hgb, (hEnd false).2, (hEnd true).2]

end Coordinates

/-- Paste the two prescribed representatives on the original physical ends.
The test field is evaluated on the same points through the actual end maps. -/
theorem two_uncut_ends_glue_to_their_actual_body :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    (∀ e, IsOpen (nativeEndRegion S.completion e)) →
    Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true) →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    ∀ z : P → V₂, MemLp z 2 μ →
    ∀ f : ∀ e, ℝ × EndBase K e → V₂, (∀ e, MemLp (f e) 2 (ρ e)) →
    ∃ h : P → V₂,
      MemLp h 2 μ ∧
      (∀ q ∈ C, h q = z q) ∧
      (∀ e w, h (j e w) = f e (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = f e x) ∧
      (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
      (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
        let body := fun q => inner ℝ (z q) (J (a q))
        let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (f e x) (J (a (endRead e x)))
        Integrable body (μ.restrict C) ∧
        (∀ e, Integrable (tail e) (ρ e)) ∧
        (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
          (∫ q in C, body q ∂μ) +
            ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) := by
  intro K disk ν omega S hOpen hsep c hc P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ ρ C R j endRead V₂ perm J z hz f hf
  obtain ⟨h, hbody, hval⟩ :=
    paste_on_disjoint_images R hsep (fun e => (c e).toEquiv) z
      (fun e w => f e (endTimeProduct K e w))
  have hpoint (e : Bool) (w : NativeEndCylinder K e) :
      h (j e w) = f e (endTimeProduct K e w) := hval e w
  have htransport (e : Bool) :
      MemLp h 2 (μ.restrict (R e)) ∧
      MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e)) ∧
      (∀ᵐ x ∂ρ e, h (endRead e x) = f e x) :=
    transport_one_pasted_end S e (c e) (hc e) h (f e) (hf e) (hpoint e)
  have hC : MeasurableSet C :=
    ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  have hbodyL2 : MemLp h 2 (μ.restrict C) := by
    apply (hz.restrict C).ae_eq
    filter_upwards [ae_restrict_mem hC] with q hq
    exact (hbody q hq).symm
  have hL2 : MemLp h 2 μ := by
    have hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) :=
      split_actual_body_and_end_measures S hOpen hsep
    rw [hμ]
    exact join_two_L2_measures hbodyL2
      (join_two_L2_measures (htransport false).1 (htransport true).1)
  refine ⟨h, hL2, hbody, hpoint, fun e => (htransport e).2.1,
    fun e => (htransport e).2.2, fun _ ha => integrable_mixed_pairing J hL2 ha, ?_⟩
  intro a ha body tail
  refine split_transport_of_integrable_read S hOpen hsep c hc
    (fun q => inner ℝ (h q) (J (a q))) body tail ?_ ?_ ha
  · intro q hq
    exact congrArg (fun v => inner ℝ v (J (a q))) (hbody q hq)
  · intro e
    filter_upwards [(htransport e).2.2] with x hx
    exact congrArg (fun v => inner ℝ v (J (a (endRead e x)))) hx

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    (∀ e, IsOpen (nativeEndRegion S.completion e)) →
    Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true) →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    ∀ z : P → V₂, MemLp z 2 μ →
    ∀ f : ∀ e, ℝ × EndBase K e → V₂, (∀ e, MemLp (f e) 2 (ρ e)) →
    ∃ h : P → V₂,
      MemLp h 2 μ ∧
      (∀ q ∈ C, h q = z q) ∧
      (∀ e w, h (j e w) = f e (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = f e x) ∧
      (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
      (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
        let body := fun q => inner ℝ (z q) (J (a q))
        let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (f e x) (J (a (endRead e x)))
        Integrable body (μ.restrict C) ∧
        (∀ e, Integrable (tail e) (ρ e)) ∧
        (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
          (∫ q in C, body q ∂μ) +
            ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) := two_uncut_ends_glue_to_their_actual_body.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody
