import KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody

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
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads
  split_actual_body_and_end_measures from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsPreserveTheActualSelfDualPairing

universe u

section Pairings

variable {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure P}

/- A measure-preserving end read need not be injective off the original
   time interval. Pull the integrable pairing through its push-forward. -/
private theorem read_pairing_on_one_region
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} (R : Set P)
    (r : X → P) (hr : MeasurePreserving r ρ (μ.restrict R))
    (J : E ≃ₗᵢ[ℝ] E) (h : P → E) (f : X → E)
    (hpair : Integrable (fun q => inner ℝ (h q) (J (h q))) μ)
    (hf : ∀ᵐ x ∂ρ, h (r x) = f x) :
    Integrable (fun x => inner ℝ (f x) (J (f x))) ρ ∧
    (∫ q in R, inner ℝ (h q) (J (h q)) ∂μ) =
      ∫ x, inner ℝ (f x) (J (f x)) ∂ρ := by
  let g := fun q => inner ℝ (h q) (J (h q))
  let k := fun x => inner ℝ (f x) (J (f x))
  have hR : Integrable g (μ.restrict R) := hpair.integrableOn
  have hrk : g ∘ r =ᵐ[ρ] k := by
    filter_upwards [hf] with x hx
    exact congrArg (fun v => inner ℝ v (J v)) hx
  have hint : Integrable (g ∘ r) ρ := hr.integrable_comp_of_integrable hR
  refine ⟨hint.congr hrk, ?_⟩
  have hm : AEStronglyMeasurable g (Measure.map r ρ) := by
    rw [hr.map_eq]
    exact hR.aestronglyMeasurable
  calc
    (∫ q in R, g q ∂μ) = ∫ q, g q ∂Measure.map r ρ := by rw [hr.map_eq]
    _ = ∫ x, g (r x) ∂ρ := integral_map hr.measurable.aemeasurable hm
    _ = ∫ x, k x ∂ρ := integral_congr_ae hrk

private theorem retained_core_pairing
    (C : Set P) (hC : MeasurableSet C)
    (J : E ≃ₗᵢ[ℝ] E) (Z : Lp E 2 μ) (h : P → E)
    (hself : ∀ᵐ q ∂μ, J (Z q) = Z q)
    (hbody : ∀ q ∈ C, h q = Z q) :
    (∫ q in C, inner ℝ (h q) (J (h q)) ∂μ) =
      ∫ q in C, ‖Z q‖ ^ 2 ∂μ := by
  apply integral_congr_ae
  have hfix : ∀ᵐ q ∂μ.restrict C, J (Z q) = Z q := ae_restrict_of_ae hself
  filter_upwards [ae_restrict_mem hC, hfix] with q hq hJ
  rw [hbody q hq, hJ, real_inner_self_eq_norm_sq]

private theorem integrate_three_pieces
    (C : Set P) (R : Bool → Set P)
    (hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)))
    (g : P → ℝ) (hg : Integrable g μ) :
    (∫ q, g q ∂μ) =
      (∫ q in C, g q ∂μ) +
        ((∫ q in R false, g q ∂μ) + (∫ q in R true, g q ∂μ)) := by
  have hC : Integrable g (μ.restrict C) := hg.integrableOn
  have hL : Integrable g (μ.restrict (R false)) := hg.integrableOn
  have hU : Integrable g (μ.restrict (R true)) := hg.integrableOn
  calc
    (∫ q, g q ∂μ) =
        ∫ q, g q ∂(μ.restrict C + (μ.restrict (R false) + μ.restrict (R true))) :=
      congrArg (fun n => ∫ q, g q ∂n) hμ
    _ = _ := by
      rw [integral_add_measure hC (hL.add_measure hU), integral_add_measure hL hU]

private theorem combine_preserved_pairings
    (C : Set P) (R : Bool → Set P)
    (hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)))
    (Z : Lp E 2 μ) (g : P → ℝ) (hg : Integrable g μ)
    (hbody : (∫ q in C, g q ∂μ) = ∫ q in C, ‖Z q‖ ^ 2 ∂μ)
    (hend : ∀ e, (∫ q in R e, g q ∂μ) = ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) :
    (∫ q, g q ∂μ) = ‖Z‖ ^ 2 ∧ ((∫ q, g q ∂μ) = 0 ↔ Z = 0) := by
  let density := fun q => ‖Z q‖ ^ 2
  have hd : Integrable density μ := (Lp.memLp Z).norm.integrable_sq
  have hsum : (∫ q, g q ∂μ) = ∫ q, density q ∂μ := by
    rw [integrate_three_pieces C R hμ g hg, integrate_three_pieces C R hμ density hd]
    rw [hbody, hend false, hend true]
  have hnorm : (∫ q, density q ∂μ) = ‖Z‖ ^ 2 := by
    calc
      (∫ q, density q ∂μ) = ∫ q, inner ℝ (Z q) (Z q) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => (real_inner_self_eq_norm_sq (Z q)).symm
      _ = inner ℝ Z Z := (L2.inner_def Z Z).symm
      _ = ‖Z‖ ^ 2 := real_inner_self_eq_norm_sq Z
  have heq := hsum.trans hnorm
  refine ⟨heq, ?_⟩
  rw [heq, sq_eq_zero_iff, norm_eq_zero]

/- The quadratic error is the ordinary pairing of the difference with
   itself. The original measure-preserving map suffices here too. -/
private theorem error_on_one_region
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} (R : Set P)
    (r : X → P) (hr : MeasurePreserving r ρ (μ.restrict R))
    (u h : P → E) (f : X → E) (hu : MemLp u 2 μ) (hh : MemLp h 2 μ)
    (hf : ∀ᵐ x ∂ρ, h (r x) = f x) :
    Integrable (fun x => ‖u (r x) - f x‖ ^ 2) ρ ∧
    (∫ q in R, ‖u q - h q‖ ^ 2 ∂μ) =
      ∫ x, ‖u (r x) - f x‖ ^ 2 ∂ρ := by
  let I := LinearIsometryEquiv.refl ℝ E
  let g := fun q => u q - h q
  let k := fun x => u (r x) - f x
  have hdiff : MemLp g 2 μ := hu.sub hh
  have hsq : Integrable (fun q => inner ℝ (g q) (I (g q))) μ := by
    change Integrable (fun q => inner ℝ (g q) (g q)) μ
    simp only [real_inner_self_eq_norm_sq]
    exact hdiff.norm.integrable_sq
  have hval : ∀ᵐ x ∂ρ, g (r x) = k x := by
    filter_upwards [hf] with x hx
    exact congrArg (fun v => u (r x) - v) hx
  have hp := read_pairing_on_one_region R r hr I g k hsq hval
  have hI (x : E) : I x = x := rfl
  simpa only [hI, real_inner_self_eq_norm_sq] using hp

private theorem distance_sq_from_representatives
    (u h : P → E) (hu : MemLp u 2 μ) (hh : MemLp h 2 μ) :
    (∫ q, ‖u q - h q‖ ^ 2 ∂μ) = dist (hu.toLp u) (hh.toLp h) ^ 2 := by
  let U := hu.toLp u
  let H := hh.toLp h
  have hdiff : ∀ᵐ q ∂μ, (U - H) q = u q - h q := by
    filter_upwards [Lp.coeFn_sub U H, hu.coeFn_toLp, hh.coeFn_toLp] with q hq hU hH
    exact hq.trans (congrArg₂ (fun x y : E => x - y) hU hH)
  calc
    (∫ q, ‖u q - h q‖ ^ 2 ∂μ) =
        ∫ q, inner ℝ ((U - H) q) ((U - H) q) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hdiff] with q hq
      rw [hq, real_inner_self_eq_norm_sq]
    _ = inner ℝ (U - H) (U - H) := (L2.inner_def _ _).symm
    _ = dist U H ^ 2 := by rw [real_inner_self_eq_norm_sq, dist_eq_norm]

private theorem pairing_from_representative
    (J : E →L[ℝ] E) (u : P → E) (hu : MemLp u 2 μ) :
    (∫ q, inner ℝ (u q) (J (u q)) ∂μ) =
      inner ℝ (hu.toLp u) (J.compLpL 2 μ (hu.toLp u)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, J.coeFn_compLpL (hu.toLp u)] with q hq hJ
  exact congrArg₂ (inner ℝ) hq.symm (hJ.trans (congrArg J hq)).symm

private theorem pairing_limit_of_error_limit
    (J : E ≃ₗᵢ[ℝ] E) (h : P → E) (hh : MemLp h 2 μ)
    (u : ℕ → P → E) (hu : ∀ n, MemLp (u n) 2 μ)
    (herr : Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
      atTop (𝓝 (∫ q, inner ℝ (h q) (J (h q)) ∂μ)) := by
  let U := fun n => (hu n).toLp (u n)
  let H := hh.toLp h
  let L : E →L[ℝ] E := J.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : Tendsto (fun n => dist (U n) H ^ 2) atTop (𝓝 0) :=
    herr.congr' (Eventually.of_forall fun n =>
      distance_sq_from_representatives (u n) h (hu n) hh)
  have hU : Tendsto U atTop (𝓝 H) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hd.sqrt
  have hL : Tendsto (fun n => L.compLpL 2 μ (U n)) atTop (𝓝 (L.compLpL 2 μ H)) :=
    ((L.compLpL 2 μ).continuous.tendsto H).comp hU
  have hi : Tendsto (fun n => inner ℝ (U n) (L.compLpL 2 μ (U n))) atTop
      (𝓝 (inner ℝ H (L.compLpL 2 μ H))) := hU.inner hL
  have heq : (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = inner ℝ H (L.compLpL 2 μ H) :=
    pairing_from_representative L h hh
  rw [heq]
  exact hi.congr' (Eventually.of_forall fun n =>
    (pairing_from_representative L (u n) (hu n)).symm)

end Pairings

/-- The original geometry supplies the two end charts. Every choice satisfying
the same uncut read conditions can be used, so the end fields and the signed
frame can be constructed using those very charts before gluing. -/
theorem two_cut_ends_preserve_the_actual_self_dual_pairing :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    (∀ e, IsOpen (nativeEndRegion S.completion e)) ∧
    Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true) ∧
    (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ∀ e, ActualUncutEndRead S e (c e)) ∧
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
    ∀ Z : Lp V₂ 2 μ, (∀ᵐ q ∂μ, J (Z q) = Z q) →
    let z : P → V₂ := Z
    ∀ f : ∀ e, ℝ × EndBase K e → V₂, (∀ e, MemLp (f e) 2 (ρ e)) →
    (∀ e (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e x = 0) →
    (∀ e, (∫ x, inner ℝ (f e x) (J (f e x)) ∂ρ e) =
      ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) →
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
            ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
      (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
      (∀ e, Integrable (fun x => inner ℝ (f e x) (J (f e x))) (ρ e) ∧
        (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
          ∫ x, inner ℝ (f e x) (J (f e x)) ∂ρ e) ∧
      Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
      (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
      ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
      (∀ u : P → V₂, MemLp u 2 μ →
        let d := fun q => ‖u q - h q‖ ^ 2
        let dC := fun q => ‖u q - Z q‖ ^ 2
        let dR := fun e (x : ℝ × EndBase K e) => ‖u (endRead e x) - f e x‖ ^ 2
        Integrable d μ ∧ Integrable dC (μ.restrict C) ∧
        (∀ e, Integrable (dR e) (ρ e)) ∧
        (∫ q, d q ∂μ) = (∫ q in C, dC q ∂μ) +
          ((∫ x, dR false x ∂ρ false) + (∫ x, dR true x ∂ρ true))) ∧
      (∀ u : ℕ → P → V₂, (∀ n, MemLp (u n) 2 μ) →
        Tendsto (fun n => ∫ q in C, ‖u n q - Z q‖ ^ 2 ∂μ) atTop (𝓝 0) →
        (∀ e, Tendsto (fun n => ∫ x, ‖u n (endRead e x) - f e x‖ ^ 2 ∂ρ e)
          atTop (𝓝 0)) →
        Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
          atTop (𝓝 (‖Z‖ ^ 2))) := by
  intro K disk ν omega S hS
  obtain ⟨hOpen, hsep, hcharts⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  refine ⟨hOpen, hsep, hcharts, ?_⟩
  intro c hc P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ ρ C R j endRead V₂ perm J Z hself z f hf hzero henergy
  have hz : MemLp z 2 μ := Lp.memLp Z
  obtain ⟨h, hh, hbody, hpoint, hpres, hread, hmixed, hsplit⟩ :=
    two_uncut_ends_glue_to_their_actual_body S hOpen hsep c hc z hz f hf
  have hfar (e : Bool) (w : NativeEndCylinder K e) (ht : (7 : ℝ) / 4 ≤ w.2.val) :
      h (j e w) = 0 := by
    calc
      h (j e w) = f e (endTimeProduct K e w) := hpoint e w
      _ = 0 := hzero e (endTimeProduct K e w) ht
  let g := fun q => inner ℝ (h q) (J (h q))
  have hg : Integrable g μ := hmixed h hh
  have hC : MeasurableSet C :=
    ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  have hretained : (∫ q in C, g q ∂μ) = ∫ q in C, ‖Z q‖ ^ 2 ∂μ :=
    retained_core_pairing C hC J Z h hself hbody
  have htail (e : Bool) :
      Integrable (fun x => inner ℝ (f e x) (J (f e x))) (ρ e) ∧
      (∫ q in R e, g q ∂μ) = ∫ x, inner ℝ (f e x) (J (f e x)) ∂ρ e :=
    read_pairing_on_one_region (R e) (endRead e) (hpres e) J h (f e) hg (hread e)
  have hphysical (e : Bool) :
      (∫ q in R e, g q ∂μ) = ∫ q in R e, ‖Z q‖ ^ 2 ∂μ :=
    (htail e).2.trans (henergy e)
  have hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) :=
    split_actual_body_and_end_measures S hOpen hsep
  obtain ⟨htotal, hvanish⟩ :=
    combine_preserved_pairings C R hμ Z g hg hretained hphysical
  have herror (u : P → V₂) (hu : MemLp u 2 μ) :
      let d := fun q => ‖u q - h q‖ ^ 2
      let dC := fun q => ‖u q - Z q‖ ^ 2
      let dR := fun e (x : ℝ × EndBase K e) => ‖u (endRead e x) - f e x‖ ^ 2
      Integrable d μ ∧ Integrable dC (μ.restrict C) ∧
      (∀ e, Integrable (dR e) (ρ e)) ∧
      (∫ q, d q ∂μ) = (∫ q in C, dC q ∂μ) +
        ((∫ x, dR false x ∂ρ false) + (∫ x, dR true x ∂ρ true)) := by
    intro d dC dR
    have hd : Integrable d μ := (hu.sub hh).norm.integrable_sq
    have hdC : d =ᵐ[μ.restrict C] dC := by
      filter_upwards [ae_restrict_mem hC] with q hq
      exact congrArg (fun v => ‖u q - v‖ ^ 2) (hbody q hq)
    have hdR (e : Bool) : Integrable (dR e) (ρ e) ∧
        (∫ q in R e, d q ∂μ) = ∫ x, dR e x ∂ρ e :=
      error_on_one_region (R e) (endRead e) (hpres e) u h (f e) hu hh (hread e)
    have hdc : Integrable d (μ.restrict C) := hd.integrableOn
    refine ⟨hd, hdc.congr hdC, fun e => (hdR e).1, ?_⟩
    rw [integrate_three_pieces C R hμ d hd, integral_congr_ae hdC,
      (hdR false).2, (hdR true).2]
  refine ⟨h, hh, hbody, hpoint, hpres, hread, hmixed, hsplit,
    hfar, htail, hg, htotal, hvanish, herror, ?_⟩
  intro u hu hcoreLimit hendLimit
  have herr : Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsum := hcoreLimit.add ((hendLimit false).add (hendLimit true))
    rw [zero_add, zero_add] at hsum
    exact hsum.congr' (Eventually.of_forall fun n =>
      (herror (u n) (hu n)).2.2.2.symm)
  refine ⟨herr, ?_⟩
  rw [← htotal]
  exact pairing_limit_of_error_limit J h hh u hu herr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    (∀ e, IsOpen (nativeEndRegion S.completion e)) ∧
    Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true) ∧
    (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ∀ e, ActualUncutEndRead S e (c e)) ∧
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
    ∀ Z : Lp V₂ 2 μ, (∀ᵐ q ∂μ, J (Z q) = Z q) →
    let z : P → V₂ := Z
    ∀ f : ∀ e, ℝ × EndBase K e → V₂, (∀ e, MemLp (f e) 2 (ρ e)) →
    (∀ e (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e x = 0) →
    (∀ e, (∫ x, inner ℝ (f e x) (J (f e x)) ∂ρ e) =
      ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) →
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
            ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
      (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
      (∀ e, Integrable (fun x => inner ℝ (f e x) (J (f e x))) (ρ e) ∧
        (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
          ∫ x, inner ℝ (f e x) (J (f e x)) ∂ρ e) ∧
      Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
      (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
      ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
      (∀ u : P → V₂, MemLp u 2 μ →
        let d := fun q => ‖u q - h q‖ ^ 2
        let dC := fun q => ‖u q - Z q‖ ^ 2
        let dR := fun e (x : ℝ × EndBase K e) => ‖u (endRead e x) - f e x‖ ^ 2
        Integrable d μ ∧ Integrable dC (μ.restrict C) ∧
        (∀ e, Integrable (dR e) (ρ e)) ∧
        (∫ q, d q ∂μ) = (∫ q in C, dC q ∂μ) +
          ((∫ x, dR false x ∂ρ false) + (∫ x, dR true x ∂ρ true))) ∧
      (∀ u : ℕ → P → V₂, (∀ n, MemLp (u n) 2 μ) →
        Tendsto (fun n => ∫ q in C, ‖u n q - Z q‖ ^ 2 ∂μ) atTop (𝓝 0) →
        (∀ e, Tendsto (fun n => ∫ x, ‖u n (endRead e x) - f e x‖ ^ 2 ∂ρ e)
          atTop (𝓝 0)) →
        Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
          atTop (𝓝 (‖Z‖ ^ 2))) := two_cut_ends_preserve_the_actual_self_dual_pairing.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsPreserveTheActualSelfDualPairing
