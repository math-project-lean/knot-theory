import KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph
import Mathlib.MeasureTheory.Function.Holder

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

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTimeRowHasAllItsMultipliersOnOneDomain

universe u

private abbrev E := Quaternion ℝ
private abbrev F := PiLp 2 (fun _ : Fin 4 => E)

private def good (η h : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt η (h t) t) ∧ Continuous h

private theorem smooth {η h : ℝ → ℝ} (g : good η h) : ContDiff ℝ 1 η := by
  have e : deriv η = h := funext fun t => (g.1 t).deriv
  exact contDiff_one_iff_deriv.mpr
    ⟨fun t => (g.1 t).differentiableAt, by rw [e]; exact g.2⟩

private theorem unit_good : good (fun _ => 1) (fun _ => 0) :=
  ⟨fun t => hasDerivAt_const t (1 : ℝ), continuous_const⟩

private theorem product_good {η h ξ k : ℝ → ℝ} (g : good η h) (f : good ξ k) :
    good (fun t => η t * ξ t) (fun t => h t * ξ t + η t * k t) :=
  ⟨fun t => (g.1 t).mul (f.1 t),
    (g.2.mul (smooth f).continuous).add ((smooth g).continuous.mul f.2)⟩

private def insertTime (x : E) : F := PiLp.single 2 0 x

private theorem insertTime_apply (x : E) (i : Fin 4) :
    insertTime x i = if i = 0 then x else 0 := by
  unfold insertTime
  rw [PiLp.single_apply]

private theorem insertTime_cont : Continuous insertTime := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => E)).comp
    (f := fun x : E => (insertTime x).ofLp) ?_
  apply continuous_pi
  intro i
  change Continuous fun x : E => insertTime x i
  by_cases hi : i = 0
  · simp only [insertTime_apply, hi, ↓reduceIte]
    exact continuous_id
  · simpa only [insertTime_apply, hi, ↓reduceIte] using
      (continuous_const : Continuous fun _ : E => (0 : E))

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {a b : ℝ}

private abbrev slab (μ : Measure X) (a b : ℝ) :=
  (volume.restrict (Icc a b)).prod μ

private abbrev Graph (μ : Measure X) (a b : ℝ) :=
  WithLp 2 (Lp E 2 (slab μ a b) × Lp F 2 (slab μ a b))

private theorem time_bound (μ : Measure X) [SigmaFinite μ] (a b : ℝ)
    {η : ℝ → ℝ} (hc : Continuous η) :
    MemLp (fun p : ℝ × X => η p.1) ⊤ (slab μ a b) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hc.continuousOn
  have ht : ∀ᵐ p ∂slab μ a b, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  apply memLp_top_of_bound (hc.measurable.comp measurable_fst).aestronglyMeasurable C
  filter_upwards [ht] with p hp
  exact hC p.1 hp

private theorem inserted_mem (q : Graph μ a b) :
    MemLp (fun p => insertTime (q.fst p)) 2 (slab μ a b) := by
  apply (Lp.memLp q.fst).of_le
  · exact insertTime_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable q.fst)
  · filter_upwards with p
    simp [insertTime]

private def represents (η h : ℝ → ℝ) (q r : Graph μ a b) : Prop :=
  ∀ᵐ p ∂slab μ a b,
    r.fst p = η p.1 • q.fst p ∧
    ∀ i : Fin 4, r.snd p i = η p.1 • q.snd p i +
      if i = 0 then h p.1 • q.fst p else 0

private theorem exists_action [SigmaFinite μ] {η h : ℝ → ℝ} (g : good η h) (q : Graph μ a b) :
    ∃ r : Graph μ a b, represents η h q r := by
  let v := fun p : ℝ × X => η p.1 • q.fst p
  let D := fun p : ℝ × X => η p.1 • q.snd p + h p.1 • insertTime (q.fst p)
  have hm := time_bound μ a b (smooth g).continuous
  have hn := time_bound μ a b g.2
  have hv : MemLp v 2 (slab μ a b) := hm.smul (r := 2) (Lp.memLp q.fst)
  have hd : MemLp D 2 (slab μ a b) :=
    (hm.smul (r := 2) (Lp.memLp q.snd)).add (hn.smul (r := 2) (inserted_mem q))
  refine ⟨WithLp.toLp 2 (hv.toLp v, hd.toLp D), ?_⟩
  unfold represents
  filter_upwards [hv.coeFn_toLp, hd.coeFn_toLp] with p hp hD
  refine ⟨hp, ?_⟩
  intro i
  change hd.toLp D p i = _
  rw [show hd.toLp D p = D p from hD]
  change η p.1 • q.snd p i + h p.1 • insertTime (q.fst p) i = _
  rw [insertTime_apply]
  by_cases hi : i = 0 <;> simp [hi]

private theorem graph_ext {q r : Graph μ a b}
    (h : ∀ᵐ p ∂slab μ a b, q.fst p = r.fst p ∧ ∀ i, q.snd p i = r.snd p i) :
    q = r := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact Lp.ext (h.mono fun _ hp => hp.1)
  · exact Lp.ext (h.mono fun _ hp => PiLp.ext hp.2)

private theorem unique_action {η h : ℝ → ℝ} {q r s : Graph μ a b}
    (hr : represents η h q r) (hs : represents η h q s) : r = s := by
  apply graph_ext
  unfold represents at hr hs
  filter_upwards [hr, hs] with p hp hp'
  exact ⟨hp.1.trans hp'.1.symm, fun i => (hp.2 i).trans (hp'.2 i).symm⟩

private theorem graph_add (q r : Graph μ a b) :
    ∀ᵐ p ∂slab μ a b,
      (q + r).fst p = q.fst p + r.fst p ∧
      ∀ i, (q + r).snd p i = q.snd p i + r.snd p i := by
  filter_upwards [Lp.coeFn_add q.fst r.fst, Lp.coeFn_add q.snd r.snd] with p hv hd
  exact ⟨hv, fun i => congrArg (fun x : F => x i) hd⟩

private theorem graph_scale (c : ℝ) (q : Graph μ a b) :
    ∀ᵐ p ∂slab μ a b,
      (c • q).fst p = c • q.fst p ∧
      ∀ i, (c • q).snd p i = c • q.snd p i := by
  filter_upwards [Lp.coeFn_smul c q.fst, Lp.coeFn_smul c q.snd] with p hv hd
  exact ⟨hv, fun i => congrArg (fun x : F => x i) hd⟩

private theorem represents_add {η h : ℝ → ℝ} {q r u v : Graph μ a b}
    (hu : represents η h q u) (hv : represents η h r v) :
    represents η h (q + r) (u + v) := by
  unfold represents at *
  filter_upwards [hu, hv, graph_add q r, graph_add u v] with p hp hr hin hout
  constructor
  · rw [hout.1, hp.1, hr.1, hin.1, smul_add]
  · intro i
    rw [hout.2 i, hp.2 i, hr.2 i, hin.2 i, hin.1, smul_add]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, smul_add]
      abel
    · simp [hi]

private theorem represents_scale {η h : ℝ → ℝ} {q u : Graph μ a b}
    (c : ℝ) (hu : represents η h q u) :
    represents η h (c • q) (c • u) := by
  unfold represents at *
  filter_upwards [hu, graph_scale c q, graph_scale c u] with p hp hin hout
  constructor
  · rw [hout.1, hp.1, hin.1, smul_comm c]
  · intro i
    rw [hout.2 i, hp.2 i, hin.2 i, hin.1, smul_add, smul_comm c (η p.1)]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, smul_comm c (h p.1)]
    · simp [hi]

private def goodMap (μ : Measure X) [SigmaFinite μ] (a b : ℝ) {η h : ℝ → ℝ} (g : good η h) :
    Graph μ a b →ₗ[ℝ] Graph μ a b where
  toFun q := (exists_action g q).choose
  map_add' q r := unique_action (exists_action g (q + r)).choose_spec
    (represents_add (exists_action g q).choose_spec (exists_action g r).choose_spec)
  map_smul' c q := unique_action (exists_action g (c • q)).choose_spec
    (represents_scale c (exists_action g q).choose_spec)

private def action (μ : Measure X) [SigmaFinite μ] (a b : ℝ) (η h : ℝ → ℝ) :
    Graph μ a b →ₗ[ℝ] Graph μ a b :=
  if g : good η h then goodMap μ a b g else 0

private theorem action_spec [SigmaFinite μ] {η h : ℝ → ℝ} (g : good η h) (q : Graph μ a b) :
    represents η h q (action μ a b η h q) := by
  unfold action
  rw [dite_eq_left g]
  exact (exists_action g q).choose_spec

private theorem action_unit [SigmaFinite μ] (q : Graph μ a b) :
    action μ a b (fun _ => 1) (fun _ => 0) q = q := by
  apply unique_action (action_spec unit_good q)
  unfold represents
  filter_upwards with p
  simp

private theorem time_comp (η h ξ k : ℝ) (x d : E) :
    η • (ξ • d + k • x) + h • (ξ • x) =
      (η * ξ) • d + (h * ξ + η * k) • x := by
  rw [smul_add, add_smul, smul_smul, smul_smul, smul_smul]
  abel

private theorem compose_representatives {η h ξ k : ℝ → ℝ} {q r s : Graph μ a b}
    (hr : represents ξ k q r) (hs : represents η h r s) :
    represents (fun t => η t * ξ t) (fun t => h t * ξ t + η t * k t) q s := by
  unfold represents at *
  filter_upwards [hr, hs] with p hp hp'
  constructor
  · rw [hp'.1, hp.1, smul_smul]
  · intro i
    rw [hp'.2 i, hp.2 i, hp.1]
    by_cases hi : i = 0
    · subst i
      simp only [↓reduceIte]
      exact time_comp _ _ _ _ _ _
    · simp [hi, smul_smul]

private theorem action_comp [SigmaFinite μ] {η h ξ k : ℝ → ℝ} (g : good η h) (f : good ξ k)
    (q : Graph μ a b) :
    action μ a b η h (action μ a b ξ k q) =
      action μ a b (fun t => η t * ξ t) (fun t => h t * ξ t + η t * k t) q :=
  unique_action
    (compose_representatives (action_spec f q) (action_spec g _))
    (action_spec (product_good g f) q)

private def entry (C : Matrix2) : E :=
  ⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩

private def row (B A : Matrix2) (x d : E) : E :=
  d + entry B * x - x * entry A

private theorem product_row (B A : Matrix2) (x d : E) (η h : ℝ) :
    η • row B A x d + h • x = row B A (η • x) (η • d + h • x) := by
  unfold row
  rw [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
  abel

private theorem line_product {η h : ℝ → ℝ} (g : good η h)
    {U : ℝ → E} (hU : ContDiff ℝ 1 U) (t : ℝ) (B A : Matrix2) :
    η t • row B A (U t) (deriv U t) + h t • U t =
      row B A ((η • U) t) (deriv (η • U) t) := by
  have hd : HasDerivAt U (deriv U t) t :=
    (hU.differentiable (by decide) t).hasDerivAt
  rw [((g.1 t).smul hd).deriv]
  exact product_row _ _ _ _ _ _

private def test (B A : ℝ × X → Matrix2) (q : Graph μ a b) : Prop :=
  ∀ᵐ y ∂μ, ∃ U : ℝ → E,
    ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      U t = q.fst (t, y) ∧
      q.snd (t, y) 0 = row (B (t, y)) (A (t, y)) (U t) (deriv U t)

variable [SigmaFinite μ]

private theorem on_lines {P : ℝ × X → Prop}
    (hp : ∀ᵐ p ∂slab μ a b, P p) :
    ∀ᵐ y ∂μ, ∀ᵐ t ∂volume.restrict (Icc a b), P (t, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ)
      (ν := volume.restrict (Icc a b))).quasiMeasurePreserving.ae hp)

private theorem preserve_test (B A : ℝ × X → Matrix2)
    {η h : ℝ → ℝ} (g : good η h) {q r : Graph μ a b}
    (hr : represents η h q r) (hq : test B A q) : test B A r := by
  unfold test at hq ⊢
  unfold represents at hr
  filter_upwards [hq, on_lines hr] with y hy hy'
  obtain ⟨U, hU, ha, hb, hu⟩ := hy
  refine ⟨η • U, (smooth g).smul hU, ?_, ?_, ?_⟩
  · change η a • U a = 0
    rw [ha, smul_zero]
  · change η b • U b = 0
    rw [hb, smul_zero]
  filter_upwards [hu, hy'] with t ht ht'
  constructor
  · change η t • U t = r.fst (t, y)
    rw [ht'.1, ← ht.1]
  · rw [ht'.2 0, ht.2, ← ht.1]
    simp only [↓reduceIte]
    exact line_product g hU t _ _

theorem the_actual_time_row_has_all_its_multipliers_on_one_domain :
∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    ∃ (dom : Submodule ℝ W) (M : (ℝ → ℝ) → (ℝ → ℝ) → W →ₗ[ℝ] W),
      (∀ q, q ∈ dom ↔ Test q) ∧
      (∀ η h, Good η h → ∀ q : W,
        (∀ᵐ p ∂ν, (M η h q).fst p = η p.1 • q.fst p ∧
          ∀ i : Fin 4, (M η h q).snd p i = η p.1 • q.snd p i +
            if i = 0 then h p.1 • q.fst p else 0) ∧
        (q ∈ dom → M η h q ∈ dom)) ∧
      (∀ q, M (fun _ => 1) (fun _ => 0) q = q) ∧
      ∀ η h ξ k, Good η h → Good ξ k → ∀ q,
        M η h (M ξ k q) = M (fun t => η t * ξ t) (fun t => h t * ξ t + η t * k t) q := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA Good
  obtain ⟨dom, hdom, _⟩ :=
    the_quaternion_time_row_controls_the_full_dirichlet_graph X μ a b B A hab hBA
  refine ⟨dom, action μ a b, hdom, ?_, action_unit, ?_⟩
  · intro η h g q
    have hr := action_spec (η := η) (h := h) g q
    refine ⟨hr, ?_⟩
    intro hq
    exact (hdom _).mpr (preserve_test B A g hr ((hdom q).mp hq))
  · intro η h ξ k g f q
    exact action_comp g f q

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    ∃ (dom : Submodule ℝ W) (M : (ℝ → ℝ) → (ℝ → ℝ) → W →ₗ[ℝ] W),
      (∀ q, q ∈ dom ↔ Test q) ∧
      (∀ η h, Good η h → ∀ q : W,
        (∀ᵐ p ∂ν, (M η h q).fst p = η p.1 • q.fst p ∧
          ∀ i : Fin 4, (M η h q).snd p i = η p.1 • q.snd p i +
            if i = 0 then h p.1 • q.fst p else 0) ∧
        (q ∈ dom → M η h q ∈ dom)) ∧
      (∀ q, M (fun _ => 1) (fun _ => 0) q = q) ∧
      ∀ η h ξ k, Good η h → Good ξ k → ∀ q,
        M η h (M ξ k q) = M (fun t => η t * ξ t) (fun t => h t * ξ t + η t * k t) q := the_actual_time_row_has_all_its_multipliers_on_one_domain.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTimeRowHasAllItsMultipliersOnOneDomain
