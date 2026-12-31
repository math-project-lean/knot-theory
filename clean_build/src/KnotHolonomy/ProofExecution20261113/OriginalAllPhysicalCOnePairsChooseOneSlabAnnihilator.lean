import KnotHolonomy.ProofExecution20261113.OriginalTheSingleActualSlabCorrectionHasBothTestsAndAllItsUniformWindowBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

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
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheSingleActualSlabCorrectionHasBothTestsAndAllItsUniformWindowBounds

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCOnePairsChooseOneSlabAnnihilator

universe u

/- The multiplier is a function of the physical time coordinate only.
Its regularity is global, but regularity of the section is used only at
the point of evaluation, including at either end of the closed slab. -/
private theorem time_regular
    (η h : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt η (h t) t)
    (hc : Continuous h) :
    ContDiff ℝ 1 (fun x : ℝ × E₃ => η x.1) := by
  have hderiv : deriv η = h := by
    funext t
    exact (hd t).deriv
  have hη : ContDiff ℝ 1 η := by
    apply contDiff_one_iff_deriv.mpr
    constructor
    · exact fun t => (hd t).differentiableAt
    · rw [hderiv]
      exact hc
  exact hη.comp (contDiff_fst : ContDiff ℝ 1 (Prod.fst : ℝ × E₃ → ℝ))

private theorem time_product_derivative
    (U : ℝ × E₃ → ℍᵣ)
    (η : ℝ → ℝ) (x v : ℝ × E₃) (d : ℝ)
    (hU : ContDiffAt ℝ 1 U x)
    (hd : HasDerivAt η d x.1) :
    fderiv ℝ (fun z : ℝ × E₃ => η z.1 • U z) x v =
      η x.1 • fderiv ℝ U x v + (d * v.1) • U x := by
  let P := ContinuousLinearMap.fst ℝ ℝ E₃
  have hP : HasFDerivAt (Prod.fst : ℝ × E₃ → ℝ) P x :=
    hasFDerivAt_fst
  have hη : HasFDerivAt (fun z : ℝ × E₃ => η z.1) (d • P) x :=
    hd.comp_hasFDerivAt x hP
  have hprod :
      HasFDerivAt (fun z : ℝ × E₃ => η z.1 • U z)
        (η x.1 • fderiv ℝ U x + (d • P).smulRight (U x)) x :=
    hη.smul hU.differentiableAt_one.hasFDerivAt
  exact congrArg (fun T : (ℝ × E₃) →L[ℝ] ℍᵣ => T v) hprod.fderiv

/- Keep the order of the two quaternionic actions. Only the real
scalar is moved across multiplication. -/
private theorem weighted_connection_row
    (s : ℝ) (z dz extra B A : ℍᵣ) :
    s • (dz + B * z - z * A) + extra =
      (s • dz + extra) + B * (s • z) - (s • z) * A := by
  rw [smul_sub, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  abel

private theorem frame_derivative_term
    (i : Fin 4) (v : ℝ × E₃) (d : ℝ) (z : ℍᵣ)
    (hv : v.1 = if i = 0 then 1 else 0) :
    (d * v.1) • z = if i = 0 then d • z else 0 := by
  rw [hv]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private theorem shifted_physical_row
    (U : ℝ × E₃ → ℍᵣ)
    (η : ℝ → ℝ) (x : ℝ × E₃) (d : ℝ)
    (hU : ContDiffAt ℝ 1 U x)
    (hd : HasDerivAt η d x.1)
    (i : Fin 4) (v : ℝ × E₃)
    (hv : v.1 = if i = 0 then 1 else 0)
    (B A : ℍᵣ) :
    η x.1 • (fderiv ℝ U x v + B * U x - U x * A) +
        (if i = 0 then d • U x else 0) =
      fderiv ℝ (fun z : ℝ × E₃ => η z.1 • U z) x v +
        B * (η x.1 • U x) - (η x.1 • U x) * A := by
  rw [time_product_derivative U η x v d hU hd,
    ← frame_derivative_term i v d (U x) hv]
  exact weighted_connection_row (η x.1) (U x)
    (fderiv ℝ U x v) ((d * v.1) • U x) B A

/- Work directly with representatives. A shifted pair is supplied
by the trial predicate, so no measurable lift of σ or E is required.
All four evaluations at a point use the very same representative. -/
private theorem shifted_representatives
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (σ : X → E₃)
    (E : Fin 4 → X → ℝ × E₃)
    (B A : Fin 4 → ℝ × X → ℍᵣ)
    (hE : ∀ i y, (E i y).1 = if i = 0 then 1 else 0)
    (g g' : ℝ × X → ℍᵣ)
    (f f' : ℝ × X → Fin 4 → ℍᵣ)
    (U : ℝ × E₃ → ℍᵣ)
    (hU : ∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y))
    (η h : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt η (h t) t) :
    let ν := (volume.restrict (Icc a b)).prod μ
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let Z := fun x : ℝ × E₃ => η x.1 • U x
    (∀ᵐ p ∂ν, g p = U (ξ p) ∧
      ∀ i, f p i = fderiv ℝ U (ξ p) (E i p.2) +
        B i p * U (ξ p) - U (ξ p) * A i p) →
    (∀ᵐ p ∂ν, g' p = η p.1 • g p ∧
      ∀ i, f' p i = η p.1 • f p i +
        if i = 0 then h p.1 • g p else 0) →
    ∀ᵐ p ∂ν, g' p = Z (ξ p) ∧
      ∀ i, f' p i = fderiv ℝ Z (ξ p) (E i p.2) +
        B i p * Z (ξ p) - Z (ξ p) * A i p := by
  intro ν ξ Z hrep hshift
  have htime : ∀ᵐ p ∂ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [htime, hrep, hshift] with p ht hp hq
  have hpoint : ContDiffAt ℝ 1 U (ξ p) := hU p.2 p.1 ht
  constructor
  · exact hq.1.trans (congrArg (fun z : ℍᵣ => η p.1 • z) hp.1)
  · intro i
    rw [hq.2 i, hp.2 i, hp.1]
    exact shifted_physical_row U η (ξ p) (h p.1) hpoint (hd p.1)
      i (E i p.2) (hE i p.2) (B i p) (A i p)

/- The trial quantifier ranges over arbitrary shifted L² pairs.
This lemma returns an actual C¹ witness even for such a pair. -/
private theorem physical_shift
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (σ : X → E₃)
    (E : Fin 4 → X → ℝ × E₃)
    (B A : Fin 4 → ℝ × X → ℍᵣ)
    (hE : ∀ i y, (E i y).1 = if i = 0 then 1 else 0) :
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp ℍᵣ 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => ℍᵣ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : ℝ × E₃ → ℍᵣ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (E i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    ∀ q : W, C q →
    ∀ η h : ℝ → ℝ, (∀ t, HasDerivAt η (h t) t) → Continuous h →
    ∀ q' : W,
    (∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
      ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
        if i = 0 then h p.1 • q.fst p else 0) →
    C q' := by
  intro ν H F Y W ξ C q hq η h hd hc q' hshift
  obtain ⟨U, hU, hrep⟩ := hq
  refine ⟨fun x => η x.1 • U x, ?_, ?_⟩
  · intro y t ht
    have htime : ContDiffAt ℝ 1 (fun x : ℝ × E₃ => η x.1) (t, σ y) :=
      (time_regular η h hd hc).contDiffAt
    exact htime.smul (hU y t ht)
  · exact shifted_representatives μ a b σ E B A hE
      (fun p => q.fst p) (fun p => q'.fst p)
      (fun p i => q.snd p i) (fun p i => q'.snd p i)
      U hU η h hd hrep hshift

theorem all_physical_c_one_pairs_choose_one_slab_annihilator :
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
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3))
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3))
      (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
      (∀ q, Test q → C q → q ∈ raw) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ (g : H) (f : Y), C (WithLp.toLp 2 (g, f)) →
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ : W →L[ℝ] ℝ, (∀ q, C q → ℓ q = 0) →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, Test q → C q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      (∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let r := f - D (S f)
        let w := g - J (S f)
        let wt := fun t : ℝ => 1 + t - a
        let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
        (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
        (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          125 * E) ∧
        wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          216 * Real.exp 6 * E) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA σ E B' A' hE ξ C
  -- Fix the annihilator before constructing either raw or S.
  let tests : Set (W →L[ℝ] ℝ) := {ℓ | ∀ q, C q → ℓ q = 0}
  obtain ⟨raw, htrial, hTest, hproj⟩ :=
    the_single_actual_slab_correction_has_both_tests_and_all_its_uniform_window_bounds
      X μ a b B A hab hBA tests
  have hmem : ∀ q, Test q → C q → q ∈ raw := by
    intro q ht hq
    apply (htrial q).mpr
    refine ⟨ht, ?_⟩
    intro η h hgood q' hshift ℓ hℓ
    have hq' : C q' :=
      physical_shift μ a b σ E B' A' hE q hq η h
        hgood.1 hgood.2 q' hshift
    exact hℓ q' hq'
  refine ⟨raw, hTest, hmem, ?_⟩
  intro V J D
  obtain ⟨S, hleft, _horth, hrows, hmoments, _hpull⟩ := hproj
  refine ⟨S, hleft, ?_, hmoments⟩
  intro g f hgf w r
  obtain ⟨hpersist, hadjoint⟩ := hrows g f
  constructor
  · intro ℓ hℓ
    exact hpersist ℓ hℓ (hℓ _ hgf)
  · intro q ht hq
    exact hadjoint q ((htrial q).mp (hmem q ht hq))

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
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3))
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3))
      (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
      (∀ q, Test q → C q → q ∈ raw) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ (g : H) (f : Y), C (WithLp.toLp 2 (g, f)) →
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ : W →L[ℝ] ℝ, (∀ q, C q → ℓ q = 0) →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, Test q → C q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      (∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let r := f - D (S f)
        let w := g - J (S f)
        let wt := fun t : ℝ => 1 + t - a
        let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
        (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
        (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          125 * E) ∧
        wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          216 * Real.exp 6 * E) := all_physical_c_one_pairs_choose_one_slab_annihilator.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCOnePairsChooseOneSlabAnnihilator
