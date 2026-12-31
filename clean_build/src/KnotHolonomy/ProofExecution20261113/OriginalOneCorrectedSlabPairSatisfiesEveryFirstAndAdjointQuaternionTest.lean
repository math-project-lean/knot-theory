import KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionTestRowGivesAnActualBoundedPairOfPhysicalFunctionals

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
open OriginalEveryQuaternionTestRowGivesAnActualBoundedPairOfPhysicalFunctionals

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest

universe u

section Coordinate

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω}

private theorem single_mem
    (i : Fin 4) (φ : Ω → Quaternion ℝ) (hφ : MemLp φ 2 ν) :
    MemLp (fun p => (PiLp.single 2 i (φ p) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))) 2 ν := by
  let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
  let e : Quaternion ℝ → F := fun t => PiLp.single 2 i t
  have h : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (PiLp.dist_single_same 2 (fun _ : Fin 4 => Quaternion ℝ) i x y).le
  have h0 : e 0 = 0 := by
    change (PiLp.single 2 i (0 : Quaternion ℝ) : F) = 0
    exact (PiLp.single_eq_zero_iff (β := fun _ : Fin 4 => Quaternion ℝ) 2 i).mpr rfl
  exact h.comp_memLp h0 hφ

private theorem read_single
    (i : Fin 4) (φ : Ω → Quaternion ℝ)
    (d : Lp (PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) 2 ν) :
    (∫ p, ∑ j : Fin 4,
      ⟪d p j, (PiLp.single 2 i (φ p) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) j⟫_ℝ ∂ν) =
    ∫ p, ⟪d p i, φ p⟫_ℝ ∂ν := by
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change (∑ j : Fin 4,
    ⟪d p j, (PiLp.single 2 i (φ p) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) j⟫_ℝ) = _
  rw [Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hji
    rw [PiLp.single_eq_of_ne _ hji, inner_zero_right]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem read_projection
    (i : Fin 4) (d : Lp (PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) 2 ν) :
    ∃ z : Lp (Quaternion ℝ) 2 ν, ∀ φ : Ω → Quaternion ℝ,
      (∫ p, ⟪z p, φ p⟫_ℝ ∂ν) = ∫ p, ⟪d p i, φ p⟫_ℝ ∂ν := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => Quaternion ℝ) i
  refine ⟨P.compLp d, ?_⟩
  intro φ
  apply integral_congr_ae
  filter_upwards [P.coeFn_compLp d] with p hp
  exact congrArg (fun t => ⟪t, φ p⟫_ℝ) hp

private theorem limit_zero (a : ℕ → ℝ) (b : ℝ)
    (ht : Tendsto a atTop (𝓝 b)) (h : ∀ n, a n = 0) : b = 0 := by
  have ht0 : Tendsto a atTop (𝓝 (0 : ℝ)) := by
    rw [show a = fun _ => 0 from funext h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht ht0

end Coordinate

theorem one_corrected_slab_pair_satisfies_every_first_and_adjoint_quaternion_test :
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
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        let Row := fun (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ) (z : H) (d : Y) =>
          (∫ p, ⟪z p, u p⟫_ℝ ∂ν) + (∫ p, ⟪d p i, φ p⟫_ℝ ∂ν)
        let First := fun (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ) =>
          (∀ q ∈ raw, Row i φ u q.fst q.snd = 0) ∧ Row i φ u g f = 0
        let Adjoint := fun v : ℝ × X → F => ∃ q ∈ raw, (⇑q.snd) =ᵐ[ν] v
        let Pair := fun v : ℝ × X → F =>
          ∫ p, ∑ i : Fin 4, ⟪r p i, v p i⟫_ℝ ∂ν
        (∀ (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ),
          MemLp φ 2 ν → MemLp u 2 ν → First i φ u → Row i φ u w r = 0) ∧
        (∀ v : ℝ × X → F, MemLp v 2 ν → Adjoint v → Pair v = 0) ∧
        (∀ (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ)
            (hφ : MemLp φ 2 ν) (hu : MemLp u 2 ν)
            (φₙ uₙ : ℕ → ℝ × X → Quaternion ℝ)
            (aφ : ∀ n, MemLp (φₙ n) 2 ν) (au : ∀ n, MemLp (uₙ n) 2 ν),
          (∀ n, First i (φₙ n) (uₙ n)) →
          Tendsto (fun n => (aφ n).toLp (φₙ n)) atTop (𝓝 (hφ.toLp φ)) →
          Tendsto (fun n => (au n).toLp (uₙ n)) atTop (𝓝 (hu.toLp u)) →
          Row i φ u w r = 0) ∧
        (∀ (v : ℝ × X → F) (hv : MemLp v 2 ν)
            (vₙ : ℕ → ℝ × X → F) (av : ∀ n, MemLp (vₙ n) 2 ν),
          (∀ n, Adjoint (vₙ n)) →
          Tendsto (fun n => (av n).toLp (vₙ n)) atTop (𝓝 (hv.toLp v)) →
          Pair v = 0)) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ q ∈ raw, (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨S, hleft, hunique, hrows, _, _, hscalar, hvector, hcost, hdiff⟩ :=
    every_quaternion_test_row_gives_an_actual_bounded_pair_of_physical_functionals
      X μ a b B A hab hBA raw hraw
  refine ⟨S, hleft, hunique, ?_, hcost, hdiff⟩
  intro g f x w r Row First Adjoint Pair
  have hfirst (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ)
      (hφ : MemLp φ 2 ν) (hu : MemLp u 2 ν) (h : First i φ u) :
      Row i φ u w r = 0 := by
    let v : ℝ × X → F := fun p => PiLp.single 2 i (φ p)
    have hv : MemLp v 2 ν := single_mem i φ hφ
    obtain ⟨L, T, _, _, _, _, _, _, _, htest⟩ := hrows u v hu hv
    let U := fun z : H => ∫ p, ⟪z p, u p⟫_ℝ ∂ν
    let P := fun d : Y => ∫ p, ∑ j : Fin 4, ⟪d p j, v p j⟫_ℝ ∂ν
    have heq (z : H) (d : Y) : U z + P d = Row i φ u z d :=
      congrArg (fun t => U z + t) (read_single i φ d)
    have hin (q : W) (hq : q ∈ raw) : U q.fst + P q.snd = 0 :=
      (heq q.fst q.snd).trans (h.1 q hq)
    have hout : U w + P r = 0 :=
      ((htest hin).2 g f).2 ((heq g f).trans h.2)
    exact (heq w r).symm.trans hout
  have hadj (v : ℝ × X → F) (_ : MemLp v 2 ν) (h : Adjoint v) :
      Pair v = 0 := by
    obtain ⟨q, hq, he⟩ := h
    have hzero : Pair (⇑q.snd) = 0 := (hcost g f).2.1 q hq
    refine Eq.trans ?_ hzero
    apply integral_congr_ae
    filter_upwards [he] with p hp
    exact congrArg (fun y : F => ∑ i : Fin 4, ⟪r p i, y i⟫_ℝ) hp.symm
  refine ⟨hfirst, hadj, ?_, ?_⟩
  · intro i φ u hφ hu φₙ uₙ aφ au h hφlim hulim
    obtain ⟨z, hz⟩ := read_projection i r
    have h1 := hscalar w u hu uₙ au hulim
    have h2 := hscalar z φ hφ φₙ aφ hφlim
    have h3 : Tendsto (fun n => ∫ p, ⟪r p i, φₙ n p⟫_ℝ ∂ν) atTop
        (𝓝 (∫ p, ⟪r p i, φ p⟫_ℝ ∂ν)) := by
      rw [← hz φ]
      exact h2.congr' (Eventually.of_forall fun n => hz (φₙ n))
    exact limit_zero (fun n => Row i (φₙ n) (uₙ n) w r) (Row i φ u w r)
      (h1.add h3) (fun n => hfirst i (φₙ n) (uₙ n) (aφ n) (au n) (h n))
  · intro v hv vₙ av h hlim
    exact limit_zero (fun n => Pair (vₙ n)) (Pair v)
      (hvector r v hv vₙ av hlim) (fun n => hadj (vₙ n) (av n) (h n))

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
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        let Row := fun (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ) (z : H) (d : Y) =>
          (∫ p, ⟪z p, u p⟫_ℝ ∂ν) + (∫ p, ⟪d p i, φ p⟫_ℝ ∂ν)
        let First := fun (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ) =>
          (∀ q ∈ raw, Row i φ u q.fst q.snd = 0) ∧ Row i φ u g f = 0
        let Adjoint := fun v : ℝ × X → F => ∃ q ∈ raw, (⇑q.snd) =ᵐ[ν] v
        let Pair := fun v : ℝ × X → F =>
          ∫ p, ∑ i : Fin 4, ⟪r p i, v p i⟫_ℝ ∂ν
        (∀ (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ),
          MemLp φ 2 ν → MemLp u 2 ν → First i φ u → Row i φ u w r = 0) ∧
        (∀ v : ℝ × X → F, MemLp v 2 ν → Adjoint v → Pair v = 0) ∧
        (∀ (i : Fin 4) (φ u : ℝ × X → Quaternion ℝ)
            (hφ : MemLp φ 2 ν) (hu : MemLp u 2 ν)
            (φₙ uₙ : ℕ → ℝ × X → Quaternion ℝ)
            (aφ : ∀ n, MemLp (φₙ n) 2 ν) (au : ∀ n, MemLp (uₙ n) 2 ν),
          (∀ n, First i (φₙ n) (uₙ n)) →
          Tendsto (fun n => (aφ n).toLp (φₙ n)) atTop (𝓝 (hφ.toLp φ)) →
          Tendsto (fun n => (au n).toLp (uₙ n)) atTop (𝓝 (hu.toLp u)) →
          Row i φ u w r = 0) ∧
        (∀ (v : ℝ × X → F) (hv : MemLp v 2 ν)
            (vₙ : ℕ → ℝ × X → F) (av : ∀ n, MemLp (vₙ n) 2 ν),
          (∀ n, Adjoint (vₙ n)) →
          Tendsto (fun n => (av n).toLp (vₙ n)) atTop (𝓝 (hv.toLp v)) →
          Pair v = 0)) ∧
      (∀ (g : H) (f : Y),
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ q ∈ raw, (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := one_corrected_slab_pair_satisfies_every_first_and_adjoint_quaternion_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest
