import KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionSlabCorrectionTestsEveryPhysicalDirichletPair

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
open OriginalOneQuaternionSlabCorrectionTestsEveryPhysicalDirichletPair

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionTestRowGivesAnActualBoundedPairOfPhysicalFunctionals

universe u

section Representation

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The representative of the test in L² is only identified almost everywhere.
-- Transport integrability and the integral through the same equality.
private theorem pair_with_representative
    (u : Ω → E) (hu : MemLp u 2 ν) (z : Lp E 2 ν) :
    Integrable (fun p => ⟪z p, u p⟫_ℝ) ν ∧
    ⟪z, hu.toLp u⟫_ℝ = ∫ p, ⟪z p, u p⟫_ℝ ∂ν := by
  have he :
      (fun p => ⟪z p, hu.toLp u p⟫_ℝ) =ᵐ[ν]
      (fun p => ⟪z p, u p⟫_ℝ) := by
    filter_upwards [hu.coeFn_toLp] with p hp
    exact congrArg (fun t => ⟪z p, t⟫_ℝ) hp
  constructor
  · exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) z (hu.toLp u)).congr he
  · rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae he

-- The continuous linear map uses the test in its first argument.
-- Real symmetry puts the physical field back on the left of the pairing.
private theorem realize_row
    (u : Ω → E) (hu : MemLp u 2 ν) :
    ∃ L : Lp E 2 ν →L[ℝ] ℝ,
      ‖L‖ ≤ ‖hu.toLp u‖ ∧
      (∀ z : Lp E 2 ν,
        Integrable (fun p => ⟪z p, u p⟫_ℝ) ν ∧
        L z = ⟪z, hu.toLp u⟫_ℝ ∧
        L z = ∫ p, ⟪z p, u p⟫_ℝ ∂ν) ∧
      (∀ K : Lp E 2 ν →L[ℝ] ℝ,
        (∀ z, K z = ∫ p, ⟪z p, u p⟫_ℝ ∂ν) → K = L) := by
  let L := innerSL ℝ (hu.toLp u)
  have hvalue (z : Lp E 2 ν) : L z = ⟪z, hu.toLp u⟫_ℝ := by
    change ⟪hu.toLp u, z⟫_ℝ = _
    exact real_inner_comm _ _
  have heval (z : Lp E 2 ν) :
      L z = ∫ p, ⟪z p, u p⟫_ℝ ∂ν :=
    (hvalue z).trans (pair_with_representative u hu z).2
  refine ⟨L, (innerSL_apply_norm ℝ (hu.toLp u)).le, ?_, ?_⟩
  · intro z
    exact ⟨(pair_with_representative u hu z).1, hvalue z, heval z⟩
  · intro K hK
    apply ContinuousLinearMap.ext
    intro z
    exact (hK z).trans (heval z).symm

-- Control perturbations of a test with the field held fixed.
private theorem pairing_variation
    (z : Lp E 2 ν) (u v : Ω → E)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ‖(∫ p, ⟪z p, u p⟫_ℝ ∂ν) - (∫ p, ⟪z p, v p⟫_ℝ ∂ν)‖ ≤
      ‖z‖ * ‖hu.toLp u - hv.toLp v‖ := by
  rw [← (pair_with_representative u hu z).2,
    ← (pair_with_representative v hv z).2, ← inner_sub_right]
  exact norm_inner_le_norm _ _

-- This version also applies to the L² projection of a single coordinate.
private theorem pairing_limit
    (z : Lp E 2 ν) (u : Ω → E) (hu : MemLp u 2 ν)
    (uₙ : ℕ → Ω → E) (hₙ : ∀ n, MemLp (uₙ n) 2 ν)
    (hlim : Tendsto (fun n => (hₙ n).toLp (uₙ n)) atTop (𝓝 (hu.toLp u))) :
    Tendsto (fun n => ∫ p, ⟪z p, uₙ n p⟫_ℝ ∂ν) atTop
      (𝓝 (∫ p, ⟪z p, u p⟫_ℝ ∂ν)) := by
  have hz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have ht : Tendsto (fun n => ⟪z, (hₙ n).toLp (uₙ n)⟫_ℝ) atTop
      (𝓝 ⟪z, hu.toLp u⟫_ℝ) :=
    hz.inner hlim
  rw [← (pair_with_representative u hu z).2]
  apply ht.congr'
  exact Eventually.of_forall (fun n =>
    (pair_with_representative (uₙ n) (hₙ n) z).2)

end Representation

section ClosedGraph

variable {H Y : Type u}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Here the tests are fixed and both physical fields are allowed to vary.
private theorem physical_row_estimate
    (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (c d : ℝ) (hc : ‖L‖ ≤ c) (hd : ‖T‖ ≤ d)
    (z z' : H) (f f' : Y) :
    ‖(L z + T f) - (L z' + T f')‖ ≤
      c * ‖z - z'‖ + d * ‖f - f'‖ := by
  have hL : ‖L (z - z')‖ ≤ c * ‖z - z'‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hT : ‖T (f - f')‖ ≤ d * ‖f - f'‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have he : (L z + T f) - (L z' + T f') =
      L (z - z') + T (f - f') := by
    rw [map_sub, map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hL hT)

-- The common zero set is closed in the product topology, so the row
-- also vanishes on the graph used to define the correction.
private theorem close_row
    (raw : Submodule ℝ (WithLp 2 (H × Y)))
    (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (h : ∀ q ∈ raw, L q.fst + T q.snd = 0) :
    ∀ q ∈ raw.topologicalClosure, L q.fst + T q.snd = 0 := by
  let P := L.comp (WithLp.fstL 2 ℝ H Y)
  let Q := T.comp (WithLp.sndL 2 ℝ H Y)
  have hc : IsClosed {q | (P + Q) q = 0} :=
    isClosed_eq (P + Q).continuous continuous_const
  have hi : (raw : Set (WithLp 2 (H × Y))) ⊆ {q | (P + Q) q = 0} := by
    intro q hq
    exact h q hq
  intro q hq
  exact (closure_minimal hi hc) hq

-- The parent takes an equality between two maps. Negate the second
-- functional exactly once to preserve the plus sign of the integral row.
private theorem row_preserved
    (raw : Submodule ℝ (WithLp 2 (H × Y)))
    (g w : H) (f r : Y)
    (htransport : ∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
      (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r)
    (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (h : ∀ q ∈ raw, L q.fst + T q.snd = 0)
    (hgf : L g + T f = 0) :
    L w + T r = 0 := by
  have hraw : ∀ q ∈ raw, L q.fst = (-T) q.snd := by
    intro q hq
    exact add_eq_zero_iff_eq_neg.mp (h q hq)
  have hin : L g = (-T) f := add_eq_zero_iff_eq_neg.mp hgf
  have hout : L w = -(T r) := htransport L (-T) hraw hin
  exact add_eq_zero_iff_eq_neg.mpr hout

-- Even when a pair fails the test, correction preserves its signed defect.
private theorem translated_value
    (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (g z : H) (f d : Y) (h : L z + T d = 0) :
    L (g - z) + T (f - d) = L g + T f := by
  rw [map_sub, map_sub]
  calc
    _ = L g + T f - (L z + T d) := by ring
    _ = _ := by rw [h, sub_zero]

end ClosedGraph

theorem every_quaternion_test_row_gives_an_actual_bounded_pair_of_physical_functionals :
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
      (∀ (u : ℝ × X → Quaternion ℝ) (v : ℝ × X → F)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        let U := fun z : H => ∫ p, ⟪z p, u p⟫_ℝ ∂ν
        let P := fun d : Y => ∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν
        ∃ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          ‖L‖ ≤ ‖hu.toLp u‖ ∧
          ‖T‖ ≤ ‖hv.toLp v‖ ∧
          (∀ z : H,
            Integrable (fun p => ⟪z p, u p⟫_ℝ) ν ∧
            L z = ⟪z, hu.toLp u⟫_ℝ ∧ L z = U z) ∧
          (∀ d : Y,
            Integrable (fun p => ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ) ν ∧
            T d = ⟪d, hv.toLp v⟫_ℝ ∧ T d = P d) ∧
          (∀ K : H →L[ℝ] ℝ, (∀ z, K z = U z) → K = L) ∧
          (∀ K : Y →L[ℝ] ℝ, (∀ d, K d = P d) → K = T) ∧
          (∀ (z z' : H) (d d' : Y),
            ‖(U z + P d) - (U z' + P d')‖ ≤
              ‖hu.toLp u‖ * ‖z - z'‖ + ‖hv.toLp v‖ * ‖d - d'‖) ∧
          ((∀ q ∈ raw, U q.fst + P q.snd = 0) →
            (∀ q ∈ V, U q.fst + P q.snd = 0) ∧
            (∀ (g : H) (f : Y),
              let x := S f
              let w := g - J x
              let r := f - D x
              U w + P r = U g + P f ∧
              (U g + P f = 0 → U w + P r = 0)))) ∧
      (∀ (z : H) (u v : ℝ × X → Quaternion ℝ)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        ‖(∫ p, ⟪z p, u p⟫_ℝ ∂ν) - (∫ p, ⟪z p, v p⟫_ℝ ∂ν)‖ ≤
          ‖z‖ * ‖hu.toLp u - hv.toLp v‖) ∧
      (∀ (d : Y) (u v : ℝ × X → F)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        ‖(∫ p, ∑ i : Fin 4, ⟪d p i, u p i⟫_ℝ ∂ν) -
          (∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν)‖ ≤
          ‖d‖ * ‖hu.toLp u - hv.toLp v‖) ∧
      (∀ (z : H) (u : ℝ × X → Quaternion ℝ) (hu : MemLp u 2 ν)
          (uₙ : ℕ → ℝ × X → Quaternion ℝ) (hₙ : ∀ n, MemLp (uₙ n) 2 ν),
        Tendsto (fun n => (hₙ n).toLp (uₙ n)) atTop (𝓝 (hu.toLp u)) →
        Tendsto (fun n => ∫ p, ⟪z p, uₙ n p⟫_ℝ ∂ν) atTop
          (𝓝 (∫ p, ⟪z p, u p⟫_ℝ ∂ν))) ∧
      (∀ (d : Y) (v : ℝ × X → F) (hv : MemLp v 2 ν)
          (vₙ : ℕ → ℝ × X → F) (hₙ : ∀ n, MemLp (vₙ n) 2 ν),
        Tendsto (fun n => (hₙ n).toLp (vₙ n)) atTop (𝓝 (hv.toLp v)) →
        Tendsto (fun n => ∫ p, ∑ i : Fin 4, ⟪d p i, vₙ n p i⟫_ℝ ∂ν) atTop
          (𝓝 (∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν))) ∧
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
  obtain ⟨S, hleft, hunique, hcost, hdiff⟩ :=
    one_quaternion_slab_correction_tests_every_physical_dirichlet_pair
      X μ a b B A hab hBA raw hraw
  -- The two limit statements below are uniform in the chosen correction.
  have hscalar := pairing_variation (ν := ν) (E := Quaternion ℝ)
  have hvector := pairing_variation (ν := ν) (E := F)
  have hscalarLim := pairing_limit (ν := ν) (E := Quaternion ℝ)
  have hvectorLim := pairing_limit (ν := ν) (E := F)
  refine ⟨S, hleft, hunique, ?_, hscalar, hvector, hscalarLim, hvectorLim, hcost, hdiff⟩
  intro u v hu hv U P
  obtain ⟨L, hL, hU, hLunique⟩ := realize_row u hu
  obtain ⟨T, hT, hP, hTunique⟩ := realize_row v hv
  have evalU (z : H) : L z = U z := (hU z).2.2
  have evalP (d : Y) : T d = P d := (hP d).2.2
  refine ⟨L, T, hL, hT, hU, hP, hLunique, hTunique, ?_, ?_⟩
  · intro z z' d d'
    rw [← evalU z, ← evalP d, ← evalU z', ← evalP d']
    exact physical_row_estimate L T _ _ hL hT z z' d d'
  intro hrow
  have hlinear (q : W) (hq : q ∈ raw) :
      L q.fst + T q.snd = 0 := by
    rw [evalU, evalP]
    exact hrow q hq
  have hclosed : ∀ q ∈ V, L q.fst + T q.snd = 0 :=
    close_row raw L T hlinear
  constructor
  · intro q hq
    rw [← evalU, ← evalP]
    exact hclosed q hq
  intro g f x w r
  -- Both projected fields come from the very same element of the closure.
  have hx : L (J x) + T (D x) = 0 := hclosed x.val x.property
  constructor
  · rw [← evalU, ← evalP, ← evalU g, ← evalP f]
    exact translated_value L T g (J x) f (D x) hx
  · intro hgf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htransfer, _⟩ := hcost g f
    have hin : L g + T f = 0 := by
      rw [evalU, evalP]
      exact hgf
    have hout := row_preserved raw g w f r htransfer L T hlinear hin
    rw [← evalU, ← evalP]
    exact hout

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
      (∀ (u : ℝ × X → Quaternion ℝ) (v : ℝ × X → F)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        let U := fun z : H => ∫ p, ⟪z p, u p⟫_ℝ ∂ν
        let P := fun d : Y => ∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν
        ∃ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          ‖L‖ ≤ ‖hu.toLp u‖ ∧
          ‖T‖ ≤ ‖hv.toLp v‖ ∧
          (∀ z : H,
            Integrable (fun p => ⟪z p, u p⟫_ℝ) ν ∧
            L z = ⟪z, hu.toLp u⟫_ℝ ∧ L z = U z) ∧
          (∀ d : Y,
            Integrable (fun p => ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ) ν ∧
            T d = ⟪d, hv.toLp v⟫_ℝ ∧ T d = P d) ∧
          (∀ K : H →L[ℝ] ℝ, (∀ z, K z = U z) → K = L) ∧
          (∀ K : Y →L[ℝ] ℝ, (∀ d, K d = P d) → K = T) ∧
          (∀ (z z' : H) (d d' : Y),
            ‖(U z + P d) - (U z' + P d')‖ ≤
              ‖hu.toLp u‖ * ‖z - z'‖ + ‖hv.toLp v‖ * ‖d - d'‖) ∧
          ((∀ q ∈ raw, U q.fst + P q.snd = 0) →
            (∀ q ∈ V, U q.fst + P q.snd = 0) ∧
            (∀ (g : H) (f : Y),
              let x := S f
              let w := g - J x
              let r := f - D x
              U w + P r = U g + P f ∧
              (U g + P f = 0 → U w + P r = 0)))) ∧
      (∀ (z : H) (u v : ℝ × X → Quaternion ℝ)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        ‖(∫ p, ⟪z p, u p⟫_ℝ ∂ν) - (∫ p, ⟪z p, v p⟫_ℝ ∂ν)‖ ≤
          ‖z‖ * ‖hu.toLp u - hv.toLp v‖) ∧
      (∀ (d : Y) (u v : ℝ × X → F)
          (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
        ‖(∫ p, ∑ i : Fin 4, ⟪d p i, u p i⟫_ℝ ∂ν) -
          (∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν)‖ ≤
          ‖d‖ * ‖hu.toLp u - hv.toLp v‖) ∧
      (∀ (z : H) (u : ℝ × X → Quaternion ℝ) (hu : MemLp u 2 ν)
          (uₙ : ℕ → ℝ × X → Quaternion ℝ) (hₙ : ∀ n, MemLp (uₙ n) 2 ν),
        Tendsto (fun n => (hₙ n).toLp (uₙ n)) atTop (𝓝 (hu.toLp u)) →
        Tendsto (fun n => ∫ p, ⟪z p, uₙ n p⟫_ℝ ∂ν) atTop
          (𝓝 (∫ p, ⟪z p, u p⟫_ℝ ∂ν))) ∧
      (∀ (d : Y) (v : ℝ × X → F) (hv : MemLp v 2 ν)
          (vₙ : ℕ → ℝ × X → F) (hₙ : ∀ n, MemLp (vₙ n) 2 ν),
        Tendsto (fun n => (hₙ n).toLp (vₙ n)) atTop (𝓝 (hv.toLp v)) →
        Tendsto (fun n => ∫ p, ∑ i : Fin 4, ⟪d p i, vₙ n p i⟫_ℝ ∂ν) atTop
          (𝓝 (∫ p, ∑ i : Fin 4, ⟪d p i, v p i⟫_ℝ ∂ν))) ∧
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
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := every_quaternion_test_row_gives_an_actual_bounded_pair_of_physical_functionals.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionTestRowGivesAnActualBoundedPairOfPhysicalFunctionals
