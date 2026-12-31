import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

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
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph

universe u

private abbrev E := Quaternion ℝ
private abbrev F := PiLp 2 (fun _ : Fin 4 => E)

private def firstRow (C : Matrix2) : E :=
  ⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩

private def row (B A : Matrix2) (x h : E) : E :=
  h + firstRow B * x - x * firstRow A

private theorem row_add (B A : Matrix2) (x y h k : E) :
    row B A x h + row B A y k = row B A (x + y) (h + k) := by
  unfold row
  rw [mul_add, add_mul]
  abel

private theorem row_smul (B A : Matrix2) (c : ℝ) (x h : E) :
    c • row B A x h = row B A (c • x) (c • h) := by
  unfold row
  rw [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]

private theorem velocity {U : ℝ → E} (h : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt U (deriv U t) t :=
  (h.differentiable (by decide) t).hasDerivAt

private theorem row_derivative
    (B A : Matrix2) (hB : B ∈ su2) (hA : A ∈ su2)
    (U : ℝ → E) (hU : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt (fun s => ‖U s‖ ^ 2)
      (2 * ⟪U t, row B A (U t) (deriv U t)⟫_ℝ) t := by
  obtain ⟨_, ψ, _, hψ, _, _, _, _, _, _, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames B A hB hA
  have h := (hD.2.2.2.2 U t (deriv U t) (velocity hU t)).1
  change HasDerivAt (fun s => ‖U s‖ ^ 2)
    (2 * ⟪U t, deriv U t + ψ B * U t - U t * ψ A⟫_ℝ) t at h
  rw [hψ B, hψ A] at h
  exact h

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  {a b : ℝ}

private abbrev slab (μ : Measure X) (a b : ℝ) :=
  (volume.restrict (Icc a b)).prod μ

private abbrev Values (μ : Measure X) (a b : ℝ) :=
  Lp E 2 (slab μ a b)

private abbrev Forms (μ : Measure X) (a b : ℝ) :=
  Lp F 2 (slab μ a b)

private abbrev PairSpace (μ : Measure X) (a b : ℝ) :=
  WithLp 2 (Values μ a b × Forms μ a b)

private theorem on_lines {P : ℝ × X → Prop}
    (h : ∀ᵐ p ∂slab μ a b, P p) :
    ∀ᵐ y ∂μ, ∀ᵐ t ∂volume.restrict (Icc a b), P (t, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := volume.restrict (Icc a b))).quasiMeasurePreserving.ae h)

private def test (B A : ℝ × X → Matrix2) (q : PairSpace μ a b) : Prop :=
  ∀ᵐ y ∂μ, ∃ U : ℝ → E,
    ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      U t = q.fst (t, y) ∧
      q.snd (t, y) 0 = row (B (t, y)) (A (t, y)) (U t) (deriv U t)

variable (B A : ℝ × X → Matrix2)

private theorem zero_test :
    test B A (0 : PairSpace μ a b) := by
  have h0 : ∀ᵐ p ∂slab μ a b, (0 : Values μ a b) p = 0 ∧
      (0 : Forms μ a b) p = 0 := by
    filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := slab μ a b),
      Lp.coeFn_zero (E := F) (p := 2) (μ := slab μ a b)] with p hp hq
    exact ⟨hp, hq⟩
  unfold test
  filter_upwards [on_lines h0] with y hy
  refine ⟨fun _ => 0, contDiff_const, rfl, rfl, ?_⟩
  filter_upwards [hy] with t ht
  refine ⟨ht.1.symm, ?_⟩
  change (0 : Forms μ a b) (t, y) 0 =
    row (B (t, y)) (A (t, y)) 0 (deriv (fun _ : ℝ => (0 : E)) t)
  rw [ht.2]
  simp [row]

omit [SigmaFinite μ] in
private theorem add_representatives (q r : PairSpace μ a b) :
    ∀ᵐ p ∂slab μ a b,
      (q + r).fst p = q.fst p + r.fst p ∧
      (q + r).snd p 0 = q.snd p 0 + r.snd p 0 := by
  filter_upwards [Lp.coeFn_add q.fst r.fst,
    Lp.coeFn_add q.snd r.snd] with p hv hd
  exact ⟨hv, congrArg (fun x : F => x 0) hd⟩

omit [SigmaFinite μ] in
private theorem smul_representatives (c : ℝ) (q : PairSpace μ a b) :
    ∀ᵐ p ∂slab μ a b,
      (c • q).fst p = c • q.fst p ∧
      (c • q).snd p 0 = c • q.snd p 0 := by
  filter_upwards [Lp.coeFn_smul c q.fst,
    Lp.coeFn_smul c q.snd] with p hv hd
  exact ⟨hv, congrArg (fun x : F => x 0) hd⟩

private theorem add_test {q r : PairSpace μ a b}
    (hq : test B A q) (hr : test B A r) :
    test B A (q + r) := by
  unfold test at *
  filter_upwards [hq, hr, on_lines (add_representatives q r)] with y hy hz hsum
  obtain ⟨U, hU, ha, hb, hu⟩ := hy
  obtain ⟨V, hV, h'a, h'b, hv⟩ := hz
  refine ⟨U + V, hU.add hV, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, ha, h'a, add_zero]
  · simp only [Pi.add_apply, hb, h'b, add_zero]
  filter_upwards [hu, hv, hsum] with t hut hvt ht
  have hd : deriv (U + V) t = deriv U t + deriv V t :=
    ((velocity hU t).add (velocity hV t)).deriv
  constructor
  · rw [Pi.add_apply, ht.1, hut.1, hvt.1]
  · rw [ht.2, hut.2, hvt.2, hd, Pi.add_apply]
    exact row_add _ _ _ _ _ _

private theorem smul_test (c : ℝ) {q : PairSpace μ a b}
    (hq : test B A q) : test B A (c • q) := by
  unfold test at *
  filter_upwards [hq, on_lines (smul_representatives c q)] with y hy hscale
  obtain ⟨U, hU, ha, hb, hu⟩ := hy
  refine ⟨c • U, hU.const_smul c, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, ha, smul_zero]
  · simp only [Pi.smul_apply, hb, smul_zero]
  filter_upwards [hu, hscale] with t hut ht
  have hd : deriv (c • U) t = c • deriv U t :=
    ((velocity hU t).const_smul c).deriv
  constructor
  · rw [Pi.smul_apply, ht.1, hut.1]
  · rw [ht.2, hut.2, hd, Pi.smul_apply]
    exact row_smul _ _ _ _ _

private def timeDomain (μ : Measure X) [SigmaFinite μ] (a b : ℝ) :
    Submodule ℝ (PairSpace μ a b) where
  carrier := {q | test B A q}
  zero_mem' := zero_test B A
  add_mem' := fun {_ _} h k => add_test B A h k
  smul_mem' := fun c _ h => smul_test B A c h

private def timeProjection : F →L[ℝ] E :=
  PiLp.proj 2 (fun _ : Fin 4 => E) 0

omit [SigmaFinite μ] in
private theorem coord_mem (f : Forms μ a b) :
    MemLp (fun p => f p 0) 2 (slab μ a b) := by
  apply (Lp.memLp f).of_le
  · exact timeProjection.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  · exact Eventually.of_forall fun p => PiLp.norm_apply_le (f p) 0

omit [SigmaFinite μ] in
private theorem time_component (f : Forms μ a b) :
    ∃ d : Values μ a b,
      (∀ᵐ p ∂slab μ a b, d p = f p 0) ∧ ‖d‖ ≤ ‖f‖ := by
  let d := (coord_mem f).toLp (fun p => f p 0)
  have hd : ∀ᵐ p ∂slab μ a b, d p = f p 0 := (coord_mem f).coeFn_toLp
  refine ⟨d, hd, Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hd] with p hp
  rw [hp]
  exact PiLp.norm_apply_le (f p) 0

omit [SigmaFinite μ] in
private theorem line_energy
    (y : X) (U : ℝ → E) (hU : ContDiff ℝ 1 U)
    (d : Values μ a b)
    (hBA : ∀ᵐ t ∂volume.restrict (Icc a b), B (t, y) ∈ su2 ∧ A (t, y) ∈ su2)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      d (t, y) = row (B (t, y)) (A (t, y)) (U t) (deriv U t)) :
    AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t := by
  refine ⟨(ContDiff.norm_sq ℝ hU).contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hBA, hd] with t h ht
  rw [ht]
  exact row_derivative _ _ h.1 h.2 U hU t

private theorem energy_witness
    (hBA : ∀ᵐ p ∂slab μ a b, B p ∈ su2 ∧ A p ∈ su2)
    (q : PairSpace μ a b) (hq : test B A q) :
    ∃ d : Values μ a b,
      (∀ᵐ p ∂slab μ a b, d p = q.snd p 0) ∧ ‖d‖ ≤ ‖q.snd‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) := by
  obtain ⟨d, hd, hnorm⟩ := time_component q.snd
  refine ⟨d, hd, hnorm, ?_⟩
  unfold test at hq
  filter_upwards [hq, on_lines hBA, on_lines hd] with y hy hcoeff hdy
  obtain ⟨U, hU, ha, hb, hu⟩ := hy
  refine ⟨U, ?_, ha, hb, line_energy B A y U hU d hcoeff ?_⟩
  · filter_upwards [hu] with t ht
    exact ht.1
  · filter_upwards [hdy, hu] with t ht hu'
    exact ht.trans hu'.2

theorem the_quaternion_time_row_controls_the_full_dirichlet_graph :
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
    ∃ domain : Submodule ℝ W,
      (∀ q, q ∈ domain ↔ Test q) ∧
      ∀ q ∈ domain, ∃ d : H,
        (∀ᵐ p ∂ν, d p = q.snd p 0) ∧ ‖d‖ ≤ ‖q.snd‖ ∧
        (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
          U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
          U a = 0 ∧ U b = 0 ∧
          AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test _hab hBA
  refine ⟨timeDomain B A μ a b, fun _ => Iff.rfl, ?_⟩
  intro q hq
  exact energy_witness B A hBA q hq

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
    ∃ domain : Submodule ℝ W,
      (∀ q, q ∈ domain ↔ Test q) ∧
      ∀ q ∈ domain, ∃ d : H,
        (∀ᵐ p ∂ν, d p = q.snd p 0) ∧ ‖d‖ ≤ ‖q.snd‖ ∧
        (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
          U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
          U a = 0 ∧ U b = 0 ∧
          AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) := the_quaternion_time_row_controls_the_full_dirichlet_graph.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph
