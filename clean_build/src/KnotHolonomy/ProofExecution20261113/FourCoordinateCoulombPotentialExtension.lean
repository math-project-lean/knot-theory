import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialSobolevBounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ENNReal)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialExtension

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B369:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_06da48deda50_B369_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B369" then
    IO.FS.withFile "B369_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev Field := Fin 4 → E4 → ℝ
private abbrev LpVector (p : ℝ≥0∞) := Fin 4 → Lp ℝ p EVolume
private abbrev Coefficients := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private abbrev CompactSmooth (g : Field) : Prop :=
  (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) ∧ (∀ a : Fin 4, HasCompactSupport (g a))

private abbrev Represents {p : ℝ≥0∞} (u : LpVector p) (g : Field) : Prop :=
  ∀ a : Fin 4, (fun x : E4 => u a x) =ᵐ[EVolume] g a

private theorem compactSmooth_add {g h : Field} (hg : CompactSmooth g) (hh : CompactSmooth h) :
    CompactSmooth (g + h) :=
  ⟨fun a => (hg.1 a).add (hh.1 a), fun a => (hg.2 a).add (hh.2 a)⟩

private theorem compactSmooth_smul (c : ℝ) {g : Field} (hg : CompactSmooth g) :
    CompactSmooth (c • g) :=
  ⟨fun a => (hg.1 a).const_smul c, fun a => (hg.2 a).smul_left (f := fun _ : E4 => c)⟩

private theorem represents_add {p : ℝ≥0∞} {u v : LpVector p} {g h : Field}
    (hg : Represents u g) (hh : Represents v h) : Represents (u + v) (g + h) :=
  fun a => (Lp.coeFn_add (u a) (v a)).trans ((hg a).add (hh a))

private theorem represents_smul {p : ℝ≥0∞} (c : ℝ) {u : LpVector p} {g : Field}
    (hg : Represents u g) : Represents (c • u) (c • g) := by
  intro a
  apply (Lp.coeFn_smul c (u a)).trans
  filter_upwards [hg a] with x hx
  exact congrArg (fun t : ℝ => c • t) hx

private def smoothCore (p : ℝ≥0∞) : Submodule ℝ (LpVector p) where
  carrier := {u | ∃ g, CompactSmooth g ∧ Represents u g}
  zero_mem' := ⟨0, ⟨fun _ => contDiff_const, fun _ => HasCompactSupport.zero⟩, fun _ => Lp.coeFn_zero ℝ p EVolume⟩
  add_mem' := by
    rintro u v ⟨g, hg, hr⟩ ⟨h, hh, hs⟩
    exact ⟨g + h, compactSmooth_add hg hh, represents_add hr hs⟩
  smul_mem' := by
    rintro c u ⟨g, hg, hr⟩
    exact ⟨c • g, compactSmooth_smul c hg, represents_smul c hr⟩

private def representative {p : ℝ≥0∞} (u : smoothCore p) : Field :=
  Classical.choose u.property

private theorem representative_spec {p : ℝ≥0∞} (u : smoothCore p) :
    CompactSmooth (representative u) ∧ Represents u.val (representative u) :=
  Classical.choose_spec u.property

private theorem representative_eq {p : ℝ≥0∞} (u : smoothCore p) (g : Field)
    (hg : CompactSmooth g) (hRepr : Represents u.val g) : representative u = g := by
  funext a
  exact Measure.eq_of_ae_eq (((representative_spec u).2 a).symm.trans (hRepr a))
    (((representative_spec u).1.1 a).continuous) ((hg.1 a).continuous)

run_cmd recordBoundary "COMPACT_SMOOTH_CORE_AND_POINTWISE_REPRESENTATIVES_END"

private abbrev kernel (x : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹

private abbrev scalarPotential (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, kernel y * f (x - y) ∂EVolume

private abbrev potential (A : Coefficients) (g : Field) (i : Fin 4) (x : E4) : ℝ :=
  ∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential (g a)) x (basis k)

private theorem scalarPotential_spec (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hCompact : HasCompactSupport f) :
    ContDiff ℝ ∞ (scalarPotential f) ∧
      ∀ x : E4, Integrable (fun y => kernel y * f (x - y)) EVolume := by
  have h :=
    FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian f hf hCompact
  exact ⟨h.1, fun x => (h.2 x).1⟩

private theorem potential_add (A : Coefficients) (g h : Field)
    (hg : CompactSmooth g) (hh : CompactSmooth h) :
    potential A (g + h) = potential A g + potential A h := by
  have specG (a : Fin 4) := scalarPotential_spec (g a) (hg.1 a) (hg.2 a)
  have specH (a : Fin 4) := scalarPotential_spec (h a) (hh.1 a) (hh.2 a)
  have hU (a : Fin 4) :
      scalarPotential ((g + h) a) = scalarPotential (g a) + scalarPotential (h a) := by
    funext x
    change (∫ y : E4, kernel y * (g a (x - y) + h a (x - y)) ∂EVolume) =
      scalarPotential (g a) x + scalarPotential (h a) x
    simp only [mul_add]
    exact integral_add ((specG a).2 x) ((specH a).2 x)
  have hD (k a : Fin 4) (x : E4) :
      fderiv ℝ (scalarPotential ((g + h) a)) x (basis k) =
        fderiv ℝ (scalarPotential (g a)) x (basis k) +
        fderiv ℝ (scalarPotential (h a)) x (basis k) := by
    rw [hU a, fderiv_add ((specG a).1.differentiable (by simp) x)
      ((specH a).1.differentiable (by simp) x), add_apply]
  funext i x
  change (∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential ((g + h) a)) x (basis k)) =
    (∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential (g a)) x (basis k)) +
    (∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential (h a)) x (basis k))
  simp only [hD, mul_add, Finset.sum_add_distrib]

private theorem potential_smul (A : Coefficients) (c : ℝ) (g : Field)
    (hg : CompactSmooth g) : potential A (c • g) = c • potential A g := by
  have hU (a : Fin 4) : scalarPotential ((c • g) a) = c • scalarPotential (g a) := by
    funext x
    change (∫ y : E4, kernel y * (c * g a (x - y)) ∂EVolume) = c * scalarPotential (g a) x
    calc
      _ = ∫ y : E4, c * (kernel y * g a (x - y)) ∂EVolume :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      _ = _ := integral_const_mul c _
  have hD (k a : Fin 4) (x : E4) :
      fderiv ℝ (scalarPotential ((c • g) a)) x (basis k) =
        c * fderiv ℝ (scalarPotential (g a)) x (basis k) := by
    rw [hU a]
    change fderiv ℝ (fun y => c * scalarPotential (g a) y) x (basis k) = _
    have hd := (scalarPotential_spec (g a) (hg.1 a) (hg.2 a)).1.differentiable (by simp) x
    rw [fderiv_const_mul hd c, smul_apply, smul_eq_mul]
  funext i x
  change (∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential ((c • g) a)) x (basis k)) =
    c * (∑ k : Fin 4, ∑ a : Fin 4, A k a i * fderiv ℝ (scalarPotential (g a)) x (basis k))
  simp only [hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

run_cmd recordBoundary "ACTUAL_NEWTON_POTENTIAL_LINEAR_ON_SMOOTH_COMPACT_CORE_END"

private abbrev Estimate (A : Coefficients) (p q : ℝ≥0∞) (C : NNReal) : Prop :=
  ∀ g : Field, CompactSmooth g → ∀ i : Fin 4,
    MemLp (potential A g i) q EVolume ∧
      eLpNorm (potential A g i) q EVolume ≤ (C : ℝ≥0∞) * ∑ a : Fin 4, eLpNorm (g a) p EVolume

private def coreValue {A : Coefficients} {p q : ℝ≥0∞} {C : NNReal}
    (hEst : Estimate A p q C) (u : smoothCore p) : LpVector q :=
  fun i => (hEst (representative u) (representative_spec u).1 i).1.toLp (potential A (representative u) i)

private theorem coreValue_ae {A : Coefficients} {p q : ℝ≥0∞} {C : NNReal}
    (hEst : Estimate A p q C) (u : smoothCore p) (i : Fin 4) :
    (fun x : E4 => coreValue hEst u i x) =ᵐ[EVolume] potential A (representative u) i :=
  (hEst (representative u) (representative_spec u).1 i).1.coeFn_toLp

private def coreLinear {A : Coefficients} {p q : ℝ≥0∞} {C : NNReal}
    (hEst : Estimate A p q C) : smoothCore p →ₗ[ℝ] LpVector q where
  toFun := coreValue hEst
  map_add' := by
    intro u v
    have hu := representative_spec u
    have hv := representative_spec v
    have hRepr := representative_eq (u + v) (representative u + representative v)
      (compactSmooth_add hu.1 hv.1) (represents_add hu.2 hv.2)
    have hQ : potential A (representative (u + v)) =
        potential A (representative u) + potential A (representative v) := by
      rw [hRepr, potential_add A _ _ hu.1 hv.1]
    funext i
    apply Lp.ext
    have hAE := (coreValue_ae hEst (u + v) i).trans (Filter.EventuallyEq.of_eq (congrFun hQ i))
    exact hAE.trans
      (((coreValue_ae hEst u i).add (coreValue_ae hEst v i)).symm.trans
        (Lp.coeFn_add (coreValue hEst u i) (coreValue hEst v i)).symm)
  map_smul' := by
    intro c u
    have hu := representative_spec u
    have hRepr := representative_eq (c • u) (c • representative u)
      (compactSmooth_smul c hu.1) (represents_smul c hu.2)
    have hQ : potential A (representative (c • u)) = c • potential A (representative u) := by
      rw [hRepr, potential_smul A c _ hu.1]
    funext i
    apply Lp.ext
    have hAE := (coreValue_ae hEst (c • u) i).trans (Filter.EventuallyEq.of_eq (congrFun hQ i))
    refine hAE.trans ((Lp.coeFn_smul c (coreValue hEst u i)).trans ?_).symm
    filter_upwards [coreValue_ae hEst u i] with x hx
    exact congrArg (fun t : ℝ => c • t) hx

run_cmd recordBoundary "ACTUAL_WELL_DEFINED_CORE_LINEAR_OPERATOR_END"

section NormedExtension

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private theorem coreValue_norm {A : Coefficients} {C : NNReal}
    (hEst : Estimate A p q C) (u : smoothCore p) : ‖coreValue hEst u‖ ≤ 4 * (C : ℝ) * ‖u‖ := by
  have hC : 0 ≤ (C : ℝ) := NNReal.coe_nonneg _
  have hRealBound : 0 ≤ 4 * (C : ℝ) * ‖u‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hRealBound).2
  intro i
  let g := representative u
  have hIn (a : Fin 4) : eLpNorm (g a) p EVolume = eLpNorm (fun x : E4 => u.val a x) p EVolume :=
    eLpNorm_congr_ae ((representative_spec u).2 a).symm
  have hFinite (a : Fin 4) : eLpNorm (g a) p EVolume ≠ ⊤ := by
    rw [hIn a]
    exact Lp.eLpNorm_ne_top (u.val a)
  have hBound :
      eLpNorm (fun x : E4 => coreValue hEst u i x) q EVolume ≤
        (C : ℝ≥0∞) * ∑ a : Fin 4, eLpNorm (g a) p EVolume :=
    (eLpNorm_congr_ae (coreValue_ae hEst u i)).le.trans
      (hEst g (representative_spec u).1 i).2
  have hSumNorm : (∑ a : Fin 4, eLpNorm (g a) p EVolume).toReal = ∑ a : Fin 4, ‖u.val a‖ := by
    rw [ENNReal.toReal_sum (fun a _ => hFinite a)]
    apply Finset.sum_congr rfl
    intro a _
    rw [hIn a, Lp.norm_def]
  have hPi : (∑ a : Fin 4, ‖u.val a‖) ≤ 4 * ‖u‖ := by
    change (∑ a : Fin 4, ‖u.val a‖) ≤ 4 * ‖u.val‖
    simpa only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      (Pi.sum_norm_apply_le_norm (f := u.val))
  calc
    ‖coreValue hEst u i‖ = (eLpNorm (fun x : E4 => coreValue hEst u i x) q EVolume).toReal :=
      Lp.norm_def _
    _ ≤ ((C : ℝ≥0∞) * ∑ a : Fin 4, eLpNorm (g a) p EVolume).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 (fun a _ => hFinite a))) hBound
    _ = (C : ℝ) * ∑ a : Fin 4, ‖u.val a‖ := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hSumNorm]
    _ ≤ (C : ℝ) * (4 * ‖u‖) := mul_le_mul_of_nonneg_left hPi hC
    _ = _ := by ring

private theorem core_dense (hp : p ≠ ⊤) :
    DenseRange ((smoothCore p).subtypeL : smoothCore p → LpVector p) := by
  let S : Set (Lp ℝ p EVolume) :=
    {u | ∃ g : E4 → ℝ, (fun x : E4 => u x) =ᵐ[EVolume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (μ := EVolume) hp
  have hProd : Dense (Set.pi Set.univ (fun _ : Fin 4 => S)) :=
    dense_pi Set.univ (fun _ _ => hS)
  apply hProd.mono
  intro u hu
  have hr (a : Fin 4) : ∃ g : E4 → ℝ,
      (fun x : E4 => u a x) =ᵐ[EVolume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g :=
    hu a (mem_univ a)
  choose g hAE hCompact hSmooth using hr
  exact ⟨⟨u, g, ⟨hSmooth, hCompact⟩, hAE⟩, rfl⟩

private theorem extend_potential {A : Coefficients} {C : NNReal}
    (hp : p ≠ ⊤) (hEst : Estimate A p q C) :
    ∃ G : LpVector p →L[ℝ] LpVector q, ‖G‖ ≤ 4 * (C : ℝ) ∧
      ∀ g : Field, CompactSmooth g → ∀ (hg : ∀ a : Fin 4, MemLp (g a) p EVolume) (i : Fin 4),
        (fun x : E4 => G (fun a => (hg a).toLp (g a)) i x) =ᵐ[EVolume] potential A g i := by
  let c : ℝ := 4 * (C : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let m : smoothCore p →L[ℝ] LpVector q := (coreLinear hEst).mkContinuous c (coreValue_norm hEst)
  let G := m.extend (smoothCore p).subtypeL
  have hDense : DenseRange ((smoothCore p).subtypeL : smoothCore p → LpVector p) := core_dense hp
  have hIso : Isometry ((smoothCore p).subtypeL : smoothCore p → LpVector p) := isometry_subtype_coe
  have hNorm : ‖G‖ ≤ ‖m‖ := by
    have h := m.opNorm_extend_le (N := (1 : NNReal)) hDense
      (fun u => by change ‖u‖ ≤ (1 : ℝ) * ‖u‖; rw [one_mul])
    simpa only [NNReal.coe_one, one_mul] using h
  have hCoreNorm : ‖m‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc (coreValue_norm hEst)
  refine ⟨G, hNorm.trans hCoreNorm, ?_⟩
  intro g hSmooth hg i
  let u : LpVector p := fun a => (hg a).toLp (g a)
  have hRepr : Represents u g := fun a => (hg a).coeFn_toLp
  let a : smoothCore p := ⟨u, g, hSmooth, hRepr⟩
  have hAction : G u = coreValue hEst a := m.extend_eq hDense hIso.isUniformInducing a
  change (fun x : E4 => G u i x) =ᵐ[EVolume] potential A g i
  rw [hAction]
  simpa only [representative_eq a g hSmooth hRepr] using coreValue_ae hEst a i

end NormedExtension

run_cmd recordBoundary "ACTUAL_DENSE_EXTENSION_AND_OPERATOR_NORM_END"

theorem original_coulomb_newton_potential_whole_l2_and_l3 :
  let μ : Measure E4 := volume;
    let S0 := fun (ξ : Fin 4 → ℝ) =>
      (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
         -ξ 1,  ξ 0, -ξ 3,  ξ 2;
         -ξ 2,  ξ 3,  ξ 0, -ξ 1;
         -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
    let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
    let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
    let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
    let U := fun (g : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
      ∫ y : E4, Φ y * g a (x - y) ∂μ;
    let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
      ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
    let V₂ := Fin 4 → Lp ℝ 2 μ;
    let V₃ := Fin 4 → Lp ℝ 3 μ;
    let V₄ := Fin 4 → Lp ℝ 4 μ;
    let V₁₂ := Fin 4 → Lp ℝ 12 μ;
    ∃ (C₂ C₃ : NNReal) (Q₂ : V₂ →L[ℝ] V₄) (Q₃ : V₃ →L[ℝ] V₁₂),
      0 < C₂ ∧ 0 < C₃ ∧ ‖Q₂‖ ≤ 4 * (C₂ : ℝ) ∧ ‖Q₃‖ ≤ 4 * (C₃ : ℝ) ∧
      ∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        (∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (i : Fin 4),
          (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[μ] Q g i) ∧
        (∀ (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
          (fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x) =ᵐ[μ] Q g i) := by
  intro μ S0 A Φ D U Q V₂ V₃ V₄ V₁₂
  obtain ⟨C₂, C₃, hC₂, hC₃, hParent⟩ :=
    FourCoordinateCoulombPotentialSobolevBounds.original_compact_source_coulomb_newton_potential_sobolev_bounds
  have h₂ : Estimate A 2 4 C₂ := by
    intro g hg i
    have ht := hParent g hg.1 hg.2 i
    exact ⟨ht.1, ht.2.1⟩
  have h₃ : Estimate A 3 12 C₃ := by
    intro g hg i
    exact (hParent g hg.1 hg.2 i).2.2
  obtain ⟨Q₂, hNorm₂, hAction₂⟩ := extend_potential (by simp : (2 : ℝ≥0∞) ≠ ⊤) h₂
  obtain ⟨Q₃, hNorm₃, hAction₃⟩ := extend_potential (by simp : (3 : ℝ≥0∞) ≠ ⊤) h₃
  refine ⟨C₂, C₃, Q₂, Q₃, hC₂, hC₃, hNorm₂, hNorm₃, ?_⟩
  intro g hSmooth hCompact
  exact ⟨hAction₂ g ⟨hSmooth, hCompact⟩, hAction₃ g ⟨hSmooth, hCompact⟩⟩

run_cmd recordBoundary "EXACT_TWO_ORIGINAL_COULOMB_POTENTIAL_OPERATORS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialExtension

set_option linter.ambiguousOpen false
