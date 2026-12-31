import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakCoulombGradientL6.b458ExponentSix :
    Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakCoulombGradientL6

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B458:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c9ddc25b50f5_B458_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B458" then
    IO.FS.withFile "B458_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ₀ : Measure E4 := volume
private abbrev Field (p : ENNReal) := Fin 4 → Lp ℝ p μ₀
private abbrev Jet (p : ENNReal) := Fin 4 → Fin 4 → Lp ℝ p μ₀

private abbrev Graph (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] :=
  FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r'

private abbrev coefficient (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single k (1 : ℝ)
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private abbrev coulombReadout {p : ENNReal} (w : Jet p) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * w j i x

private abbrev WeakDerivative (j : Fin 4) (u v : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => v x * φ x) μ₀ ∧
    Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis j)) μ₀ ∧
    (∫ x : E4, v x * φ x ∂μ₀) = -(∫ x : E4, u x * fderiv ℝ φ x (basis j) ∂μ₀)

private theorem graph_of_weak_representatives (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ)
    (uLp : Field r) (JLp : Jet p)
    (hU : ∀ i, (fun x : E4 => uLp i x) =ᵐ[μ₀] u i)
    (hJ : ∀ j i, (fun x : E4 => JLp j i x) =ᵐ[μ₀] J j i)
    (hWeak : ∀ j i, WeakDerivative j (u i) (J j i)) :
    WithLp.toLp 1 (uLp, JLp) ∈ Graph p p' r r' := by
  apply (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
    p p' r r' (WithLp.toLp 1 (uLp, JLp))).2
  intro i j φ hφ hκ
  obtain ⟨hJi, hUi, hEq⟩ := hWeak j i φ hφ hκ
  have hTestJ : (fun x : E4 => JLp j i x * φ x) =ᵐ[μ₀]
      fun x : E4 => J j i x * φ x := by
    filter_upwards [hJ j i] with x hx
    rw [hx]
  have hTestU : (fun x : E4 => uLp i x * fderiv ℝ φ x (basis j)) =ᵐ[μ₀]
      fun x : E4 => u i x * fderiv ℝ φ x (basis j) := by
    filter_upwards [hU i] with x hx
    rw [hx]
  refine ⟨hJi.congr hTestJ.symm, hUi.congr hTestU.symm, ?_⟩
  change (∫ x, JLp j i x * φ x ∂μ₀) = -(∫ x, uLp i x * fderiv ℝ φ x (basis j) ∂μ₀)
  rw [integral_congr_ae hTestJ, integral_congr_ae hTestU]
  exact hEq

private theorem original_graph_coulomb_injective (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    (s : ℝ) (hs : 1 < s) (hr : ENNReal.ofReal s = r)
    (u v : Graph p p' r r')
    (h : ∀ a : Fin 4,
      coulombReadout (WithLp.ofLp u.1).2 a =ᵐ[μ₀] coulombReadout (WithLp.ofLp v.1).2 a) :
    u = v := by
  subst r
  exact (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
    p p' s r' hs).2 u v h

private theorem holder_conjugate_ofReal {p q : ℝ} (h : Real.HolderConjugate p q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  ENNReal.holderConjugate_iff.mpr h.inv_add_inv_ennreal

run_cmd recordBoundary "ORIGINAL_WEAK_REPRESENTATIVES_AND_INJECTIVITY_READY"

theorem original_flat_coulomb_actual_weak_gradient_by_l6_inverse :
  let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let WD := fun (j : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * D φ j x) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * D φ j x ∂μ);
  let V6 := Fin 4 → Lp ℝ 6 μ;
  let J6 := Fin 4 → Fin 4 → Lp ℝ 6 μ;
  ∃ (G6 : V6 →L[ℝ] J6) (C : ℝ), 0 < C ∧ ‖G6‖ ≤ C ∧
  ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) (f : Fin 4 → E4 → ℝ),
    (∀ i, MemLp (u i) 4 μ) →
    (∀ j i, MemLp (J j i) 2 μ ∧ WD j (u i) (J j i)) →
    (∀ a, MemLp (f a) 2 μ) →
    ∀ (h6 : ∀ a, MemLp (f a) 6 μ),
    (∀ a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J j i x) =ᵐ[μ] f a) →
    let fv : V6 := fun a => (h6 a).toLp (f a);
    (∀ j i, (fun x : E4 => G6 fv j i x) =ᵐ[μ] J j i) ∧
    ‖G6 fv‖ ≤ C * ‖fv‖ := by
  intro μ S A D WD V6 J6
  let p₃' : ENNReal := ENNReal.ofReal (3 / 2)
  let r₄' : ENNReal := ENNReal.ofReal (4 / 3)
  let r₁₂' : ENNReal := ENNReal.ofReal (12 / 11)
  letI : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ENNReal)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ p₃') := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  letI : Fact (1 ≤ r₄') := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  letI : Fact (1 ≤ r₁₂') := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  letI : ENNReal.HolderConjugate 3 p₃' := by
    simpa only [p₃', ENNReal.ofReal_ofNat] using
      holder_conjugate_ofReal (p := 3) (q := 3 / 2) (Real.holderConjugate_iff.mpr (by norm_num))
  letI : ENNReal.HolderConjugate 4 r₄' := by
    simpa only [r₄', ENNReal.ofReal_ofNat] using
      holder_conjugate_ofReal (p := 4) (q := 4 / 3) (Real.holderConjugate_iff.mpr (by norm_num))
  letI : ENNReal.HolderConjugate 12 r₁₂' := by
    simpa only [r₁₂', ENNReal.ofReal_ofNat] using
      holder_conjugate_ofReal (p := 12) (q := 12 / 11) (Real.holderConjugate_iff.mpr (by norm_num))
  obtain ⟨_, _, _, _, G₂, _, G₆,
    _, _, _, _, _, _, _, _, _, _, _, hWeak₂, _, _, hCommonG₂₆, _,
    T₂, _, hT₂, _, _, _⟩ :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      2 p₃' r₄' r₁₂'
  let C : ℝ := ‖G₆‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound : ‖G₆‖ ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨G₆, C, hC, hBound, ?_⟩
  intro u J f hU hJ h₂ h₆ hEquation fv
  let uLp : Field 4 := fun i => (hU i).toLp (u i)
  let JLp : Jet 2 := fun j i => (hJ j i).1.toLp (J j i)
  let fv₂ : Field 2 := fun a => (h₂ a).toLp (f a)
  have hURep (i : Fin 4) : (fun x : E4 => uLp i x) =ᵐ[μ₀] u i := (hU i).coeFn_toLp
  have hJRep (j i : Fin 4) : (fun x : E4 => JLp j i x) =ᵐ[μ₀] J j i :=
    (hJ j i).1.coeFn_toLp
  let w : Graph 2 2 4 r₄' := ⟨WithLp.toLp 1 (uLp, JLp),
    graph_of_weak_representatives 2 2 4 r₄' u J uLp JLp hURep hJRep (fun j i => (hJ j i).2)⟩
  have hReadout (a : Fin 4) : coulombReadout JLp a =ᵐ[μ₀] f a := by
    have hAll : ∀ᵐ x : E4 ∂μ₀, ∀ j i, JLp j i x = J j i x :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun i => hJRep j i
    refine (show coulombReadout JLp a =ᵐ[μ₀]
      (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * J j i x) from ?_).trans
      (hEquation a)
    filter_upwards [hAll] with x hx
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => congrArg (coefficient j a i * ·) (hx j i)
  have hTJet : (WithLp.ofLp (T₂ fv₂).1).2 = G₂ fv₂ :=
    congrArg (fun z : WithLp 1 (Field 4 × Jet 2) => (WithLp.ofLp z).2) (hT₂ fv₂)
  have hSame : w = T₂ fv₂ := by
    apply original_graph_coulomb_injective 2 2 4 r₄' 4 (by norm_num)
      (ENNReal.ofReal_ofNat 4)
    intro a
    have hSolver := ((hWeak₂ fv₂).2 a).trans (h₂ a).coeFn_toLp
    change coulombReadout JLp a =ᵐ[μ₀] coulombReadout (WithLp.ofLp (T₂ fv₂).1).2 a
    rw [hTJet]
    exact (hReadout a).trans hSolver.symm
  have hSameJet : JLp = G₂ fv₂ := by
    change (WithLp.ofLp w.1).2 = G₂ fv₂
    rw [hSame]
    exact hTJet
  refine ⟨?_, (G₆.le_opNorm fv).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg fv))⟩
  intro j i
  refine (hCommonG₂₆ f h₂ h₆ j i).symm.trans ?_
  change (fun x : E4 => G₂ fv₂ j i x) =ᵐ[μ₀] J j i
  rw [← hSameJet]
  exact hJRep j i

run_cmd recordBoundary "SAME_ORIGINAL_WEAK_JET_IDENTIFIED_WITH_FIXED_L6_INVERSE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakCoulombGradientL6
