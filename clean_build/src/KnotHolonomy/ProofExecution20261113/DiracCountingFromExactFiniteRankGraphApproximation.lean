import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.DiracCountingFromExactFiniteRankGraphApproximation

open Set LinearMap Module Submodule Complex
open scoped BigOperators _root_.Topology InnerProductSpace ComplexConjugate

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B467:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e856f792db99_B467_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B467" then
    IO.FS.withFile "B467_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem orthonormal_sum_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {J : Type v} [Fintype J] {b : J → H}
    (hb : Orthonormal ℂ b) (a : J → ℂ) :
    ‖∑ i : J, a i • b i‖ ^ 2 = ∑ i : J, ‖a i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hb.inner_sum a a Finset.univ]
  change Complex.reCLM (∑ i : J, conj (a i) * a i) = _
  rw [map_sum]
  simp only [Complex.conj_mul', Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]

run_cmd recordBoundary "ORTHONORMAL_FINITE_ENERGY"

theorem original_same_dirac_finite_band_card_le_approximation_rank :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (I : Type v) [DecidableEq I]
    (D : H →ₗ.[ℂ] H) (b : I → H) (ev : I → ℝ),
    Orthonormal ℂ b →
    (∀ i : I, (b i, (ev i : ℂ) • b i) ∈ D.graph) →
    let G := D.graph;
    let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
    ∀ (A : G →L[ℂ] H) [FiniteDimensional ℂ A.range] (R ε : ℝ),
      0 ≤ R → 0 ≤ ε → ε * (1 + R) < 1 →
      (∀ w : G, ‖j w - A w‖ ≤ ε * ‖w‖) →
      ∀ V : Finset I, (∀ i ∈ V, |ev i| ≤ R) →
        V.card ≤ Module.finrank ℂ A.range := by
  intro H _ _ I _ D b ev hb hGraph G j A _ R ε hR hε hSmall hErr V hV
  classical
  let bV : V → H := fun i => b (i : I)
  have hbV : Orthonormal ℂ bV := hb.comp Subtype.val Subtype.val_injective
  let w : V → G := fun i => ⟨(bV i, (ev (i : I) : ℂ) • bV i), hGraph (i : I)⟩
  let lift : (V → ℂ) →ₗ[ℂ] G := ∑ i : V, (LinearMap.proj i).smulRight (w i)
  have hLift (c : V → ℂ) : lift c = ∑ i : V, c i • w i := by
    simp only [lift, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL
  have hx (c : V → ℂ) : j (lift c) = ∑ i : V, c i • bV i := by
    rw [hLift, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]; rfl
  have hy (c : V → ℂ) :
      F (lift c) = ∑ i : V, (c i * (ev (i : I) : ℂ)) • bV i := by
    rw [hLift, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change c i • ((ev (i : I) : ℂ) • bV i) = (c i * (ev (i : I) : ℂ)) • bV i
    rw [smul_smul]
  have hOutput (c : V → ℂ) : ‖F (lift c)‖ ≤ R * ‖j (lift c)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
    rw [hy, hx, mul_pow, orthonormal_sum_norm_sq hbV, orthonormal_sum_norm_sq hbV,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : ‖(ev (i : I) : ℂ)‖ ≤ R := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hV (i : I) i.2
    rw [norm_mul, mul_pow, mul_comm (‖c i‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hR).mpr hi) (sq_nonneg _)
  have hBound (c : V → ℂ) : ‖lift c‖ ≤ (1 + R) * ‖j (lift c)‖ := by
    change ‖(lift c : H × H)‖ ≤ _
    rw [Prod.norm_def]
    change max ‖j (lift c)‖ ‖F (lift c)‖ ≤ _
    have hOne : (1 : ℝ) ≤ 1 + R := le_add_of_nonneg_right hR
    have hR' : R ≤ 1 + R := le_add_of_nonneg_left zero_le_one
    refine max_le ?_ ((hOutput c).trans (mul_le_mul_of_nonneg_right hR' (norm_nonneg _)))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg (j (lift c)))
  let intoRange : (V → ℂ) →ₗ[ℂ] A.range := A.toLinearMap.rangeRestrict.comp lift
  have hInjective : Function.Injective intoRange := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hZero : A (lift c) = 0 := congrArg (fun y : A.range => (y : H)) hc
    have hPressure : ‖j (lift c)‖ ≤ (ε * (1 + R)) * ‖j (lift c)‖ := by
      calc
        ‖j (lift c)‖ ≤ ε * ‖lift c‖ := by simpa only [hZero, sub_zero] using hErr (lift c)
        _ ≤ ε * ((1 + R) * ‖j (lift c)‖) := mul_le_mul_of_nonneg_left (hBound c) hε
        _ = (ε * (1 + R)) * ‖j (lift c)‖ := (mul_assoc _ _ _).symm
    have hNormZero : ‖j (lift c)‖ = 0 := by
      by_cases h : 0 = ‖j (lift c)‖
      · exact h.symm
      · have hPos : 0 < ‖j (lift c)‖ := lt_of_le_of_ne (norm_nonneg _) h
        have hStrict := mul_lt_mul_of_pos_right hSmall hPos
        rw [one_mul] at hStrict
        exact False.elim ((not_lt_of_ge hPressure) hStrict)
    have hxZero : j (lift c) = 0 := norm_eq_zero.mp hNormZero
    funext i
    change c i = 0
    rw [← hbV.inner_right_fintype c i, ← hx c, hxZero, inner_zero_right]
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hInjective

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.DiracCountingFromExactFiniteRankGraphApproximation
