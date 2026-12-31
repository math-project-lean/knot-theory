import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential
import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevNoncompact
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialLpDecay

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped NNReal
open scoped BigOperators
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialSobolevBounds

private abbrev volume4 : Measure E4 := volume
private abbrev Field := Fin 4 → E4 → ℝ
private abbrev LpField (p : ENNReal) := Fin 4 → Lp ℝ p volume4
private abbrev GradOp (p : ENNReal) [Fact (1 ≤ p)] :=
  LpField p →L[ℝ] (Fin 4 → LpField p)

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B366:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem coordinate_gradient_bound {p : ENNReal} [Fact (1 ≤ p)] (G : GradOp p)
    (g : Field) (hg : ∀ a : Fin 4, MemLp (g a) p volume4) (j i : Fin 4) (h : E4 → ℝ)
    (hAE : (fun x : E4 => G (fun a => (hg a).toLp (g a)) j i x) =ᵐ[volume4] h) :
    MemLp h p volume4 ∧
      eLpNorm h p volume4 ≤ (‖G‖₊ : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) p volume4 := by
  let input (a : Fin 4) : Lp ℝ p volume4 := (hg a).toLp (g a)
  let output := G input j i
  have hRep : (output : E4 → ℝ) =ᵐ[volume4] h := hAE
  have hInputNorm : ‖input‖ ≤ ∑ a : Fin 4, ‖input a‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun a _ => norm_nonneg (input a)))).2 ?_
    intro a
    exact Finset.single_le_sum (fun b _ => norm_nonneg (input b)) (Finset.mem_univ a)
  have hNorm : ‖output‖ ≤ ‖G‖ * ∑ a : Fin 4, ‖input a‖ := calc
    ‖output‖ ≤ ‖G input j‖ := norm_le_pi_norm (G input j) i
    _ ≤ ‖G input‖ := norm_le_pi_norm (G input) j
    _ ≤ ‖G‖ * ‖input‖ := G.le_opNorm input
    _ ≤ ‖G‖ * ∑ a : Fin 4, ‖input a‖ := mul_le_mul_of_nonneg_left hInputNorm (norm_nonneg G)
  have hEnorm : ‖output‖ₑ ≤ ‖G‖ₑ * ∑ a : Fin 4, ‖input a‖ₑ := by
    have hOfReal := ENNReal.ofReal_le_ofReal hNorm
    simpa only [ENNReal.ofReal_mul (norm_nonneg G),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => norm_nonneg (input a)), ofReal_norm] using hOfReal
  refine ⟨(memLp_congr_ae hRep).mp (Lp.memLp output), ?_⟩
  have hInput (a : Fin 4) : ‖input a‖ₑ = eLpNorm (g a) p volume4 := Lp.enorm_toLp (hg a)
  rw [← eLpNorm_congr_ae hRep, ← Lp.enorm_def]
  simpa only [hInput, enorm_eq_nnnorm G] using hEnorm

run_cmd recordBoundary "ACTUAL_LP_COORDINATE_GRADIENT_ESTIMATES_END"

private abbrev sobolevConstant (p : NNReal) [Fact (1 ≤ (p : ENNReal))]
    (G : GradOp (p : ENNReal)) : NNReal :=
  eLpNormLESNormFDerivOfEqInnerConst volume4 (p : ℝ) * (∑ _ : Fin 4, ‖G‖₊) + 1

private theorem sobolev_from_gradient (p pstar : NNReal) [Fact (1 ≤ (p : ENNReal))]
    (hp : 1 ≤ p) (hp4 : p < 4) (hpstar : 0 < pstar)
    (hstar : ((pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (4 : ℝ)⁻¹))
    (G : GradOp (p : ENNReal)) (g : Field)
    (hg : ∀ a : Fin 4, MemLp (g a) (p : ENNReal) volume4)
    (i : Fin 4) (q : E4 → ℝ) (hq : ContDiff ℝ ∞ q) (hqMem : MemLp q (p : ENNReal) volume4)
    (hAE : ∀ j : Fin 4, (fun x : E4 => G (fun a => (hg a).toLp (g a)) j i x)
      =ᵐ[volume4] (fun x : E4 => fderiv ℝ q x (basis j))) :
    MemLp q (pstar : ENNReal) volume4 ∧
      eLpNorm q (pstar : ENNReal) volume4 ≤
        (sobolevConstant p G : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) (p : ENNReal) volume4 := by
  let d (j : Fin 4) (x : E4) := fderiv ℝ q x (basis j)
  let B := eLpNormLESNormFDerivOfEqInnerConst volume4 (p : ℝ)
  let inputSum := ∑ a : Fin 4, eLpNorm (g a) (p : ENNReal) volume4
  have hGrad (j : Fin 4) :=
    coordinate_gradient_bound G g hg j i (d j) (hAE j)
  obtain ⟨hqStar, hSobolev⟩ :=
    FourCoordinateSmoothSobolevNoncompact.original_four_coordinate_smooth_homogeneous_sobolev
      p pstar hp hp4 hpstar hstar q hq hqMem (fun j => (hGrad j).1)
  refine ⟨hqStar, ?_⟩
  have hSum : (∑ j : Fin 4, eLpNorm (d j) (p : ENNReal) volume4) ≤
      (∑ _ : Fin 4, (‖G‖₊ : ENNReal)) * inputSum := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => (hGrad j).2)
  have hCoefficient :
      ((B : ENNReal) * ∑ _ : Fin 4, (‖G‖₊ : ENNReal)) ≤ (sobolevConstant p G : ENNReal) := by
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right (zero_le_one : (0 : NNReal) ≤ 1)
  calc
    eLpNorm q (pstar : ENNReal) volume4
        ≤ (B : ENNReal) * ∑ j : Fin 4, eLpNorm (d j) (p : ENNReal) volume4 := hSobolev
    _ ≤ (B : ENNReal) * ((∑ _ : Fin 4, (‖G‖₊ : ENNReal)) * inputSum) :=
      mul_le_mul_right hSum _
    _ = ((B : ENNReal) * ∑ _ : Fin 4, (‖G‖₊ : ENNReal)) * inputSum := (mul_assoc _ _ _).symm
    _ ≤ (sobolevConstant p G : ENNReal) * inputSum := mul_le_mul_left hCoefficient _

run_cmd recordBoundary "ACTUAL_NONCOMPACT_SOBOLEV_COMPOSITION_END"

theorem original_compact_source_coulomb_newton_potential_sobolev_bounds :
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
      ∃ (C₂ C₃ : NNReal), 0 < C₂ ∧ 0 < C₃ ∧
        ∀ g : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
          ∀ i : Fin 4,
            MemLp (Q g i) 4 μ ∧
            eLpNorm (Q g i) 4 μ ≤ (C₂ : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) 2 μ ∧
            MemLp (Q g i) 12 μ ∧
            eLpNorm (Q g i) 12 μ ≤ (C₃ : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) 3 μ := by
  intro μ S0 A Φ D U Q
  obtain ⟨G₂, _, hCore₂, hHigher⟩ :=
    FourCoordinateCoulombNewtonPotential.original_flat_coulomb_newton_right_inverse_and_gradient
  let p₃ : NNReal := (3 : ℝ).toNNReal
  have hp₃ : p₃ = 3 := Real.toNNReal_ofNat 3
  letI : Fact (1 ≤ ((2 : NNReal) : ENNReal)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (p₃ : ENNReal)) := ⟨by rw [hp₃]; norm_num⟩
  obtain ⟨G₃, _, hCore₃⟩ := hHigher (3 : ℝ) (by norm_num)
  let C₂ := sobolevConstant 2 G₂
  let C₃ := sobolevConstant p₃ G₃
  have hC₂ : 0 < C₂ := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hC₃ : 0 < C₃ := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hDecay :=
    FourCoordinateCoulombPotentialLpDecay.original_compact_source_coulomb_newton_potential_memLp
  refine ⟨C₂, C₃, hC₂, hC₃, ?_⟩
  intro g hg hCompact i
  have hg₂ (a : Fin 4) : MemLp (g a) 2 volume4 :=
    (hg a).continuous.memLp_of_hasCompactSupport (hCompact a)
  have hg₃ (a : Fin 4) : MemLp (g a) (p₃ : ENNReal) volume4 :=
    (hg a).continuous.memLp_of_hasCompactSupport (hCompact a)
  have hq : ContDiff ℝ ∞ (Q g i) := (hCore₂ g hg hCompact).1 i
  have hq₂ : MemLp (Q g i) 2 volume4 := by
    simpa only [ENNReal.ofReal_ofNat] using hDecay g hg hCompact (2 : ℝ) (by norm_num) i
  have hq₃ : MemLp (Q g i) (p₃ : ENNReal) volume4 :=
    hDecay g hg hCompact (3 : ℝ) (by norm_num) i
  have hBound₂ : MemLp (Q g i) 4 volume4 ∧ eLpNorm (Q g i) 4 volume4 ≤
      (C₂ : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) 2 volume4 :=
    sobolev_from_gradient 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) G₂ g hg₂ i (Q g i) hq hq₂
      (fun j => (hCore₂ g hg hCompact).2.2 hg₂ j i)
  have hBound₃ : MemLp (Q g i) 12 volume4 ∧ eLpNorm (Q g i) 12 volume4 ≤
      (C₃ : ENNReal) * ∑ a : Fin 4, eLpNorm (g a) (p₃ : ENNReal) volume4 :=
    sobolev_from_gradient p₃ 12 (by rw [hp₃]; norm_num) (by rw [hp₃]; norm_num)
      (by norm_num) (by rw [hp₃]; norm_num) G₃ g hg₃ i (Q g i) hq hq₃
        (fun j => hCore₃ g hg hCompact hg₃ j i)
  exact ⟨hBound₂.1, hBound₂.2, hBound₃.1, by
    simpa only [hp₃, ENNReal.coe_ofNat] using hBound₃.2⟩

run_cmd recordBoundary "EXACT_L2_L4_AND_L3_L12_ORIGINAL_Q_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialSobolevBounds
