import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombDifferentialProducts
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientMatrixLp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B362:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_116097559c58_B362_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B362" then
    IO.FS.withFile "B362_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev Field := Fin 4 → E4 → ℝ
private abbrev direction (f : E4 → ℝ) (k : Fin 4) := fun x : E4 => fderiv ℝ f x (basis k)

private theorem direction_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 4) :
    ContDiff ℝ ∞ (direction f k) := by
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hDerivative.clm_apply contDiff_const

private theorem direction_sum {f : Field} (hf : ∀ a : Fin 4, ContDiff ℝ ∞ (f a))
    (j : Fin 4) (x : E4) :
    direction (fun y => ∑ a : Fin 4, f a y) j x = ∑ a : Fin 4, direction (f a) j x := by
  have h (a : Fin 4) (_ : a ∈ (Finset.univ : Finset (Fin 4))) :
      DifferentiableAt ℝ (f a) x := (hf a).differentiable (by simp) x
  unfold direction
  rw [fderiv_fun_sum h]
  let eval := ContinuousLinearMap.apply ℝ ℝ (basis j)
  change eval (∑ a : Fin 4, fderiv ℝ (f a) x) = ∑ a : Fin 4, eval (fderiv ℝ (f a) x)
  exact map_sum eval (fun a : Fin 4 => fderiv ℝ (f a) x) Finset.univ

private theorem gradient_double_sum (M : Fin 4 → Fin 4 → ℝ)
    (f : Field) (hf : ∀ a : Fin 4, ContDiff ℝ ∞ (f a)) (j : Fin 4) (x : E4) :
    direction (fun y => ∑ k : Fin 4, ∑ a : Fin 4, M k a * direction (f a) k y) j x =
      ∑ k : Fin 4, ∑ a : Fin 4, M k a * direction (direction (f a) k) j x := by
  have hTerm (k a : Fin 4) :
      ContDiff ℝ ∞ (fun y => M k a * direction (f a) k y) :=
    contDiff_const.mul (direction_smooth (hf a) k)
  have hRow (k : Fin 4) : ContDiff ℝ ∞ (fun y => ∑ a : Fin 4, M k a * direction (f a) k y) :=
    ContDiff.sum fun a _ => hTerm k a
  rw [direction_sum hRow]
  apply Finset.sum_congr rfl
  intro k _
  rw [direction_sum (hTerm k)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [direction, fderiv_const_mul ((direction_smooth (hf a) k).differentiable (by simp) x),
    smul_apply, smul_eq_mul]

private theorem lp_double_sum_readout {r : ℝ≥0∞}
    (M : Fin 4 → Fin 4 → ℝ) (t : Fin 4 → Fin 4 → Lp ℝ r EVolume)
    (f : Fin 4 → Fin 4 → E4 → ℝ)
    (ht : ∀ k a : Fin 4, (fun x => t k a x) =ᵐ[EVolume] f k a) :
    (fun x : E4 => (∑ k : Fin 4, ∑ a : Fin 4, M k a • t k a) x)
      =ᵐ[EVolume] fun x => ∑ k : Fin 4, ∑ a : Fin 4, M k a * f k a x := by
  let row (k : Fin 4) := ∑ a : Fin 4, M k a • t k a
  have hRow : ∀ᵐ x : E4 ∂EVolume, ∀ k : Fin 4,
      row k x = ∑ a : Fin 4, (M k a • t k a) x :=
    ae_all_iff.2 fun k => Lp.coeFn_fun_finsetSum Finset.univ (fun a : Fin 4 => M k a • t k a)
  have hTerms : ∀ᵐ x : E4 ∂EVolume, ∀ k a : Fin 4,
      (M k a • t k a) x = M k a * f k a x := by
    apply ae_all_iff.2
    intro k
    apply ae_all_iff.2
    intro a
    filter_upwards [Lp.coeFn_smul (M k a) (t k a), ht k a] with x hScale hValue
    exact hScale.trans (show M k a * t k a x = M k a * f k a x by rw [hValue])
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ row, hRow, hTerms] with x hSum hxRow hTerm
  change (∑ k : Fin 4, row k) x = _
  rw [hSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hxRow k]
  exact Finset.sum_congr rfl fun a _ => hTerm k a

run_cmd recordBoundary "ACTUAL_DIFFERENTIATED_COEFFICIENTS_AND_LP_READOUT_END"

theorem original_flat_coulomb_newton_right_inverse_and_gradient :
  let μ : Measure E4 := volume;
    let H := Lp ℝ 2 μ;
    let A0 := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
    let C := A0 * (2 * μ.real (Metric.ball (0 : E4) 1));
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
    let L := fun (w : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
      ∑ k : Fin 4, ∑ i : Fin 4, A k a i * D (w i) k x;
    let Q := fun (g : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
      ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (U g a) k x;
    ∃ G₂ : (Fin 4 → H) →L[ℝ] (Fin 4 → Fin 4 → H),
      ‖G₂‖ ≤ 16 ∧
      (∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        (∀ i : Fin 4, ContDiff ℝ ∞ (Q g i)) ∧
        (∀ a : Fin 4, ∀ x : E4, L (Q g) a x = g a x) ∧
        ∀ (hg : ∀ a : Fin 4, MemLp (g a) 2 μ) (j i : Fin 4),
          (fun x : E4 => G₂ (fun a => (hg a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
      ∀ (p : ℝ) (hp : 2 < p),
        let q : ℝ := p / (p - 1);
        let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
        let r := ENNReal.ofReal p;
        letI : Fact (1 ≤ r) := ⟨by
          simpa only [ENNReal.ofReal_one] using
            (ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))⟩;
        let F := Lp ℝ r μ;
        let B := (ENNReal.ofReal (K ^ (p / q))) ^ (1 / p);
        ∃ G : (Fin 4 → F) →L[ℝ] (Fin 4 → Fin 4 → F),
          ‖G‖ ≤ 16 * B.toReal ∧
          ∀ g : Fin 4 → E4 → ℝ,
            (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
            ∀ (hg : ∀ a : Fin 4, MemLp (g a) r μ) (j i : Fin 4),
              (fun x : E4 => G (fun a => (hg a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j := by
  intro μ H A0 C S0 A Φ D U L Q
  obtain ⟨T, G₂, hT, hAssemble₂, hNorm₂, hAboveTwo⟩ :=
    FourCoordinateNewtonGradientMatrixLp.original_newton_gradient_matrix_whole_lp
  have hPotential (g : Field) (hg : ∀ a : Fin 4, ContDiff ℝ ∞ (g a))
      (hCompact : ∀ a : Fin 4, HasCompactSupport (g a)) :
      (∀ a : Fin 4, ContDiff ℝ ∞ (U g a)) ∧
      ∀ a : Fin 4, ∀ x : E4, (∑ k : Fin 4, D (D (U g a) k) k x) = g a x := by
    have hCore (a : Fin 4) :=
      FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
        (g a) (hg a) (hCompact a)
    exact ⟨fun a => (hCore a).1, fun a x => ((hCore a).2 x).2.2.2⟩
  have hReadGradient (g : Field) (hg : ∀ a : Fin 4, ContDiff ℝ ∞ (U g a))
      (j i : Fin 4) (x : E4) :
      D (Q g i) j x =
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (D (U g a) k) j x :=
    gradient_double_sum (fun k a => A k a i) (U g) hg j x
  refine ⟨G₂, hNorm₂, ?_, ?_⟩
  · intro g hg hCompact
    obtain ⟨hSmooth, hLaplacian⟩ := hPotential g hg hCompact
    have hNormal :=
      FourCoordinateCoulombDifferentialProducts.original_flat_coulomb_differential_normal_products
        (U g) hSmooth
    refine ⟨fun i => (hNormal.1 i).2, fun a x => ((hNormal.2.1 a x).2).trans (hLaplacian a x), ?_⟩
    intro hMem j i
    let g₂ (a : Fin 4) : H := (hMem a).toLp (g a)
    change (fun x : E4 => G₂ g₂ j i x) =ᵐ[μ] D (Q g i) j
    rw [hAssemble₂ g₂ j i]
    have hScalar (k a : Fin 4) :
        (fun x : E4 => T j k (g₂ a) x) =ᵐ[μ] D (D (U g a) k) j :=
      (hT j k).2 (g a) (hg a) (hCompact a) (hMem a)
    exact (lp_double_sum_readout (fun k a => A k a i) (fun k a => T j k (g₂ a))
      (fun k a => D (D (U g a) k) j) hScalar).trans
      (Filter.Eventually.of_forall fun x => (hReadGradient g hSmooth j i x).symm)
  · intro p hp q K r F B
    obtain ⟨S, G, hAgree, hAssemble, hNorm⟩ := hAboveTwo p hp
    refine ⟨G, hNorm, ?_⟩
    intro g hg hCompact hMem j i
    have hSmooth := (hPotential g hg hCompact).1
    let hMem₂ (a : Fin 4) : MemLp (g a) 2 μ :=
      (hg a).continuous.memLp_of_hasCompactSupport (hCompact a)
    let g₂ (a : Fin 4) : H := (hMem₂ a).toLp (g a)
    let gLp (a : Fin 4) : F := (hMem a).toLp (g a)
    have hRepr₂ (a : Fin 4) : (fun x : E4 => g₂ a x) =ᵐ[μ] g a :=
      (hMem₂ a).coeFn_toLp
    let hInput (a : Fin 4) : MemLp (fun x : E4 => g₂ a x) r μ :=
      (hMem a).ae_eq (hRepr₂ a).symm
    have hRepr (a : Fin 4) : (hInput a).toLp (fun x : E4 => g₂ a x) = gLp a :=
      Lp.ext (((hInput a).coeFn_toLp.trans (hRepr₂ a)).trans (hMem a).coeFn_toLp.symm)
    have hScalar (k a : Fin 4) :
        (fun x : E4 => S j k (gLp a) x) =ᵐ[μ] D (D (U g a) k) j := by
      have hBridge := (hAgree j k).2 (g₂ a) (hInput a)
      rw [hRepr a] at hBridge
      exact hBridge.trans ((hT j k).2 (g a) (hg a) (hCompact a) (hMem₂ a))
    change (fun x : E4 => G gLp j i x) =ᵐ[μ] D (Q g i) j
    rw [hAssemble gLp j i]
    exact (lp_double_sum_readout (fun k a => A k a i) (fun k a => S j k (gLp a))
      (fun k a => D (D (U g a) k) j) hScalar).trans
      (Filter.Eventually.of_forall fun x => (hReadGradient g hSmooth j i x).symm)

run_cmd recordBoundary "ACTUAL_SMOOTH_COULOMB_RIGHT_INVERSE_AND_WHOLE_GRADIENT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombNewtonPotential

set_option linter.ambiguousOpen false
