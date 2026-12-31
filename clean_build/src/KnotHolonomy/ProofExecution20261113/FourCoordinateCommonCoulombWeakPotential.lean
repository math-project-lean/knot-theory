import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientMatrixLp
import KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2L3Approximation
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombPotentialExtension
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombWeakRightInverse
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ENNReal)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCommonCoulombWeakPotential

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B372:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9cdd0a2bdab4_B372_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B372" then
    IO.FS.withFile "B372_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev ScalarLp (r : ℝ≥0∞) := Lp ℝ r EVolume
private abbrev V (r : ℝ≥0∞) := Fin 4 → ScalarLp r
private abbrev J (r : ℝ≥0∞) := Fin 4 → Fin 4 → ScalarLp r
private abbrev Coefficients := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private abbrev ScalarFamily (r : ℝ≥0∞) [Fact (1 ≤ r)] :=
  Fin 4 → Fin 4 → ScalarLp r →L[ℝ] ScalarLp r

private abbrev Gradient (r : ℝ≥0∞) [Fact (1 ≤ r)] := V r →L[ℝ] J r

private abbrev Assembled {r : ℝ≥0∞} [Fact (1 ≤ r)] (A : Coefficients)
    (S : ScalarFamily r) (G : Gradient r) : Prop :=
  ∀ u : V r, ∀ j i : Fin 4, G u j i = ∑ k : Fin 4, ∑ a : Fin 4, A k a i • S j k (u a)

private abbrev ScalarCompatible {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (T : ScalarFamily 2) (S : ScalarFamily r) : Prop :=
  ∀ (j k : Fin 4) (u : ScalarLp 2) (hu : MemLp (fun x : E4 => u x) r EVolume),
    (fun x : E4 => S j k (hu.toLp (fun y : E4 => u y)) x) =ᵐ[EVolume] fun x : E4 => T j k u x

private abbrev GradientFamily (A : Coefficients) (T : ScalarFamily 2)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (b : ℝ) : Prop :=
  ∃ (S : ScalarFamily r) (G : Gradient r),
    (∀ j k : Fin 4, ‖S j k‖ ≤ b ∧
      ∀ (f : ScalarLp 2) (hf : MemLp (fun x : E4 => f x) r EVolume),
        (fun x : E4 => S j k (hf.toLp (fun y : E4 => f y)) x) =ᵐ[EVolume]
          fun x : E4 => T j k f x) ∧
    Assembled A S G ∧ ‖G‖ ≤ 16 * b

private theorem gradient_family_congr (A : Coefficients) (T : ScalarFamily 2) (b : ℝ)
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (h : r = s)
    (hFamily : GradientFamily A T r b) : GradientFamily A T s b := by
  subst s
  exact hFamily

private abbrev GradientCompatible {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (G₂ : Gradient 2) (G : Gradient r) : Prop :=
  ∀ g : Field, ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 EVolume)
    (hr : ∀ a : Fin 4, MemLp (g a) r EVolume) (j i : Fin 4),
      (fun x : E4 => G₂ (fun a => (h₂ a).toLp (g a)) j i x) =ᵐ[EVolume]
        fun x : E4 => G (fun a => (hr a).toLp (g a)) j i x

private theorem assemble_gradient_compatible {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (A : Coefficients) (T : ScalarFamily 2) (S : ScalarFamily r)
    (G₂ : Gradient 2) (G : Gradient r)
    (hAssemble₂ : Assembled A T G₂) (hAssemble : Assembled A S G)
    (hSame : ScalarCompatible T S) : GradientCompatible G₂ G := by
  intro g h₂ hr j i
  let u (a : Fin 4) : ScalarLp 2 := (h₂ a).toLp (g a)
  let v (a : Fin 4) : ScalarLp r := (hr a).toLp (g a)
  let hLift (a : Fin 4) : MemLp (fun x : E4 => u a x) r EVolume :=
    (hr a).ae_eq (h₂ a).coeFn_toLp.symm
  have hRecover (a : Fin 4) : (hLift a).toLp (fun x : E4 => u a x) = v a :=
    (hLift a).toLp_congr (hr a) (h₂ a).coeFn_toLp
  have hScalar (k a : Fin 4) :
      (fun x : E4 => S j k (v a) x) =ᵐ[EVolume] fun x : E4 => T j k (u a) x := by
    have h := hSame j k (u a) (hLift a)
    rw [hRecover a] at h
    exact h
  let f (k a : Fin 4) (x : E4) := T j k (u a) x
  change (fun x : E4 => G₂ u j i x) =ᵐ[EVolume] fun x : E4 => G v j i x
  rw [hAssemble₂ u j i, hAssemble v j i]
  have h₂Read := lp_double_sum_readout (fun k a => A k a i)
    (fun k a => T j k (u a)) f (fun _ _ => Filter.EventuallyEq.rfl)
  have hRead := lp_double_sum_readout (fun k a => A k a i)
    (fun k a => S j k (v a)) f hScalar
  exact h₂Read.trans hRead.symm

private abbrev CoreGradient {r : ℝ≥0∞} [Fact (1 ≤ r)] (Q : Field → Field)
    (G : Gradient r) : Prop :=
  ∀ g : Field, (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
    ∀ (h : ∀ a : Fin 4, MemLp (g a) r EVolume) (j i : Fin 4),
      (fun x : E4 => G (fun a => (h a).toLp (g a)) j i x) =ᵐ[EVolume] direction (Q g i) j

private abbrev CorePotential {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (Q : Field → Field)
    (R : V r →L[ℝ] V s) : Prop :=
  ∀ g : Field, (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
    ∀ (h : ∀ a : Fin 4, MemLp (g a) r EVolume) (i : Fin 4),
      (fun x : E4 => R (fun a => (h a).toLp (g a)) i x) =ᵐ[EVolume] Q g i

private theorem compatible_core_gradient {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (Q : Field → Field) (G₂ : Gradient 2) (G : Gradient r)
    (hCore₂ : CoreGradient Q G₂) (hSame : GradientCompatible G₂ G) : CoreGradient Q G := by
  intro g hSmooth hCompact hr j i
  have h₂ (a : Fin 4) : MemLp (g a) 2 EVolume :=
    (hSmooth a).continuous.memLp_of_hasCompactSupport (hCompact a)
  exact (hSame g h₂ hr j i).symm.trans (hCore₂ g hSmooth hCompact h₂ j i)

run_cmd recordBoundary "ORIGINAL_COMMON_GRADIENT_AND_SMOOTH_CORE_TRANSFER_END"

private def epsilon (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by
  unfold epsilon
  positivity

private theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem approximation_limit {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : ℕ → E4 → ℝ) (g : E4 → ℝ) (hf : ∀ n, MemLp (f n) r EVolume) (hg : MemLp g r EVolume)
    (hError : ∀ n, eLpNorm (fun x => f n x - g x) r EVolume < ENNReal.ofReal (epsilon n)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  have hBound : Tendsto (fun n => ENNReal.ofReal (epsilon n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal epsilon_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => by positivity) (fun n => (hError n).le)

private theorem compact_common_potential (Q : Field → Field)
    (Q₂ : V 2 →L[ℝ] V 4) (Q₃ : V 3 →L[ℝ] V 12)
    (hp₂ : CorePotential Q Q₂) (hp₃ : CorePotential Q Q₃)
    (K : Set E4) (hK : IsCompact K) (g : Field)
    (hSupported : ∀ a : Fin 4, g a =ᵐ[EVolume.restrict Kᶜ] (0 : E4 → ℝ))
    (h₂ : ∀ a : Fin 4, MemLp (g a) 2 EVolume) (h₃ : ∀ a : Fin 4, MemLp (g a) 3 EVolume)
    (i : Fin 4) :
    (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[EVolume]
      fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x := by
  obtain ⟨_, _, _, _, hApprox⟩ :=
    FourCoordinateSupportedL2L3Approximation.original_compact_source_joint_smooth_l2_l3_density
      K univ hK isOpen_univ (subset_univ _)
  have hAt (n : ℕ) (a : Fin 4) := (hApprox (g a) (h₃ a) (hSupported a)).2 (epsilon n) (epsilon_pos n)
  choose f hSmooth hCompact _ hMem₂ hMem₃ hError₂ hError₃ using hAt
  let u₂ (n : ℕ) : V 2 := fun a => (hMem₂ n a).toLp (f n a)
  let u₃ (n : ℕ) : V 3 := fun a => (hMem₃ n a).toLp (f n a)
  let g₂ : V 2 := fun a => (h₂ a).toLp (g a)
  let g₃ : V 3 := fun a => (h₃ a).toLp (g a)
  have ht₂ : Tendsto u₂ atTop (𝓝 g₂) := tendsto_pi_nhds.2 fun a =>
    approximation_limit (fun n => f n a) (g a) (fun n => hMem₂ n a) (h₂ a)
      (fun n => hError₂ n a)
  have ht₃ : Tendsto u₃ atTop (𝓝 g₃) := tendsto_pi_nhds.2 fun a =>
    approximation_limit (fun n => f n a) (g a) (fun n => hMem₃ n a) (h₃ a)
      (fun n => hError₃ n a)
  have hOutput₂ : Tendsto (fun n => Q₂ (u₂ n) i) atTop (𝓝 (Q₂ g₂ i)) :=
    ((continuous_apply i).tendsto _).comp ((Q₂.continuous.tendsto _).comp ht₂)
  have hOutput₃ : Tendsto (fun n => Q₃ (u₃ n) i) atTop (𝓝 (Q₃ g₃ i)) :=
    ((continuous_apply i).tendsto _).comp ((Q₃.continuous.tendsto _).comp ht₃)
  have hAgree (n : ℕ) :
      (fun x : E4 => Q₂ (u₂ n) i x) =ᵐ[EVolume] fun x : E4 => Q₃ (u₃ n) i x :=
    (hp₂ (f n) (hSmooth n) (hCompact n) (hMem₂ n) i).trans
      (hp₃ (f n) (hSmooth n) (hCompact n) (hMem₃ n) i).symm
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hOutput₂)
    (TendstoInMeasure.congr (fun n => (hAgree n).symm) Filter.EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp hOutput₃))

run_cmd recordBoundary "ACTUAL_COMMON_COMPACT_POTENTIAL_FROM_BOTH_LP_LIMITS_END"

theorem original_common_coulomb_weak_right_inverse :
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
    let V₆ := Fin 4 → Lp ℝ 6 μ;
    let J₂ := Fin 4 → Fin 4 → Lp ℝ 2 μ;
    let J₃ := Fin 4 → Fin 4 → Lp ℝ 3 μ;
    let J₆ := Fin 4 → Fin 4 → Lp ℝ 6 μ;
    let C0 := ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * μ.real (Metric.ball (0 : E4) 1));
    let bound := fun p : ℝ =>
      let q := p / (p - 1);
      let K := q * (2 * (689 + 4 * C0) / (q - 1) + 4 / (2 - q));
      ((ENNReal.ofReal (K ^ (p / q))) ^ (1 / p)).toReal;
    ∃ (C₂ C₃ : NNReal) (Q₂ : V₂ →L[ℝ] V₄) (Q₃ : V₃ →L[ℝ] V₁₂)
      (G₂ : V₂ →L[ℝ] J₂) (G₃ : V₃ →L[ℝ] J₃) (G₆ : V₆ →L[ℝ] J₆),
      0 < C₂ ∧ 0 < C₃ ∧ ‖Q₂‖ ≤ 4 * (C₂ : ℝ) ∧ ‖Q₃‖ ≤ 4 * (C₃ : ℝ) ∧
      ‖G₂‖ ≤ 16 ∧ ‖G₃‖ ≤ 16 * bound 3 ∧ ‖G₆‖ ≤ 16 * bound 6 ∧
      (∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        (∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (i : Fin 4),
          (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[μ] Q g i) ∧
        (∀ (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
          (fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x) =ᵐ[μ] Q g i)) ∧
      (∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        ∀ (h : ∀ a : Fin 4, MemLp (g a) 2 μ) (j i : Fin 4),
          (fun x : E4 => G₂ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
      (∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        ∀ (h : ∀ a : Fin 4, MemLp (g a) 3 μ) (j i : Fin 4),
          (fun x : E4 => G₃ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
      (∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, ContDiff ℝ ∞ (g a)) → (∀ a : Fin 4, HasCompactSupport (g a)) →
        ∀ (h : ∀ a : Fin 4, MemLp (g a) 6 μ) (j i : Fin 4),
          (fun x : E4 => G₆ (fun a => (h a).toLp (g a)) j i x) =ᵐ[μ] D (Q g i) j) ∧
      (∀ g : V₂,
        (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => G₂ g j i x * φ x) μ ∧
          Integrable (fun x : E4 => Q₂ g i x * D φ j x) μ ∧
          (∫ x : E4, G₂ g j i x * φ x ∂μ) = -(∫ x : E4, Q₂ g i x * D φ j x ∂μ)) ∧
        (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G₂ g j i x)
          =ᵐ[μ] fun x : E4 => g a x)) ∧
      (∀ g : V₃,
        (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => G₃ g j i x * φ x) μ ∧
          Integrable (fun x : E4 => Q₃ g i x * D φ j x) μ ∧
          (∫ x : E4, G₃ g j i x * φ x ∂μ) = -(∫ x : E4, Q₃ g i x * D φ j x ∂μ)) ∧
        (∀ a : Fin 4, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G₃ g j i x)
          =ᵐ[μ] fun x : E4 => g a x)) ∧
      (∀ g : Fin 4 → E4 → ℝ,
        ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (hp : ∀ a : Fin 4, MemLp (g a) 3 μ) (j i : Fin 4),
          (fun x : E4 => G₂ (fun a => (h₂ a).toLp (g a)) j i x) =ᵐ[μ]
            fun x : E4 => G₃ (fun a => (hp a).toLp (g a)) j i x) ∧
      (∀ g : Fin 4 → E4 → ℝ,
        ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (hp : ∀ a : Fin 4, MemLp (g a) 6 μ) (j i : Fin 4),
          (fun x : E4 => G₂ (fun a => (h₂ a).toLp (g a)) j i x) =ᵐ[μ]
            fun x : E4 => G₆ (fun a => (hp a).toLp (g a)) j i x) ∧
      ∀ (K : Set E4), IsCompact K → ∀ g : Fin 4 → E4 → ℝ,
        (∀ a : Fin 4, g a =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
        ∀ (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ) (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ) (i : Fin 4),
          (fun x : E4 => Q₂ (fun a => (h₂ a).toLp (g a)) i x) =ᵐ[μ]
            fun x : E4 => Q₃ (fun a => (h₃ a).toLp (g a)) i x := by
  intro μ S0 A Φ D U Q V₂ V₃ V₄ V₁₂ V₆ J₂ J₃ J₆ C0 bound
  obtain ⟨C₂, C₃, Q₂, Q₃, hC₂, hC₃, hQ₂, hQ₃, hPotential⟩ :=
    FourCoordinateCoulombPotentialExtension.original_coulomb_newton_potential_whole_l2_and_l3
  have hPotential₂ : CorePotential Q Q₂ := fun g hs hc => (hPotential g hs hc).1
  have hPotential₃ : CorePotential Q Q₃ := fun g hs hc => (hPotential g hs hc).2
  obtain ⟨T, G₂, hT, hAssemble₂, hNorm₂, hAboveTwo⟩ :=
    FourCoordinateNewtonGradientMatrixLp.original_newton_gradient_matrix_whole_lp
  have e₃ : ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) := ENNReal.ofReal_ofNat 3
  have e₆ : ENNReal.ofReal (6 : ℝ) = (6 : ℝ≥0∞) := ENNReal.ofReal_ofNat 6
  letI : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by rw [e₃]; norm_num⟩
  letI : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) := ⟨by rw [e₆]; norm_num⟩
  have hOriginal₃ : GradientFamily A T (ENNReal.ofReal (3 : ℝ)) (bound 3) :=
    hAboveTwo 3 (by norm_num)
  have hOriginal₆ : GradientFamily A T (ENNReal.ofReal (6 : ℝ)) (bound 6) :=
    hAboveTwo 6 (by norm_num)
  have hFamily₃ : GradientFamily A T 3 (bound 3) :=
    gradient_family_congr A T (bound 3) e₃ hOriginal₃
  have hFamily₆ : GradientFamily A T 6 (bound 6) :=
    gradient_family_congr A T (bound 6) e₆ hOriginal₆
  obtain ⟨S₃, G₃, hS₃, hAssemble₃, hNorm₃⟩ := hFamily₃
  obtain ⟨S₆, G₆, hS₆, hAssemble₆, hNorm₆⟩ := hFamily₆
  have hCommon₃ : GradientCompatible G₂ G₃ :=
    assemble_gradient_compatible A T S₃ G₂ G₃ hAssemble₂ hAssemble₃ (fun j k => (hS₃ j k).2)
  have hCommon₆ : GradientCompatible G₂ G₆ :=
    assemble_gradient_compatible A T S₆ G₂ G₆ hAssemble₂ hAssemble₆ (fun j k => (hS₆ j k).2)
  have hCore₂ : CoreGradient Q G₂ := by
    intro g hg hc h₂ j i
    have hU (a : Fin 4) : ContDiff ℝ ∞ (U g a) :=
      (FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
        (g a) (hg a) (hc a)).1
    let g₂ (a : Fin 4) : ScalarLp 2 := (h₂ a).toLp (g a)
    change (fun x : E4 => G₂ g₂ j i x) =ᵐ[μ] D (Q g i) j
    rw [hAssemble₂ g₂ j i]
    have hTerms (k a : Fin 4) :
        (fun x : E4 => T j k (g₂ a) x) =ᵐ[μ] D (D (U g a) k) j :=
      (hT j k).2 (g a) (hg a) (hc a) (h₂ a)
    have hGradient (x : E4) : D (Q g i) j x =
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (D (U g a) k) j x :=
      gradient_double_sum (fun k a => A k a i) (U g) hU j x
    exact (lp_double_sum_readout (fun k a => A k a i) (fun k a => T j k (g₂ a))
      (fun k a => D (D (U g a) k) j) hTerms).trans
        (Filter.Eventually.of_forall fun x => (hGradient x).symm)
  have hCore₃ : CoreGradient Q G₃ := compatible_core_gradient Q G₂ G₃ hCore₂ hCommon₃
  have hCore₆ : CoreGradient Q G₆ := compatible_core_gradient Q G₂ G₆ hCore₂ hCommon₆
  have hWeak₂ := FourCoordinateCoulombWeakRightInverse.original_coulomb_weak_right_inverse_l2
    Q₂ G₂ hPotential₂ hCore₂
  have hWeak₃ := FourCoordinateCoulombWeakRightInverse.original_coulomb_weak_right_inverse_l3
    Q₃ G₃ hPotential₃ hCore₃
  exact ⟨C₂, C₃, Q₂, Q₃, G₂, G₃, G₆, hC₂, hC₃, hQ₂, hQ₃, hNorm₂, hNorm₃, hNorm₆,
    hPotential, hCore₂, hCore₃, hCore₆, hWeak₂, hWeak₃, hCommon₃, hCommon₆,
    compact_common_potential Q Q₂ Q₃ hPotential₂ hPotential₃⟩

run_cmd recordBoundary "EXACT_ORIGINAL_COMMON_WEAK_RIGHT_INVERSE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCommonCoulombWeakPotential

set_option linter.ambiguousOpen false
