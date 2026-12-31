import KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility
import KnotHolonomy.ProofExecution20261113.S4FiniteCenterHeatCutoffs
import KnotHolonomy.ProofExecution20261113.S4LiftPhysicalHeatPatch
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B666:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eee3cf601d86_B666_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B666" then
    IO.FS.withFile "B666_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4FinitePhysicalHeatPatchAssembly

universe u

run_cmd recordBoundary "BEGIN"

private theorem averaged_norm_le {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hone : ∑ i, r i = 1)
    (f : ι → F) {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, r i • f i‖ ≤ B := by
  calc
    _ ≤ ∑ i, ‖r i • f i‖ := norm_sum_le _ _
    _ = ∑ i, r i * ‖f i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr i)]
    _ ≤ ∑ i, r i * B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hr i))
    _ = B := by rw [← Finset.sum_mul, hone, one_mul]

section SmoothLinearSums

variable {X N H : Type*} [TopologicalSpace X] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [TopologicalSpace H] [ChartedSpace H X] {I : ModelWithCorners ℝ N H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smooth_const_weighted_sum {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (f : ι → X → F) (hf : ∀ i, ContMDiff I 𝓘(ℝ,F) ∞ (f i)) :
    ContMDiff I 𝓘(ℝ,F) ∞ (fun x => ∑ i ∈ s, r i • f i x) :=
  ContMDiff.sum (fun i _ => by
    have hr : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : X => r i) := contMDiff_const
    exact hr.smul (hf i))

private theorem finite_smooth_linear {ι : Type*} (D : (X → F) → X → F)
    (hD : ∀ f g : X → F, ContMDiff I 𝓘(ℝ,F) ∞ f → ContMDiff I 𝓘(ℝ,F) ∞ g →
      ∀ a b : ℝ, ∀ q : X, D (fun x => a • f x + b • g x) q = a • D f q + b • D g q)
    (s : Finset ι) (r : ι → ℝ) (f : ι → X → F)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,F) ∞ (f i)) (q : X) :
    D (fun x => ∑ i ∈ s, r i • f i x) q = ∑ i ∈ s, r i • D (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hD (fun _ => (0 : F)) (fun _ => (0 : F)) contMDiff_const contMDiff_const 0 0 q
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      simpa only [one_smul, ih] using
        hD (f i) (fun x => ∑ j ∈ s, r j • f j x) (hf i) (smooth_const_weighted_sum s r f hf) (r i) 1 q

private theorem square_smooth_linear (D : (X → F) → X → F)
    (hSm : ∀ f : X → F, ContMDiff I 𝓘(ℝ,F) ∞ f → ContMDiff I 𝓘(ℝ,F) ∞ (D f))
    (hD : ∀ f g : X → F, ContMDiff I 𝓘(ℝ,F) ∞ f → ContMDiff I 𝓘(ℝ,F) ∞ g →
      ∀ a b : ℝ, ∀ q : X, D (fun x => a • f x + b • g x) q = a • D f q + b • D g q)
    (f g : X → F) (hf : ContMDiff I 𝓘(ℝ,F) ∞ f) (hg : ContMDiff I 𝓘(ℝ,F) ∞ g)
    (a b : ℝ) (q : X) :
    D (D (fun x => a • f x + b • g x)) q = a • D (D f) q + b • D (D g) q := by
  have hFirst : D (fun x => a • f x + b • g x) = fun x => a • D f x + b • D g x :=
    funext (hD f g hf hg a b)
  rw [hFirst]
  exact hD (D f) (D g) (hSm f hf) (hSm g hg) a b q

end SmoothLinearSums

private theorem inverse_power_gaussian_le (m : ℕ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (t ^ m)⁻¹ * Real.exp (-(b / t)) ≤ (m.factorial : ℝ) / b ^ m := by
  have hFact : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hPow : (b/t)^m ≤ (m.factorial : ℝ) * Real.exp (b/t) := by
    have h := Real.pow_div_factorial_le_exp (b/t) (by positivity) m
    simpa only [mul_comm] using (div_le_iff₀ hFact).mp h
  apply (le_div_iff₀ (pow_pos hb m)).2
  calc
    _ = (b/t)^m / Real.exp (b/t) := by rw [Real.exp_neg, div_pow]; ring
    _ ≤ (m.factorial : ℝ) := (div_le_iff₀ (Real.exp_pos _)).2 hPow

private theorem gaussian_annulus_absorbed (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t d : ℝ), 0 < t → 0 ≤ d → d ≤ a →
      (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t) ≤
        B * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) * Real.exp (-(d ^ 2) / (32 * t)) := by
  let b := a ^ 2 / 32
  let Q := ((N+1).factorial : ℝ) / b ^ (N+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨(4 * Real.pi)^2 * Q, mul_nonneg (sq_nonneg _) hQ, ?_⟩
  intro t d ht hd hda
  have hArg : -(a ^ 2 / 16) / t ≤ -(d ^ 2) / (32 * t) + -(b/t) := by
    have hD : d^2 / (32*t) ≤ a^2 / (32*t) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hda 2) (by positivity)
    calc
      _ = -(a^2 / (32*t)) + -(a^2 / (32*t)) := by field_simp [ht.ne']; ring
      _ ≤ -(d^2 / (32*t)) + -(a^2 / (32*t)) := add_le_add_left (neg_le_neg hD) _
      _ = _ := by dsimp [b]; field_simp [ht.ne']
  have hExp : Real.exp (-(a ^ 2/16)/t) ≤ Real.exp (-(d^2)/(32*t)) * Real.exp (-(b/t)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hArg
  let w := ((4 * Real.pi * t)^2)⁻¹ * t^N
  have hw : 0 ≤ (4 * Real.pi)^2 * w := by dsimp [w]; positivity
  have hFactor : (t^3)⁻¹ * Real.exp (-(b/t)) =
      ((4 * Real.pi)^2 * w) * ((t^(N+1))⁻¹ * Real.exp (-(b/t))) := by
    dsimp [w]
    rw [pow_succ t N, mul_pow (4 * Real.pi) t]
    field_simp [ht.ne', pow_ne_zero N ht.ne', Real.pi_ne_zero]
  calc
    _ ≤ (t^3)⁻¹ * (Real.exp (-(d^2)/(32*t)) * Real.exp (-(b/t))) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = ((t^3)⁻¹ * Real.exp (-(b/t))) * Real.exp (-(d^2)/(32*t)) := by ring
    _ ≤ (((4 * Real.pi)^2 * w) * Q) * Real.exp (-(d^2)/(32*t)) := by
      rw [hFactor]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse_power_gaussian_le (N+1) hb ht) hw)
        (Real.exp_pos _).le
    _ = _ := by dsimp [w]; ring

private theorem gaussian_prefactor_weaken (t d : ℝ) (ht : 0 < t) (N : ℕ) :
    (((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(d^2)/(4*t))) * t^N ≤
      (((4 * Real.pi * t)^2)⁻¹ * t^N) * Real.exp (-(d^2)/(32*t)) := by
  have hInv : (32 * t)⁻¹ ≤ (4 * t)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hArg : -(d^2)/(4*t) ≤ -(d^2)/(32*t) := by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left hInv (neg_nonpos.mpr (sq_nonneg d))
  calc
    _ = (((4 * Real.pi * t)^2)⁻¹ * t^N) * Real.exp (-(d^2)/(4*t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (by positivity)

run_cmd recordBoundary "GAUSSIAN_TAIL_AND_FINITE_LINEAR_SUMS"

section CoordinateAssembly

variable {X N₀ H₀ Famb : Type*} [TopologicalSpace X]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [TopologicalSpace H₀]
  [ChartedSpace H₀ X] {I₀ : ModelWithCorners ℝ N₀ H₀}
  [NormedAddCommGroup Famb] [NormedSpace ℝ Famb] [NormedSpace ℂ Famb]
  [IsScalarTower ℝ ℂ Famb] [SMulCommClass ℂ ℝ Famb]

private def coordinateAssemblyClaim
    (I₀ : ModelWithCorners ℝ N₀ H₀) (P : X → Famb →L[ℂ] Famb)
    (Dnat : (X → Famb) → X → Famb) (d : X × X → ℝ) : Prop :=
      let I := I₀.prod I₀
      let M := Famb →L[ℂ] Famb
      let gauss := fun (s : ℝ) (w : X × X) =>
        ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(d w ^ 2) / (4 * s))
      ∀ k N : ℕ, ∀ (a : ℝ), 0 < a →
      ∀ (ρ : Fin k → X → ℝ),
        (∀ i, ContMDiff (I₀) 𝓘(ℝ, ℝ) ∞ (ρ i)) →
        (∀ i y, 0 ≤ ρ i y) → (∀ y : X, ∑ i : Fin k, ρ i y = 1) →
      ∀ (L LD R : Fin k → ℝ → X × X → M) (U₀ : Fin k → X × X → M),
        (∀ i v, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : X × X => U₀ i w v)) →
        (∀ (i : Fin k) (y : X), ρ i y ≠ 0 → U₀ i (y,y) = P y) →
        (∀ i (t : ℝ), 0 < t → ∀ v : Famb,
          ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : X × X => L i t w v) ∧
          ∀ y : X, ContMDiff (I₀) 𝓘(ℝ, Famb) ∞ (fun x : X => L i t (x,y) v)) →
        (∀ i (t : ℝ), 0 < t → ∀ (w : X × X) (v : Famb),
          P w.1 (L i t w v) = L i t w v ∧ L i t w (P w.2 v) = L i t w v) →
        (∀ i (t : ℝ), 0 < t → ∀ w : X × X, a < d w →
          L i t w = 0 ∧ R i t w = 0) →
        (∀ i (t : ℝ), 0 < t → ∀ (w : X × X) (v : Famb),
          HasDerivAt (fun s : ℝ => L i s w v) (LD i t w v) t ∧
          LD i t w v + Dnat (Dnat (fun x : X => L i t (x,w.2) v)) w.1 = R i t w v) →
        ∀ (C₀ : ℝ), 0 ≤ C₀ →
        (∀ i (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : X × X) (v : Famb),
          ‖L i t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
          ‖L i t w v - gauss t w • U₀ i w v‖ ≤ C₀ * t * gauss t w * ‖v‖ ∧
          ‖R i t w v‖ ≤ C₀ * (gauss t w * t ^ N +
            (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖) →
      let K := fun (t : ℝ) (w : X × X) => ∑ i : Fin k, ρ i w.2 • L i t w
      let KD := fun (t : ℝ) (w : X × X) => ∑ i : Fin k, ρ i w.2 • LD i t w
      let Err := fun (t : ℝ) (w : X × X) => ∑ i : Fin k, ρ i w.2 • R i t w
      let U := fun (w : X × X) => ∑ i : Fin k, ρ i w.2 • U₀ i w
      (∀ v : Famb, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : X × X => U w v)) ∧
      (∀ y : X, U (y,y) = P y) ∧
      (∀ (t : ℝ), 0 < t → ∀ v : Famb,
        ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : X × X => K t w v) ∧
        ∀ y : X, ContMDiff (I₀) 𝓘(ℝ, Famb) ∞ (fun x : X => K t (x,y) v)) ∧
      (∀ (t : ℝ), 0 < t → ∀ (w : X × X) (v : Famb),
        P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
        (a < d w → K t w = 0 ∧ Err t w = 0) ∧
        HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
        KD t w v + Dnat (Dnat (fun x : X => K t (x,w.2) v)) w.1 = Err t w v) ∧
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : X × X) (v : Famb),
        ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
        ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖) ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : X × X) (v : Famb),
          ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) *
            Real.exp (-(d w ^ 2) / (32 * t)) * ‖v‖

set_option linter.unusedTactic false in
private theorem assemble_coordinate_patches
    (P : X → Famb →L[ℂ] Famb) (Dnat : (X → Famb) → X → Famb) (d : X × X → ℝ)
    (hAngleNonneg : ∀ w, 0 ≤ d w)
    (hDSm : ∀ f : X → Famb, ContMDiff I₀ 𝓘(ℝ,Famb) ∞ f → ContMDiff I₀ 𝓘(ℝ,Famb) ∞ (Dnat f))
    (hDLinear : ∀ f g : X → Famb, ContMDiff I₀ 𝓘(ℝ,Famb) ∞ f →
      ContMDiff I₀ 𝓘(ℝ,Famb) ∞ g → ∀ α β : ℝ, ∀ q : X,
        Dnat (fun x => α • f x + β • g x) q = α • Dnat f q + β • Dnat g q) :
    coordinateAssemblyClaim I₀ P Dnat d := by
  unfold coordinateAssemblyClaim
  intro I M gauss k N a ha ρ hρSm hρNonneg hρOne L LD R U₀
    hU₀Sm hU₀Diag hLSm hProjection hSupport hHeat C₀ hC₀ hBound K KD Err U
  have hEval (f : Fin k → X × X → M) (w : X × X) (v : Famb) :
      (∑ i : Fin k, ρ i w.2 • f i w) v = ∑ i : Fin k, ρ i w.2 • f i w v := by
    let ev : M →L[ℝ] Famb :=
      (ContinuousLinearMap.apply ℂ Famb (E := Famb) v).restrictScalars ℝ
    change ev (∑ i : Fin k, ρ i w.2 • f i w) = ∑ i : Fin k, ρ i w.2 • ev (f i w)
    simp only [map_sum,map_smul]
  have hURead (w : X × X) (v : Famb) : U w v = ∑ i : Fin k, ρ i w.2 • U₀ i w v :=
    hEval U₀ w v
  have hKRead (t : ℝ) (w : X × X) (v : Famb) : K t w v = ∑ i : Fin k, ρ i w.2 • L i t w v :=
    hEval (fun i => L i t) w v
  have hKDRead (t : ℝ) (w : X × X) (v : Famb) : KD t w v = ∑ i : Fin k, ρ i w.2 • LD i t w v :=
    hEval (fun i => LD i t) w v
  have hErrRead (t : ℝ) (w : X × X) (v : Famb) : Err t w v = ∑ i : Fin k, ρ i w.2 • R i t w v :=
    hEval (fun i => R i t) w v
  have hJointWeight (i : Fin k) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun w : X × X => ρ i w.2) :=
    (hρSm i).comp contMDiff_snd
  have hUSmooth (v : Famb) : ContMDiff I 𝓘(ℝ,Famb) ∞ (fun w => U w v) := by
    simp only [hURead]
    exact ContMDiff.sum (fun i _ => (hJointWeight i).smul (hU₀Sm i v))
  have hUDiag (y : X) : U (y,y) = P y := by
    change (∑ i : Fin k, ρ i y • U₀ i (y,y)) = P y
    calc
      _ = ∑ i : Fin k, ρ i y • P y := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hz : ρ i y = 0
        · simp only [hz,zero_smul]
        · rw [hU₀Diag i y hz]
      _ = P y := by rw [← Finset.sum_smul, hρOne y, one_smul]
  have hKSmooth (t : ℝ) (ht : 0 < t) (v : Famb) :
      ContMDiff I 𝓘(ℝ,Famb) ∞ (fun w => K t w v) ∧
        ∀ y : X, ContMDiff I₀ 𝓘(ℝ,Famb) ∞ (fun x => K t (x,y) v) := by
    constructor
    · simp only [hKRead]
      exact ContMDiff.sum (fun i _ => (hJointWeight i).smul (hLSm i t ht v).1)
    · intro y
      simp only [hKRead]
      exact smooth_const_weighted_sum Finset.univ (fun i => ρ i y)
        (fun i x => L i t (x,y) v) (fun i => (hLSm i t ht v).2 y)
  have hKProjection (t : ℝ) (ht : 0 < t) (w : X × X) (v : Famb) :
      P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v := by
    constructor
    · simp only [hKRead]
      let P₁ : Famb →L[ℝ] Famb := (P w.1).restrictScalars ℝ
      change P₁ (∑ i : Fin k, ρ i w.2 • L i t w v) = ∑ i : Fin k, ρ i w.2 • L i t w v
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl (fun i _ =>
        congrArg (fun z : Famb => ρ i w.2 • z) (hProjection i t ht w v).1)
    · simp only [hKRead]
      exact Finset.sum_congr rfl (fun i _ =>
        congrArg (fun z : Famb => ρ i w.2 • z) (hProjection i t ht w v).2)
  have hKZero (t : ℝ) (ht : 0 < t) (w : X × X) (hw : a < d w) : K t w = 0 ∧ Err t w = 0 := by
    constructor
    · change (∑ i : Fin k, ρ i w.2 • L i t w) = 0
      exact Finset.sum_eq_zero (fun i _ => by rw [(hSupport i t ht w hw).1,smul_zero])
    · change (∑ i : Fin k, ρ i w.2 • R i t w) = 0
      exact Finset.sum_eq_zero (fun i _ => by rw [(hSupport i t ht w hw).2,smul_zero])
  run_tac do liftM (recordBoundary "SMOOTH_RIGHT_WEIGHTED_NATIVE_COLUMNS_AND_DIAGONAL")
  have hTime (t : ℝ) (ht : 0 < t) (w : X × X) (v : Famb) :
      HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t := by
    simp only [hKRead,hKDRead]
    apply HasDerivAt.fun_sum
    intro i _
    exact (hHeat i t ht w v).1.const_smul (ρ i w.2)
  have hExactResidual (t : ℝ) (ht : 0 < t) (w : X × X) (v : Famb) :
      KD t w v + Dnat (Dnat (fun x => K t (x,w.2) v)) w.1 = Err t w v := by
    let y := w.2
    let f (i : Fin k) (x : X) := L i t (x,y) v
    let D₂ (f : X → Famb) := Dnat (Dnat f)
    have hf (i : Fin k) : ContMDiff I₀ 𝓘(ℝ,Famb) ∞ (f i) := (hLSm i t ht v).2 y
    have hQ : (fun x => K t (x,y) v) = (fun x => ∑ i : Fin k, ρ i y • f i x) :=
      funext (fun x => hKRead t (x,y) v)
    have hD₂ :
        D₂ (fun x => K t (x,y) v) w.1 = ∑ i : Fin k, ρ i y • D₂ (f i) w.1 := by
      rw [hQ]
      exact finite_smooth_linear D₂ (square_smooth_linear Dnat hDSm hDLinear) Finset.univ
        (fun i => ρ i y) f hf w.1
    change KD t w v + D₂ (fun x => K t (x,y) v) w.1 = Err t w v
    rw [hKDRead,hD₂,hErrRead,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [← smul_add]
      exact congrArg (fun z : Famb => ρ i y • z) (hHeat i t ht w v).2)
  refine ⟨hUSmooth,hUDiag,hKSmooth,?_ ,?_ ,?_⟩
  · intro t ht w v
    exact ⟨(hKProjection t ht w v).1,(hKProjection t ht w v).2,
      hKZero t ht w,hTime t ht w v,hExactResidual t ht w v⟩
  · intro t ht ht₁ w v
    constructor
    · rw [hKRead]
      exact averaged_norm_le (fun i => ρ i w.2) (fun i => hρNonneg i w.2) (hρOne w.2)
        (fun i => L i t w v) (fun i => (hBound i t ht ht₁ w v).1)
    · have hDiff : K t w v - gauss t w • U w v =
          ∑ i : Fin k, ρ i w.2 • (L i t w v - gauss t w • U₀ i w v) := by
        rw [hKRead,hURead,Finset.smul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [smul_sub,smul_comm (gauss t w) (ρ i w.2)])
      rw [hDiff]
      exact averaged_norm_le (fun i => ρ i w.2) (fun i => hρNonneg i w.2) (hρOne w.2)
        (fun i => L i t w v - gauss t w • U₀ i w v) (fun i => (hBound i t ht ht₁ w v).2.1)
  run_tac do liftM (recordBoundary "EXACT_FIRST_VARIABLE_HEAT_IDENTITY_AND_ORIGINAL_DOMINANCE")
  obtain ⟨Q,hQ,hTail⟩ := gaussian_annulus_absorbed a ha N
  let C₁ := C₀ * (1 + Q)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ (by positivity)
  refine ⟨C₁,hC₁,?_⟩
  intro t ht ht₁ w v
  by_cases hfar : a < d w
  · rw [(hKZero t ht w hfar).2]
    change ‖(0 : Famb)‖ ≤ _
    rw [norm_zero]
    positivity
  · let b := (((4 * Real.pi * t)^2)⁻¹ * t^N)
      * Real.exp (-(d w ^ 2)/(32*t))
    have hB : gauss t w * t^N ≤ b := gaussian_prefactor_weaken t (d w) ht N
    have hA : (t^3)⁻¹ * Real.exp (-(a^2/16)/t) ≤ Q * b := by
      have h := hTail t (d w) ht (hAngleNonneg w) (le_of_not_gt hfar)
      simpa only [b, mul_assoc] using h
    have hSum : gauss t w * t^N + (t^3)⁻¹ * Real.exp (-(a^2/16)/t) ≤ (1+Q) * b := by
      calc
        _ ≤ b + Q*b := add_le_add hB hA
        _ = _ := by ring
    have hOriginal : ‖Err t w v‖ ≤ C₀ *
        (gauss t w * t^N + (t^3)⁻¹ * Real.exp (-(a^2/16)/t)) * ‖v‖ := by
      rw [hErrRead]
      exact averaged_norm_le (fun i => ρ i w.2) (fun i => hρNonneg i w.2) (hρOne w.2)
        (fun i => R i t w v) (fun i => (hBound i t ht ht₁ w v).2.2)
    refine hOriginal.trans ?_
    calc
      _ ≤ (C₀ * ((1+Q) * b)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hC₀) (norm_nonneg _)
      _ = _ := by dsimp only [C₁,b]; ring

end CoordinateAssembly

run_cmd recordBoundary "ABSTRACT_FINITE_HEAT_PATCH_ASSEMBLY"

set_option linter.unusedVariables false in
private def originalAssemblyClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let readP := fun (f : S4 → Famb) (q : S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4 → Famb) (q : S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4 → Famb) (q : S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      let I := (𝓡 4).prod (𝓡 4)
      let M := Famb →L[ℂ] Famb
      let d := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5)
      let gauss := fun (s : ℝ) (w : S4 × S4) =>
        ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(d w ^ 2) / (4 * s))
      ∀ k N : ℕ, ∀ (a : ℝ), 0 < a →
      ∀ (ρ : Fin k → S4 → ℝ),
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) →
        (∀ i y, 0 ≤ ρ i y) → (∀ y : S4, ∑ i : Fin k, ρ i y = 1) →
      ∀ (L LD R : Fin k → ℝ → S4 × S4 → M) (U₀ : Fin k → S4 × S4 → M),
        (∀ i v, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => U₀ i w v)) →
        (∀ (i : Fin k) (y : S4), ρ i y ≠ 0 → U₀ i (y,y) = P y) →
        (∀ i (t : ℝ), 0 < t → ∀ v : Famb,
          ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => L i t w v) ∧
          ∀ y : S4, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => L i t (x,y) v)) →
        (∀ i (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
          P w.1 (L i t w v) = L i t w v ∧ L i t w (P w.2 v) = L i t w v) →
        (∀ i (t : ℝ), 0 < t → ∀ w : S4 × S4, a < d w →
          L i t w = 0 ∧ R i t w = 0) →
        (∀ i (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
          HasDerivAt (fun s : ℝ => L i s w v) (LD i t w v) t ∧
          LD i t w v + Dnat (Dnat (fun x : S4 => L i t (x,w.2) v)) w.1 = R i t w v) →
        ∀ (C₀ : ℝ), 0 ≤ C₀ →
        (∀ i (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : Famb),
          ‖L i t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
          ‖L i t w v - gauss t w • U₀ i w v‖ ≤ C₀ * t * gauss t w * ‖v‖ ∧
          ‖R i t w v‖ ≤ C₀ * (gauss t w * t ^ N +
            (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖) →
      let K := fun (t : ℝ) (w : S4 × S4) => ∑ i : Fin k, ρ i w.2 • L i t w
      let KD := fun (t : ℝ) (w : S4 × S4) => ∑ i : Fin k, ρ i w.2 • LD i t w
      let Err := fun (t : ℝ) (w : S4 × S4) => ∑ i : Fin k, ρ i w.2 • R i t w
      let U := fun (w : S4 × S4) => ∑ i : Fin k, ρ i w.2 • U₀ i w
      (∀ v : Famb, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => U w v)) ∧
      (∀ y : S4, U (y,y) = P y) ∧
      (∀ (t : ℝ), 0 < t → ∀ v : Famb,
        ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => K t w v) ∧
        ∀ y : S4, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => K t (x,y) v)) ∧
      (∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
        P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
        (a < d w → K t w = 0 ∧ Err t w = 0) ∧
        HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
        KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v) ∧
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : Famb),
        ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
        ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖) ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : Famb),
          ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) *
            Real.exp (-(d w ^ 2) / (32 * t)) * ‖v‖

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem actual_finite_center_heat_patches_glue_to_one_native_parametrix : originalAssemblyClaim.{u} := by
  unfold originalAssemblyClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c Uplus Uminus p O B C CM Pair Y gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp readP readM Dnat I M d gauss
  have hNative :=
    S4ProjectedNativeDiracChartCompatibility.same_native_projected_dirac_has_exact_two_chart_applications_for_all_smooth_columns
      E A hA hC hMetric n IP IM JP JM XiAmb P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
      a b c Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
  have hDSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,Famb) ∞ f) :
      ContMDiff (𝓡 4) 𝓘(ℝ,Famb) ∞ (Dnat f) :=
    (hNative f hf).1
  have hDLinear (f g : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,Famb) ∞ f)
      (hg : ContMDiff (𝓡 4) 𝓘(ℝ,Famb) ∞ g) (α β : ℝ) (q : S4) :
      Dnat (fun x => α • f x + β • g x) q = α • Dnat f q + β • Dnat g q :=
    (hNative f hf).2.2.2.1 g hg α β q
  have hAngleNonneg (w : S4 × S4) : 0 ≤ d w := InnerProductGeometry.angle_nonneg _ _
  run_tac do liftM (recordBoundary "ACTUAL_B661_NATIVE_COLUMN_SMOOTHNESS_AND_REAL_LINEARITY")
  exact assemble_coordinate_patches (I₀ := (𝓡 4)) P Dnat d hAngleNonneg hDSm hDLinear

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FinitePhysicalHeatPatchAssembly
