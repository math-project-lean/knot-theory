import KnotHolonomy.ProofExecution20261113.OriginalEndContinuousPrimitiveCutoffsKeepTheirActualGradientLimit

noncomputable section
open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open SingularAnalysis SphereIntegration DiagonalCutoff ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndWeakCoclosedValuesVanishByTheirActualCompactTests

def ExpectedWholeB2438 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let e := patchedConeFrame K (n : ℝ) 1
    let c := fun j : ℕ => nativeCutoff K (nativeCutoffWidth K j)
    let grad := fun (φ : P → ℝ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) φ q (e q i)) : E)
    ∀ (u : Lp E 2 μ) (f : C(S3,ℝ)),
      (∀ φ : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
        MemLp (grad φ) 2 μ → (∫ q, ⟪u q, grad φ q⟫_ℝ ∂μ) = 0) →
      (∀ j, ∃ (φ : ℕ → P → ℝ) (v : ℕ → Lp E 2 μ) (w : Lp E 2 μ),
        (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
        (∀ k, ⇑(v k) =ᵐ[μ] grad (φ k)) ∧
        (⇑w =ᵐ[μ] fun q => c j q • u q + f q.val • grad (c j) q) ∧
        Tendsto v atTop (𝓝 w)) →
      u = 0 ∧ ∀ᵐ q ∂μ, u q = 0

open OriginalEndContinuousPrimitiveCutoffsKeepTheirActualGradientLimit (the_original_end_continuous_primitive_cutoffs_keep_their_actual_gradient_limit)

private theorem inner_zero_of_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) {v : ℕ → H} {w : H} (hLimit : Tendsto v atTop (𝓝 w))
    (hZero : ∀ k, ⟪u, v k⟫_ℝ = 0) :
    ⟪u, w⟫_ℝ = 0 := by
  have hInner : Tendsto (fun k => ⟪u, v k⟫_ℝ) atTop (𝓝 ⟪u, w⟫_ℝ) :=
    tendsto_const_nhds.inner hLimit
  exact tendsto_nhds_unique hInner
    ((tendsto_const_nhds (x := (0 : ℝ))).congr (fun k => (hZero k).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem the_original_end_weak_coclosed_values_vanish_by_their_actual_compact_tests :
    ExpectedWholeB2438 := by
  intro K n hn P E μ e c grad u f hWeak hApprox
  obtain ⟨wCut, hwCut, hCutLimit⟩ :=
    (the_original_end_continuous_primitive_cutoffs_keep_their_actual_gradient_limit K n hn).2 f u
  have hCutZero (j : ℕ) : ⟪u, wCut j⟫_ℝ = 0 := by
    obtain ⟨φ, v, w, hφ, hv, hw, hLimit⟩ := hApprox j
    have hSame : w = wCut j := Lp.ext (hw.trans (hwCut j).symm)
    have hPair (k : ℕ) : ⟪u, v k⟫_ℝ = 0 := by
      have hMem : MemLp (grad (φ k)) 2 μ := (memLp_congr_ae (hv k)).mp (Lp.memLp (v k))
      calc
        ⟪u, v k⟫_ℝ = ∫ q, ⟪u q, grad (φ k) q⟫_ℝ ∂μ := by
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hv k] with q hq
          rw [hq]
        _ = 0 := hWeak (φ k) (hφ k).1 (hφ k).2 hMem
    rw [← hSame]
    exact inner_zero_of_tendsto u hLimit hPair
  have hu : u = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (inner_zero_of_tendsto u hCutLimit hCutZero)
  exact ⟨hu, Lp.eq_zero_iff_ae_eq_zero.mp hu⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndWeakCoclosedValuesVanishByTheirActualCompactTests
