import KnotHolonomy.ProofExecution20261113.S4SameCoordinateSpectralHeatKernel
import KnotHolonomy.ProofExecution20261113.SameHeatSpectralFamilyStrongContinuous
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameOriginalSpectralHeatKernelReadout

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B683:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2490465bd848_B683_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B683" then
    IO.FS.withFile "B683_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev heatWeight {ι : Type v} (ev : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.exp (-t * (ev i)^2)

private theorem exact_continuous_toLp {D F : Type*} [TopologicalSpace D] [CompactSpace D]
    [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (μ : Measure D) [IsFiniteMeasure μ] (g : C(D,F)) (y : Lp F 2 μ)
    (h : (fun p => y p) =ᵐ[μ] g) :
    ContinuousMap.toLp 2 μ ℂ g = y := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) μ g).trans h.symm

private theorem multiplier_basis_value
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {ι : Type v} (b : HilbertBasis ι ℂ X) (ev : ι → ℝ)
    (T : ℝ≥0 → X →L[ℂ] X)
    (hDiag : ∀ a : ℝ≥0, ∀ x i, b.repr (T a x) i =
      (heatWeight ev a i : ℂ) * b.repr x i) :
    ∀ (a : ℝ≥0) (i : ι), T a (b i) = (heatWeight ev a i : ℂ) • b i := by
  intro a i
  apply b.repr.injective
  apply lp.ext
  funext j
  have hScale : b.repr ((heatWeight ev a i : ℂ) • b i) j =
      (heatWeight ev a i : ℂ) * b.repr (b i) j := by
    rw [b.repr_apply_apply, inner_smul_right, b.repr_apply_apply]
  change b.repr (T a (b i)) j = b.repr ((heatWeight ev a i : ℂ) • b i) j
  rw [hDiag, hScale]
  by_cases h : j = i
  · subst j
    rfl
  · have hOrth : b.repr (b i) j = 0 := by
      rw [b.repr_apply_apply]
      exact b.orthonormal.inner_eq_zero h
    simp only [hOrth, mul_zero]

private theorem multiplier_basis_expansion
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {ι : Type v} (b : HilbertBasis ι ℂ X) (ev : ι → ℝ)
    (T : ℝ≥0 → X →L[ℂ] X)
    (hDiag : ∀ a : ℝ≥0, ∀ x i, b.repr (T a x) i =
      (heatWeight ev a i : ℂ) * b.repr x i) :
    ∀ (a : ℝ≥0) (f : X), T a f =
      ∑' i, ((heatWeight ev a i : ℂ) * inner ℂ (b i) f) • b i := by
  intro a f
  calc
    _ = ∑' i, b.repr (T a f) i • b i := (b.hasSum_repr (T a f)).tsum_eq.symm
    _ = _ := tsum_congr (fun i => by rw [hDiag, b.repr_apply_apply])

private theorem multiplier_positive_real_expansion
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {ι : Type v} (b : HilbertBasis ι ℂ X) (ev : ι → ℝ)
    (T : ℝ≥0 → X →L[ℂ] X)
    (hDiag : ∀ a : ℝ≥0, ∀ x i, b.repr (T a x) i =
      (heatWeight ev a i : ℂ) * b.repr x i) :
    ∀ (t : ℝ), 0 < t → ∀ f : X, T (Real.toNNReal t) f =
      ∑' i, ((heatWeight ev t i : ℂ) * inner ℂ (b i) f) • b i := by
  intro t ht f
  simpa only [heatWeight, Real.coe_toNNReal _ ht.le] using
    multiplier_basis_expansion b ev T hDiag (Real.toNNReal t) f

run_cmd recordBoundary "ACTUAL_COORDINATES_AND_SPECTRAL_EXPANSION"

private theorem selfadjoint_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (P : F →L[ℂ] F) (hP : P.adjoint = P) (a b : F) :
    inner ℂ (P a) b = inner ℂ a (P b) := by
  rw [← P.adjoint_inner_right a b, hP]

private theorem projected_both_endpoints {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A B K : F →L[ℂ] F) (hA : A.comp A = A) (hB : B.comp B = B)
    (h : A.comp (K.comp B) = K) :
    A.comp K = K ∧ K.comp B = K := by
  constructor
  · calc
      A.comp K = A.comp (A.comp (K.comp B)) := congrArg (fun M : F →L[ℂ] F => A.comp M) h.symm
      _ = A.comp (K.comp B) := by rw [← ContinuousLinearMap.comp_assoc, hA]
      _ = K := h
  · calc
      K.comp B = (A.comp (K.comp B)).comp B := congrArg (fun M : F →L[ℂ] F => M.comp B) h.symm
      _ = A.comp (K.comp B) := by
        rw [ContinuousLinearMap.comp_assoc A (K.comp B) B, ContinuousLinearMap.comp_assoc K B B, hB]
      _ = K := h

run_cmd recordBoundary "TWO_ENDPOINTS_FROM_SAME_SANDWICH"

theorem the_same_actual_spectral_multiplier_has_the_literal_projected_heat_kernel_readout :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    ∀ n : ℕ,
    let F := EuclideanSpace ℂ (Fin (n+n));
    let M := F →L[ℂ] F;
    ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (ι : Type v) [Countable ι] (b : HilbertBasis ι ℂ X) (ev : ι → ℝ)
      (J : X →ₗᵢ[ℂ] Lp F 2 μ) (e : ι → ContinuousMap S4 F)
      (P : S4 → M) (T : ℝ≥0 → X →L[ℂ] X),
      (∀ i, (fun p : S4 => J (b i) p) =ᵐ[μ] e i) →
      (∀ x : S4, (P x).adjoint = P x ∧ (P x).comp (P x) = P x) →
      (∀ i x, P x (e i x) = e i x) →
      (∀ a : ℝ≥0, ‖T a‖ ≤ 1) →
      (∀ (a : ℝ≥0) (x : X) (i : ι), b.repr (T a x) i =
        (Real.exp (-(a : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
      ∀ (C A : ℝ) (m : ℕ), 0 ≤ C → 0 ≤ A →
      (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
        ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
      (∀ i p, ‖e i p‖ ≤ A * (1 + |ev i|) ^ m) →
    let weight := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
    let Heat := fun (t : ℝ) (w : S4 × S4) =>
      ∑' i, (weight t i : ℂ) • (innerSL ℂ (e i w.2)).smulRight (e i w.1);
      (∀ i, ContinuousMap.toLp 2 μ ℂ (e i) = J (b i)) ∧
      (∀ (a : ℝ≥0) (i : ι), T a (b i) = (weight a i : ℂ) • b i) ∧
      (∀ x : X, Continuous (fun a : ℝ≥0 => T a x)) ∧
      (∀ (a : ℝ≥0) (f : X), T a f =
        ∑' i, ((weight a i : ℂ) * inner ℂ (b i) f) • b i) ∧
      ContinuousOn (fun w : ℝ × (S4 × S4) => Heat w.1 w.2) {w | 0 < w.1} ∧
      (∀ (t : ℝ), 0 < t → ∀ x y : S4,
        (P x).comp (Heat t (x,y)) = Heat t (x,y) ∧
        (Heat t (x,y)).comp (P y) = Heat t (x,y)) ∧
      ∀ (t : ℝ), 0 < t → ∀ f : X, ∃ g : ContinuousMap S4 F,
        (∀ x : S4, Integrable (fun y : S4 => Heat t (x,y) (J f y)) μ ∧
          g x = (∫ y : S4, Heat t (x,y) (J f y) ∂μ) ∧
          g x = ∑' i, (((weight t i : ℂ)) * inner ℂ (b i) f) • e i x) ∧
        ContinuousMap.toLp 2 μ ℂ g = J (T (Real.toNNReal t) f) := by
  dsimp only
  intro n X _ _ _ ι _ b ev J e P T hAE hP hFixed hNorm hDiag C A m hC hA hCount hGrowth
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let F := EuclideanSpace ℂ (Fin (n+n))
  have hCoe (i : ι) : ContinuousMap.toLp 2 μ ℂ (e i) = J (b i) :=
    exact_continuous_toLp μ (e i) (J (b i)) (hAE i)
  have hBasis := multiplier_basis_value b ev T hDiag
  have hStrong :=
    SameHeatSpectralFamilyStrongContinuous.original_same_spectral_heat_family_is_strongly_continuous
      X ι b ev T hNorm hBasis
  have hExpansion := multiplier_basis_expansion b ev T hDiag
  let ec : ι → S4 → F := fun i x => e i x
  have hec (i : ι) : Continuous (ec i) := (e i).continuous
  have hMajorant :=
    S4SameCoordinateSpectralHeatKernel.original_coordinate_spectral_kernel_has_locally_uniform_majorant
      (n+n) ι ev C hC hCount ec A m hA hec hGrowth
  have hAdj (x : S4) (a b : F) : inner ℂ (P x a) b = inner ℂ a (P x b) :=
    selfadjoint_inner (P x) (hP x).1 a b
  have hSandwich :=
    S4SameCoordinateSpectralHeatKernel.original_spectral_kernel_respects_same_pointwise_range
      (n+n) ι ev C hC hCount ec A m hA hec hGrowth P hAdj hFixed
  let Heat := fun (t : ℝ) (w : S4 × S4) =>
    ∑' i, (heatWeight ev t i : ℂ) • (innerSL ℂ (e i w.2)).smulRight (e i w.1)
  have hEndpoints (t : ℝ) (ht : 0 < t) (x y : S4) :
      (P x).comp (Heat t (x,y)) = Heat t (x,y) ∧ (Heat t (x,y)).comp (P y) = Heat t (x,y) :=
    projected_both_endpoints (P x) (P y) (Heat t (x,y)) (hP x).2 (hP y).2
      (hSandwich t ht x y)
  have hRead :=
    S4SameCoordinateSpectralHeatKernel.original_spectral_kernel_integrates_same_heat_operator
      (n+n) ι ev C hC hCount ec A m hA hec hGrowth
      X J (fun i => b i) b.orthonormal.norm_eq_one hAE (fun t => T (Real.toNNReal t))
      (multiplier_positive_real_expansion b ev T hDiag)
  exact ⟨hCoe,hBasis,hStrong,hExpansion,hMajorant.2,hEndpoints,hRead⟩

run_cmd recordBoundary "ACTUAL_B480_B575_SAME_HEAT_READOUT_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameOriginalSpectralHeatKernelReadout
