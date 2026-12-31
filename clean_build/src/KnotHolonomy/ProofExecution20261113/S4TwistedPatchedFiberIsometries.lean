import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4CommonSpinorSquaredPartition
import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Set Bundle Manifold Module Function
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedPatchedFiberIsometries

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev PairIndex := Fin 2 × Fin 2
private abbrev BlockModel (n : ℕ) := EuclideanSpace ℂ (Fin n × PairIndex)

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B230:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7a8d8f4c2ad7_B230_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B230" then
    IO.FS.withFile "B230_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def analysisMap {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F) : F →ₗ[ℂ] BlockModel n where
  toFun z := WithLp.toLp 2 (fun k => (ρ k.1 : ℂ) * inner ℂ (c k.1 k.2) z)
  map_add' x y := by
    apply PiLp.ext
    intro k
    simp only [PiLp.add_apply, inner_add_right, mul_add]
  map_smul' r z := by
    apply PiLp.ext
    intro k
    simp only [PiLp.smul_apply, RingHom.id_apply, inner_smul_right, smul_eq_mul]
    ring

private theorem analysisMap_apply {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F) (z : F) (k : Fin n × PairIndex) :
    analysisMap ρ c z k = (ρ k.1 : ℂ) * inner ℂ (c k.1 k.2) z := rfl

private def extractionMap {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F) : BlockModel n →ₗ[ℂ] F where
  toFun y := ∑ k : Fin n × PairIndex, ((ρ k.1 : ℂ) * y k) • c k.1 k.2
  map_add' y z := by
    simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm]

private theorem analysis_norm {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F)
    (hNonneg : ∀ i, 0 ≤ ρ i) (hSquares : (∑ i : Fin n, (ρ i)^2) = 1)
    (hParseval : ∀ i, ρ i ≠ 0 → ∀ z : F,
      (∑ j : PairIndex, ‖inner ℂ (c i j) z‖ ^ 2) = ‖z‖ ^ 2) (z : F) :
    ‖analysisMap ρ c z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hBlock (i : Fin n) :
      (∑ j : PairIndex, ‖analysisMap ρ c z (i, j)‖ ^ 2) = (ρ i)^2 * ‖z‖ ^ 2 := by
    calc
      _ = (ρ i)^2 * (∑ j : PairIndex, ‖inner ℂ (c i j) z‖ ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [analysisMap_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hNonneg i), mul_pow]
      _ = _ := by
        by_cases hi : ρ i = 0
        · simp [hi]
        · rw [hParseval i hi z]
  simp_rw [hBlock]
  rw [← Finset.sum_mul, hSquares, one_mul]

private def blockIsometry {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F)
    (hNonneg : ∀ i, 0 ≤ ρ i) (hSquares : (∑ i : Fin n, (ρ i)^2) = 1)
    (hParseval : ∀ i, ρ i ≠ 0 → ∀ z : F,
      (∑ j : PairIndex, ‖inner ℂ (c i j) z‖ ^ 2) = ‖z‖ ^ 2) :
    F →ₗᵢ[ℂ] BlockModel n :=
  { analysisMap ρ c with norm_map' := analysis_norm ρ c hNonneg hSquares hParseval }

run_cmd recordBoundary "COMPLEX_BLOCK_ISOMETRY_END"

private theorem extraction_analysis {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F)
    (hSquares : (∑ i : Fin n, (ρ i)^2) = 1)
    (hReconstruction : ∀ i, ρ i ≠ 0 → ∀ z : F,
      (∑ j : PairIndex, inner ℂ (c i j) z • c i j) = z) (z : F) :
    extractionMap ρ c (analysisMap ρ c z) = z := by
  change (∑ k : Fin n × PairIndex,
    ((ρ k.1 : ℂ) * analysisMap ρ c z k) • c k.1 k.2) = z
  rw [Fintype.sum_prod_type]
  have hBlock (i : Fin n) : (∑ j : PairIndex, ((ρ i : ℂ) * analysisMap ρ c z (i, j)) • c i j) =
      (ρ i : ℂ)^2 • z := by
    by_cases hi : ρ i = 0
    · simp [hi]
    · calc
        _ = (ρ i : ℂ)^2 • (∑ j : PairIndex, inner ℂ (c i j) z • c i j) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [analysisMap_apply, smul_smul, pow_two, mul_assoc]
        _ = _ := by rw [hReconstruction i hi z]
  simp_rw [hBlock]
  have hComplexSquares : (∑ i : Fin n, (ρ i : ℂ)^2) = 1 := by
    exact_mod_cast hSquares
  rw [← Finset.sum_smul, hComplexSquares, one_smul]

private theorem analysis_adjoint_extraction {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (ρ : Fin n → ℝ) (c : Fin n → PairIndex → F)
    (z : F) (y : BlockModel n) :
    inner ℂ (analysisMap ρ c z) y = inner ℂ z (extractionMap ρ c y) := by
  calc
    _ = ∑ k : Fin n × PairIndex, inner ℂ (analysisMap ρ c z k) (y k) :=
      PiLp.inner_apply (𝕜 := ℂ) _ _
    _ = ∑ k : Fin n × PairIndex, inner ℂ z (((ρ k.1 : ℂ) * y k) • c k.1 k.2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [analysisMap_apply, RCLike.inner_apply, inner_smul_right]
      change y k * star ((ρ k.1 : ℂ) * inner ℂ (c k.1 k.2) z) =
        (ρ k.1 : ℂ) * y k * inner ℂ z (c k.1 k.2)
      have hConj : star (inner ℂ (c k.1 k.2) z) = inner ℂ z (c k.1 k.2) :=
        inner_conj_symm (𝕜 := ℂ) z (c k.1 k.2)
      have hReal : star (ρ k.1 : ℂ) = (ρ k.1 : ℂ) := by simp
      rw [star_mul, hConj, hReal]
      ring
    _ = _ :=
      (inner_sum (𝕜 := ℂ) Finset.univ (fun k : Fin n × PairIndex =>
        ((ρ k.1 : ℂ) * y k) • c k.1 k.2) z).symm

run_cmd recordBoundary "RECONSTRUCTION_AND_ADJOINT_END"

theorem exists_twisted_patched_fiber_isometries :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∃ (n : ℕ) (a : Fin n → S4) (ρ : Fin n → S4 → ℝ),
    (∀ i : Fin n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
    (∀ i : Fin n, tsupport (ρ i) ⊆
      S4LocalTwistedCharts.plusBase E (a i) (a i) ∩ S4LocalTwistedCharts.minusBase E (a i) (a i)) ∧
    (∀ (i : Fin n) (p : S4), 0 ≤ ρ i p) ∧
    (∀ p : S4, (∑ i : Fin n, (ρ i p) ^ 2) = 1) ∧
    let index := Fin n × (Fin 2 × Fin 2);
    let model := EuclideanSpace ℂ index;
    let cp := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
    let cm := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
    ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
      (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
      (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
      (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p),
      (∀ (p : S4) (z : TwistedPlus E p) (k : index),
        Iplus p z k = (ρ k.1 p : ℂ) * inner ℂ (cp k.1 k.2 p) z) ∧
      (∀ (p : S4) (y : model), Jplus p y = ∑ k : index,
        ((ρ k.1 p : ℂ) * y k) • cp k.1 k.2 p) ∧
      (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
      (∀ (p : S4) (z : TwistedPlus E p) (y : model),
        inner ℂ (Iplus p z) y = inner ℂ z (Jplus p y)) ∧
      (∀ (p : S4) (z : TwistedMinus E p) (k : index),
        Iminus p z k = (ρ k.1 p : ℂ) * inner ℂ (cm k.1 k.2 p) z) ∧
      (∀ (p : S4) (y : model), Jminus p y = ∑ k : index,
        ((ρ k.1 p : ℂ) * y k) • cm k.1 k.2 p) ∧
      (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
      (∀ (p : S4) (z : TwistedMinus E p) (y : model),
        inner ℂ (Iminus p z) y = inner ℂ z (Jminus p y)) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  obtain ⟨n, a, ρ, hSmooth, hSupport, hNonneg, hSquares⟩ :=
    S4CommonSpinorSquaredPartition.exists_common_spinor_squared_partition E
  let cp (i : Fin n) (j : PairIndex) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  let cm (i : Fin n) (j : PairIndex) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  have hPlus (p : S4) (i : Fin n) (hi : ρ i p ≠ 0) (z : TwistedPlus E p) :
      (∑ j : PairIndex, inner ℂ (cp i j p) z • cp i j p) = z ∧
        (∑ j : PairIndex, ‖inner ℂ (cp i j p) z‖ ^ 2) = ‖z‖ ^ 2 := by
    have hp : p ∈ S4LocalTwistedCharts.plusBase E (a i) (a i) :=
      (hSupport i (subset_tsupport (ρ i) hi)).1
    exact ((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E (a i) (a i)).2 p hp).2 z
  have hMinus (p : S4) (i : Fin n) (hi : ρ i p ≠ 0) (z : TwistedMinus E p) :
      (∑ j : PairIndex, inner ℂ (cm i j p) z • cm i j p) = z ∧
        (∑ j : PairIndex, ‖inner ℂ (cm i j p) z‖ ^ 2) = ‖z‖ ^ 2 := by
    have hp : p ∈ S4LocalTwistedCharts.minusBase E (a i) (a i) :=
      (hSupport i (subset_tsupport (ρ i) hi)).2
    exact ((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E (a i) (a i)).2 p hp).2 z
  let Iplus (p : S4) : TwistedPlus E p →ₗᵢ[ℂ] BlockModel n :=
    blockIsometry (fun i => ρ i p) (fun i j => cp i j p)
      (fun i => hNonneg i p) (hSquares p) (fun i hi z => (hPlus p i hi z).2)
  let Jplus (p : S4) : BlockModel n →ₗ[ℂ] TwistedPlus E p :=
    extractionMap (fun i => ρ i p) (fun i j => cp i j p)
  let Iminus (p : S4) : TwistedMinus E p →ₗᵢ[ℂ] BlockModel n :=
    blockIsometry (fun i => ρ i p) (fun i j => cm i j p)
      (fun i => hNonneg i p) (hSquares p) (fun i hi z => (hMinus p i hi z).2)
  let Jminus (p : S4) : BlockModel n →ₗ[ℂ] TwistedMinus E p :=
    extractionMap (fun i => ρ i p) (fun i j => cm i j p)
  refine ⟨n, a, ρ, hSmooth, hSupport, hNonneg, hSquares, ?_⟩
  refine ⟨Iplus, Jplus, Iminus, Jminus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p z k
    rfl
  · intro p y
    rfl
  · intro p z
    exact extraction_analysis (fun i => ρ i p) (fun i j => cp i j p) (hSquares p)
      (fun i hi w => (hPlus p i hi w).1) z
  · intro p z y
    exact analysis_adjoint_extraction (fun i => ρ i p) (fun i j => cp i j p) z y
  · intro p z k
    rfl
  · intro p y
    rfl
  · intro p z
    exact extraction_analysis (fun i => ρ i p) (fun i j => cm i j p) (hSquares p)
      (fun i hi w => (hMinus p i hi w).1) z
  · intro p z y
    exact analysis_adjoint_extraction (fun i => ρ i p) (fun i j => cm i j p) z y

run_cmd recordBoundary "WHOLE_ORIGINAL_CHIRAL_ISOMETRIES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedPatchedFiberIsometries
