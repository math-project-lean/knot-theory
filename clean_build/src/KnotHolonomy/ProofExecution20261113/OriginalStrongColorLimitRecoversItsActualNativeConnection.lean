import KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalGaugeCurvatureHasItsActualB481ColorRows (bracketColorConstant originalPairCurvatureColor)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def recoverNativeColorValue {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (f : Fin m → E4 → ℝ) (x : E4) : V := ∑ c : Fin m, f c x • b c

def ExpectedActualOrthonormalColorReconstructionKeepsItsSameValues : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (f : Fin m → E4 → ℝ),
    ∀ x c, colorRead b c (recoverNativeColorValue b f x) = f c x

def ExpectedActualNativeLimitConnectionKeepsItsOriginalWeakRows : Prop :=
  ∀ (K O : Set E4) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (u : Fin m → Fin 4 → E4 → ℝ) (D : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
    let ν : Measure E4 := volume.restrict K
    let A := fun i x => recoverNativeColorValue b (fun c => u c i) x
    let J := fun j i x => recoverNativeColorValue b (fun c => D c j i) x
    (∀ c i, MemLp (u c i) 2 ν) →
    (∀ c j i, MemLp (D c j i) 2 ν) →
    (∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ c j i, (∫ x, φ x * D c j i x ∂ν) =
        -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) * u c i x ∂ν)) →
    OriginalNativeAffineWeakRows K O A J

def ExpectedActualStrongCurvatureColorsRetainTheSameNativeASDLimit : Prop :=
  ∀ (K P : Set E4), IsCompact P → P ⊆ K →
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (u : Fin m → Fin 4 → E4 → ℝ) (D : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
    let aLim := fun i x => recoverNativeColorValue b (fun c => u c i) x
    let dLim := fun j i x => recoverNativeColorValue b (fun c => D c j i) x
    let F := fun n x => curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let L := fun x => curvatureRow (fun i => aLim i x) (fun j i => dLim j i x)
    let f := fun n => originalPairCurvatureColor (bracketColorConstant b)
      (fun c i x => colorRead b c (A n i x)) (fun c j i x => colorRead b c (J n j i x))
    let ℓ := originalPairCurvatureColor (bracketColorConstant b) u D
    let μK : Measure E4 := volume.restrict K
    let μP : Measure E4 := volume.restrict P
    (∀ n c p, MemLp (f n c p) 6 μP) →
    (∀ c p, MemLp (ℓ c p) 6 μP) →
    (∀ c p, Tendsto (fun n => eLpNorm (fun x => f n c p x - ℓ c p x) 6 μP) atTop (𝓝 0)) →
    (∀ᵐ x ∂μK, ∀ c p, ℓ c p x + ℓ c (ASDGeometry.complementaryPair p) x = 0) →
    (∀ x c p, colorRead b c (nativePairRead (L x) p) = ℓ c p x) ∧
    (∀ n i j, MemLp (fun x => F n x i j) 2 μP) ∧
    (∀ i j, MemLp (fun x => L x i j) 2 μP) ∧
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 μP) atTop (𝓝 0)) ∧
    (∀ᵐ x ∂μK, ∀ p,
      nativePairRead (L x) p + nativePairRead (L x) (ASDGeometry.complementaryPair p) = 0)


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalGaugeCurvatureHasItsActualB481ColorRows
  (the_actual_pair_curvature_color_keeps_the_original_order)
open OriginalGoodBallStrongCurvatureKeepsItsActualEnergy
  (ActualAlternatingCurvature the_actual_six_strong_curvature_rows_give_their_native_l2_limit)
open private bracket_swap from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts

theorem the_actual_orthonormal_color_reconstruction_keeps_its_same_values :
    ExpectedActualOrthonormalColorReconstructionKeepsItsSameValues := by
  intro m b f x c
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun d => f d x)
  change b.repr (∑ d : Fin m, v d • b d) c = v c
  rw [b.sum_repr_symm, b.repr.apply_symm_apply]

private theorem recoverNativeColorValue_memLp {ν : Measure E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (f : Fin m → E4 → ℝ)
    (hf : ∀ c, MemLp (f c) 2 ν) : MemLp (recoverNativeColorValue b f) 2 ν := by
  unfold recoverNativeColorValue
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)

private theorem integral_test_smul_recoverNativeColorValue {K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (f : Fin m → E4 → ℝ) (φ : E4 → ℝ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : ∀ c, MemLp (f c) 2 (volume.restrict K)) :
    (∫ x, φ x • recoverNativeColorValue b f x ∂(volume.restrict K)) =
      ∑ c : Fin m, (∫ x, φ x * f c x ∂(volume.restrict K)) • b c := by
  have hIntegrable (c : Fin m) : Integrable (fun x => φ x * f c x) (volume.restrict K) :=
    ((hf c).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hφc
  simp only [recoverNativeColorValue, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum Finset.univ (fun c _ => (hIntegrable c).smul_const (b c))]
  exact Finset.sum_congr rfl fun c _ => integral_smul_const _ (b c)

theorem the_actual_native_limit_connection_keeps_its_original_weak_rows :
    ExpectedActualNativeLimitConnectionKeepsItsOriginalWeakRows := by
  intro K O m b u D ν A J hu hD hWeak
  refine ⟨fun i => recoverNativeColorValue_memLp b _ (fun c => hu c i),
    fun j i => recoverNativeColorValue_memLp b _ (fun c => hD c j i), ?_⟩
  intro φ hφ hCompact hSupport j i
  let ψ : E4 → ℝ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hψ : Continuous ψ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψCompact : HasCompactSupport ψ :=
    hCompact.fderiv_apply ℝ (S4StereographicMetric.basis j)
  change (∫ x, φ x • recoverNativeColorValue b (fun c => D c j i) x ∂ν) =
    -(∫ x, ψ x • recoverNativeColorValue b (fun c => u c i) x ∂ν)
  rw [integral_test_smul_recoverNativeColorValue b _ φ hφ.continuous hCompact (fun c => hD c j i),
    integral_test_smul_recoverNativeColorValue b _ ψ hψ hψCompact (fun c => hu c i)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    rw [hWeak φ hφ hCompact hSupport c j i, neg_smul]

private theorem actual_curvatureRow_alternates (a : Fin 4 → V) (d : Fin 4 → Fin 4 → V) :
    ActualAlternatingCurvature (curvatureRow a d) := by
  intro i j
  rw [curvatureRow, curvatureRow, bracket_swap (a j) (a i)]
  abel

theorem the_same_actual_strong_curvature_colors_retain_their_native_asd_limit :
    ExpectedActualStrongCurvatureColorsRetainTheSameNativeASDLimit := by
  intro K P hP _ m b A J u D aLim dLim F L f ℓ μK μP hf hℓ hStrong hASD
  have hfRead (n : ℕ) (c : Fin m) (p : Fin 6) (x : E4) :
      colorRead b c (nativePairRead (F n x) p) = f n c p x :=
    (the_actual_pair_curvature_color_keeps_the_original_order m b (A n) (J n) c p x).symm
  have haLimRead (c : Fin m) (i : Fin 4) (x : E4) :
      colorRead b c (aLim i x) = u c i x :=
    the_actual_orthonormal_color_reconstruction_keeps_its_same_values m b (fun e => u e i) x c
  have hdLimRead (c : Fin m) (j i : Fin 4) (x : E4) :
      colorRead b c (dLim j i x) = D c j i x :=
    the_actual_orthonormal_color_reconstruction_keeps_its_same_values m b (fun e => D e j i) x c
  have hℓRead (c : Fin m) (p : Fin 6) (x : E4) :
      colorRead b c (nativePairRead (L x) p) = ℓ c p x := by
    rw [← the_actual_pair_curvature_color_keeps_the_original_order m b aLim dLim c p x]
    simp only [originalPairCurvatureColor, haLimRead, hdLimRead, ℓ]
  have hNative := the_actual_six_strong_curvature_rows_give_their_native_l2_limit m b P hP F L
    (fun n => Eventually.of_forall fun x => actual_curvatureRow_alternates (fun i => A n i x)
      (fun j i => J n j i x))
    (Eventually.of_forall fun x => actual_curvatureRow_alternates (fun i => aLim i x)
      (fun j i => dLim j i x))
    (fun n c p => by simpa only [hfRead] using hf n c p)
    (fun c p => by simpa only [hℓRead] using hℓ c p)
    (fun c p => by simpa only [hfRead, hℓRead] using hStrong c p)
  refine ⟨fun x c p => hℓRead c p x, fun n i j => (hNative i j).1 n, fun i j => (hNative i j).2.1,
    fun i j => (hNative i j).2.2, ?_⟩
  filter_upwards [hASD] with x hx p
  apply (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.2
  intro c
  rw [map_add, map_zero, hℓRead, hℓRead]
  exact hx c p
end KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
