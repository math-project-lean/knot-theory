import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
import KnotHolonomy.ProofExecution20261113.S4SquaredCutoffCovariantL2Approximation
import KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakCoordinateCutoffApproximation

universe u

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B357:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fcaa22103fd3_B357_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B357" then
    IO.FS.withFile "B357_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev μE := (volume : Measure E4)
private abbrev μRound := S4RoundVolume.roundVolume
private abbrev ChartL2 := Lp Coordinates 2 μE
private abbrev X (p : S4) (i : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev Y (c : Bool) (i : Fin 4) (x : E4) : Tangent (sphereMap c x) :=
  nativeTangent c x (basis i)

private def epsilon (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem epsilon_positive (n : ℕ) : 0 < epsilon n := by
  unfold epsilon
  positivity

private theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

section NativePatch

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (σ : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ p))

private abbrev sectionCoord (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) (c : Bool)
    (s : RoundL2Raw V) (x : E4) : Coordinates :=
  coord (sphereMap c x) (s.1 (sphereMap c x))

private abbrev jetCoord (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) (c : Bool)
    (j : RoundJetRaw V TensorModel) (i : Fin 4) (x : E4) : Coordinates :=
  coord (sphereMap c x) (j.1 (sphereMap c x) (Y c i x))

private abbrev connectionTerm (coeff : Fin 4 → Column → E4 → Coordinates)
    (i : Fin 4) (f : E4 → Coordinates) (x : E4) : Coordinates :=
  ∑ k : Column, f x k • coeff i k x

private abbrev NativeExtension (D : CovariantDerivative (𝓡 4) TensorModel V)
    (U : Set S4) (c : Bool) (coord : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (coeff : Fin 4 → Column → E4 → Coordinates) : Prop :=
  ∀ (φ : E4 → Coordinates), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ sphereMap c ⁻¹' U →
    ∃ τ : (p : S4) → V p, SmoothSection τ ∧
      (∀ x : E4, coord (sphereMap c x) (τ (sphereMap c x)) = φ x) ∧
      (∀ (i : Fin 4) (x : E4),
        coord (sphereMap c x) (D τ (sphereMap c x) (Y c i x)) =
          fderiv ℝ φ x (basis i) + connectionTerm coeff i φ x) ∧
      (∀ p : S4, p ∉ sphereMap c '' tsupport φ → τ p = 0 ∧ D τ p = 0)

private abbrev NativeRaw (D : CovariantDerivative (𝓡 4) TensorModel V) : Prop :=
  ∀ σ : (p : S4) → V p, SmoothSection σ →
    ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (∀ p : S4, s.1 p = σ p) ∧ (∀ p : S4, j.1 p = D σ p)

private abbrev NativeEnergy (U : Set S4) (c : Bool)
    (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) : Prop :=
  ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
    (∀ p : S4, p ∉ U → s.1 p = 0 ∧ j.1 p = 0) → ∀ (z : ChartL2) (w : Fin 4 → ChartL2),
    (∀ᵐ x : E4 ∂μE, sectionCoord coord c s x = z x ∧
      ∀ i : Fin 4, jetCoord coord c j i x = w i x) →
    (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μRound) ≤ 16 * ‖z‖ ^ 2 ∧
    (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μRound) ≤ 4 * ∑ i : Fin 4, ‖w i‖ ^ 2


private theorem smooth_covariant_sub
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (σ τ : (p : S4) → V p) (hσ : SmoothSection σ) (hτ : SmoothSection τ) (p : S4) :
    D (σ - τ) p = D σ p - D τ p := by
  have hNeg : SmoothSection ((-1 : ℝ) • τ) := by
    rw [neg_one_smul]
    exact hτ.neg_section
  have hAdd : D (σ + (-1 : ℝ) • τ) p = D σ p + D ((-1 : ℝ) • τ) p :=
    D.isCovariantDerivativeOnUniv.add
      ((hσ p).mdifferentiableAt (by simp)) ((hNeg p).mdifferentiableAt (by simp))
  have hScale : D ((-1 : ℝ) • τ) p = (-1 : ℝ) • D τ p :=
    D.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
      ((hτ p).mdifferentiableAt (by simp))
  have hLinear : D (σ + (-1 : ℝ) • τ) p = D σ p + (-1 : ℝ) • D τ p :=
    hAdd.trans (congrArg (fun J : Tangent p →L[ℝ] V p => D σ p + J) hScale)
  simpa only [neg_one_smul, sub_eq_add_neg] using hLinear

run_cmd recordBoundary "ACTUAL_SMOOTH_NATIVE_JET_SUBTRACTION_END"

private theorem patch_approximation
    (D : CovariantDerivative (𝓡 4) TensorModel V) (U : Set S4) (c : Bool)
    (coord : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (coeff : Fin 4 → Column → E4 → Coordinates)
    (O : Set E4) (hO : IsOpen O) (hOU : O ⊆ sphereMap c ⁻¹' U)
    (f : E4 → Coordinates) (w : Fin 4 → E4 → Coordinates)
    (hLocal : ∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
      MemLp f 2 (μE.restrict K) ∧ MemLp (w i) 2 (μE.restrict K))
    (hWeak : ∀ (i : Fin 4) (φ : E4 → Coordinates), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μE ∧
      Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μE ∧
      (∫ x : E4, inner ℂ (w i x) (φ x) ∂μE) =
        -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μE))
    (hCoeff : ∀ i k, ContinuousOn (coeff i k) O)
    (hExtend : NativeExtension D U c coord coeff) (hRaw : NativeRaw D)
    (hEnergy : NativeEnergy U c coord)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hCompact : HasCompactSupport χ)
    (hSupport : tsupport χ ⊆ O) :
    let z := fun x : E4 => (χ x ^ 2) • f x;
    let v := fun (i : Fin 4) (x : E4) =>
      (χ x ^ 2) • (w i x + connectionTerm coeff i f x) +
        (2 * χ x * fderiv ℝ χ x (basis i)) • f x;
    ∃ (hz : MemLp z 2 μE) (hv : ∀ i : Fin 4, MemLp (v i) 2 μE)
      (σ : ℕ → (p : S4) → V p)
      (s : ℕ → RoundL2Raw V) (j : ℕ → RoundJetRaw V TensorModel)
      (Z : ℕ → ChartL2) (W : Fin 4 → ℕ → ChartL2),
      (∀ n : ℕ, SmoothSection (σ n) ∧
        (∀ p : S4, (s n).1 p = σ n p ∧ (j n).1 p = D (σ n) p) ∧
        (∀ p : S4, p ∉ sphereMap c '' tsupport χ → σ n p = 0 ∧ D (σ n) p = 0) ∧
        (∀ᵐ x : E4 ∂μE, sectionCoord coord c (s n) x = Z n x ∧
          ∀ i : Fin 4, jetCoord coord c (j n) i x = W i n x)) ∧
      Tendsto Z atTop (𝓝 (hz.toLp z)) ∧
      (∀ i : Fin 4, Tendsto (W i) atTop (𝓝 ((hv i).toLp (v i)))) ∧
      ∀ m n : ℕ,
        (∫ p : S4, ‖(s m).1 p - (s n).1 p‖ ^ 2 ∂μRound) ≤ 16 * ‖Z m - Z n‖ ^ 2 ∧
        (∫ p : S4, ∑ i : Fin 5, ‖(j m).1 p (X p i) - (j n).1 p (X p i)‖ ^ 2 ∂μRound) ≤
          4 * (∑ i : Fin 4, ‖W i m - W i n‖ ^ 2) := by
  classical
  intro z v
  obtain ⟨hz, hv, φ, fields, fieldJets, hφ, hFieldLimit, hJetLimit⟩ :=
    S4SquaredCutoffCovariantL2Approximation.four_coordinate_squared_cutoff_covariant_l2_approximation
      O f w hO hLocal hWeak coeff hCoeff χ hχ hCompact hSupport
  let Z (n : ℕ) := fields (epsilon n)
  let W (i : Fin 4) (n : ℕ) := fieldJets i (epsilon n)
  have hForEach (n : ℕ) := hφ (epsilon n) (epsilon_positive n)
  have hExtended (n : ℕ) :=
    hExtend (φ (epsilon n)) (hForEach n).1 (hForEach n).2.1
      ((hForEach n).2.2.1.trans (hSupport.trans hOU))
  choose σ hSmooth hσCoords hσJet hσExterior using hExtended
  have hRawEach (n : ℕ) := hRaw (σ n) (hSmooth n)
  choose sn jn hsn hjn using hRawEach
  have hExterior (n : ℕ) (p : S4) (hp : p ∉ sphereMap c '' tsupport χ) :
      σ n p = 0 ∧ D (σ n) p = 0 :=
    hσExterior n p (fun hpφ => hp (Set.image_mono (hForEach n).2.2.1 hpφ))
  have hRead (n : ℕ) : ∀ᵐ x : E4 ∂μE,
      sectionCoord coord c (sn n) x = Z n x ∧
      ∀ i : Fin 4, jetCoord coord c (jn n) i x = W i n x := by
    have hAllJets := ae_all_iff.2 ((hForEach n).2.2.2.2)
    filter_upwards [(hForEach n).2.2.2.1, hAllJets] with x hx hJets
    constructor
    · change coord (sphereMap c x) ((sn n).1 (sphereMap c x)) = Z n x
      rw [hsn, hσCoords]
      exact hx.symm
    · intro i
      change coord (sphereMap c x) ((jn n).1 (sphereMap c x) (Y c i x)) = W i n x
      rw [hjn, hσJet]
      exact (hJets i).symm
  refine ⟨hz, hv, σ, sn, jn, Z, W,
    fun n => ⟨hSmooth n, fun p => ⟨hsn n p, hjn n p⟩, hExterior n, hRead n⟩,
    hFieldLimit.comp epsilon_tendsto, fun i => (hJetLimit i).comp epsilon_tendsto, ?_⟩
  intro m n
  obtain ⟨sDiff, jDiff, hsDiff, hjDiff⟩ :=
    hRaw (σ m - σ n) ((hSmooth m).sub_section (hSmooth n))
  have hSubS (p : S4) : sDiff.1 p = (sn m).1 p - (sn n).1 p := by
    rw [hsDiff p, hsn m p, hsn n p] <;> rfl
  have hSubJ (p : S4) (v : Tangent p) :
      jDiff.1 p v = (jn m).1 p v - (jn n).1 p v := by
    calc
      _ = D (σ m - σ n) p v :=
        congrArg (fun J : Tangent p →L[ℝ] V p => J v) (hjDiff p)
      _ = D (σ m) p v - D (σ n) p v :=
        congrArg (fun J : Tangent p →L[ℝ] V p => J v)
          (smooth_covariant_sub D (σ m) (σ n) (hSmooth m) (hSmooth n) p)
      _ = _ := by rw [hjn m p, hjn n p]
  have hInside : sphereMap c '' tsupport χ ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    exact hOU (hSupport hx)
  have hDiffExterior (p : S4) (hp : p ∉ U) :
      sDiff.1 p = 0 ∧ jDiff.1 p = 0 := by
    have hNot : p ∉ sphereMap c '' tsupport χ := fun h => hp (hInside h)
    have hm := hExterior m p hNot
    have hn := hExterior n p hNot
    constructor
    · rw [hsDiff p]
      change σ m p - σ n p = 0
      rw [hm.1, hn.1, sub_zero]
    · rw [hjDiff p, smooth_covariant_sub D (σ m) (σ n) (hSmooth m) (hSmooth n) p,
        hm.2, hn.2, sub_zero]
  have hDiffRead : ∀ᵐ x : E4 ∂μE,
      sectionCoord coord c sDiff x = (Z m - Z n) x ∧
      ∀ i : Fin 4, jetCoord coord c jDiff i x = (W i m - W i n) x := by
    have hAllJets := ae_all_iff.2 fun i : Fin 4 => Lp.coeFn_sub (W i m) (W i n)
    filter_upwards [hRead m, hRead n, Lp.coeFn_sub (Z m) (Z n), hAllJets] with x hm hn hs hJ
    constructor
    · change (Z m - Z n) x = Z m x - Z n x at hs
      change coord (sphereMap c x) (sDiff.1 (sphereMap c x)) = _
      rw [hSubS, map_sub, hs]
      exact congrArg₂ (· - ·) hm.1 hn.1
    · intro i
      have hj := hJ i
      change (W i m - W i n) x = W i m x - W i n x at hj
      change coord (sphereMap c x) (jDiff.1 (sphereMap c x) (Y c i x)) = _
      rw [hSubJ, map_sub, hj]
      exact congrArg₂ (· - ·) (hm.2 i) (hn.2 i)
  have hBound := hEnergy sDiff jDiff hDiffExterior (Z m - Z n)
    (fun i => W i m - W i n) hDiffRead
  exact ⟨by simpa only [hSubS] using hBound.1, by simpa only [hSubJ] using hBound.2⟩

end NativePatch

run_cmd recordBoundary "COMPACT_APPROXIMANTS_AND_PAIRWISE_ROUND_ENERGY_END"

private def coordinateLinear {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    (column : Column → (p : S4) → V p) (p : S4) : V p →ₗ[ℝ] Coordinates :=
  ((WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun k : Column => (innerSL ℂ (column k p)).toLinearMap))).restrictScalars ℝ



theorem twistedPlus_native_weak_coordinate_cutoff_approximation :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedPlus E;
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let μS := S4RoundVolume.roundVolume;
  let H := Lp C 2 μ;
  ∀ (a b : S4) (c : Bool),
    let U := S4LocalTwistedCharts.plusBase E a b;
    let column := fun (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (v : V p) =>
      (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (column j p) v) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let γ := fun (i : Fin 4) (j : Fin 2 × Fin 2) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (O : Set E4), IsOpen O → O ⊆ sphereMap c ⁻¹' U →
      ∀ (f : E4 → C) (w : Fin 4 → E4 → C),
        (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
          MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
        (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
          (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
            -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
        ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
          let G := fun (i : Fin 4) (x : E4) => ∑ j : Fin 2 × Fin 2, f x j • γ i j x;
          let z := fun x : E4 => (χ x ^ 2) • f x;
          let v := fun (i : Fin 4) (x : E4) =>
            (χ x ^ 2) • (w i x + G i x) + (2 * χ x * fderiv ℝ χ x (basis i)) • f x;
          ∃ (hz : MemLp z 2 μ) (hv : ∀ i : Fin 4, MemLp (v i) 2 μ)
            (σ : ℕ → (p : S4) → V p)
            (s : ℕ → RoundL2Raw V) (j : ℕ → RoundJetRaw V TensorModel)
            (Z : ℕ → H) (W : Fin 4 → ℕ → H),
            (∀ n : ℕ,
              ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
              (∀ p : S4, (s n).1 p = σ n p ∧ (j n).1 p = D (σ n) p) ∧
              (∀ p : S4, p ∉ sphereMap c '' tsupport χ → σ n p = 0 ∧ D (σ n) p = 0) ∧
              (∀ᵐ x : E4 ∂μ,
                coord (sphereMap c x) ((s n).1 (sphereMap c x)) = Z n x ∧
                (∀ i : Fin 4, coord (sphereMap c x) ((j n).1 (sphereMap c x) (Y i x)) = W i n x))) ∧
            Tendsto Z atTop (𝓝 (hz.toLp z)) ∧
            (∀ i : Fin 4, Tendsto (W i) atTop (𝓝 ((hv i).toLp (v i)))) ∧
            ∀ m n : ℕ,
              (∫ p : S4, ‖(s m).1 p - (s n).1 p‖ ^ 2 ∂μS) ≤ 16 * ‖Z m - Z n‖ ^ 2 ∧
              (∫ p : S4, ∑ i : Fin 5, ‖(j m).1 p (X p i) - (j n).1 p (X p i)‖ ^ 2 ∂μS) ≤
                4 * (∑ i : Fin 4, ‖W i m - W i n‖ ^ 2) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let patchForFiber := @patch_approximation (TwistedPlus E)
  let patchWithNorm := @patchForFiber
    (fun p => inferInstanceAs (NormedAddCommGroup (TwistedPlus E p)))
  let patchWithReal := @patchWithNorm
    (fun p => inferInstanceAs (NormedSpace ℝ (TwistedPlus E p)))
  let patchWithTopology := @patchWithReal (plusRealPrebundle E).totalSpaceTopology
  let patchWithBundle := @patchWithTopology (plusRealPrebundle E).toFiberBundle
  let nativePatch := @patchWithBundle (plusRealPrebundle E).toVectorBundle
  intro hA hComplex hMetric V D C μ μS H a b c U column read Y X γ O hO hOU f w hLocal hWeak
  intro χ hχ hCompact hSupport
  let coord (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  let coeff (i : Fin 4) (k : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column k) (sphereMap c x) (Y i x))
  have hCov :=
    S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
      E A hA hComplex hMetric a b c
  have hCoeff (i : Fin 4) (k : Column) : ContinuousOn (coeff i k) O :=
    (hCov.1 i k).continuousOn.mono hOU
  have hExtend : NativeExtension D U c coord coeff := by
    intro φ hSmooth hCompactφ hSupportφ
    obtain ⟨τ, hτ, _, hτCoords, hτJet, hτExterior⟩ :=
      S4NativeCompactStereographicJetExtension.twistedPlus_global_compact_stereographic_jet_extension
        E A hA hComplex hMetric a b c φ hSmooth hCompactφ hSupportφ
    exact ⟨τ, hτ, hτCoords, hτJet, hτExterior⟩
  have hRaw : NativeRaw D :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).1
  have hEnergy : NativeEnergy (V := TwistedPlus E) U c coord := by
    intro r l hOutside z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedPlus_chart_supported_native_raw_energy
      E a b c r l hOutside z w hRead).2.2
  let patch := nativePatch D U c coord coeff O hO hOU f w hLocal hWeak
  exact patch hCoeff hExtend hRaw hEnergy χ hχ hCompact hSupport

run_cmd recordBoundary "EXACT_NATIVE_PLUS_WEAK_COORDINATE_APPROXIMATION_END"

theorem twistedMinus_native_weak_coordinate_cutoff_approximation :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedMinus E;
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let μS := S4RoundVolume.roundVolume;
  let H := Lp C 2 μ;
  ∀ (a b : S4) (c : Bool),
    let U := S4LocalTwistedCharts.minusBase E a b;
    let column := fun (j : Fin 2 × Fin 2) (p : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (v : V p) =>
      (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (column j p) v) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let γ := fun (i : Fin 4) (j : Fin 2 × Fin 2) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (O : Set E4), IsOpen O → O ⊆ sphereMap c ⁻¹' U →
      ∀ (f : E4 → C) (w : Fin 4 → E4 → C),
        (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
          MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
        (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
          (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
            -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
        ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
          let G := fun (i : Fin 4) (x : E4) => ∑ j : Fin 2 × Fin 2, f x j • γ i j x;
          let z := fun x : E4 => (χ x ^ 2) • f x;
          let v := fun (i : Fin 4) (x : E4) =>
            (χ x ^ 2) • (w i x + G i x) + (2 * χ x * fderiv ℝ χ x (basis i)) • f x;
          ∃ (hz : MemLp z 2 μ) (hv : ∀ i : Fin 4, MemLp (v i) 2 μ)
            (σ : ℕ → (p : S4) → V p)
            (s : ℕ → RoundL2Raw V) (j : ℕ → RoundJetRaw V TensorModel)
            (Z : ℕ → H) (W : Fin 4 → ℕ → H),
            (∀ n : ℕ,
              ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
              (∀ p : S4, (s n).1 p = σ n p ∧ (j n).1 p = D (σ n) p) ∧
              (∀ p : S4, p ∉ sphereMap c '' tsupport χ → σ n p = 0 ∧ D (σ n) p = 0) ∧
              (∀ᵐ x : E4 ∂μ,
                coord (sphereMap c x) ((s n).1 (sphereMap c x)) = Z n x ∧
                (∀ i : Fin 4, coord (sphereMap c x) ((j n).1 (sphereMap c x) (Y i x)) = W i n x))) ∧
            Tendsto Z atTop (𝓝 (hz.toLp z)) ∧
            (∀ i : Fin 4, Tendsto (W i) atTop (𝓝 ((hv i).toLp (v i)))) ∧
            ∀ m n : ℕ,
              (∫ p : S4, ‖(s m).1 p - (s n).1 p‖ ^ 2 ∂μS) ≤ 16 * ‖Z m - Z n‖ ^ 2 ∧
              (∫ p : S4, ∑ i : Fin 5, ‖(j m).1 p (X p i) - (j n).1 p (X p i)‖ ^ 2 ∂μS) ≤
                4 * (∑ i : Fin 4, ‖W i m - W i n‖ ^ 2) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let patchForFiber := @patch_approximation (TwistedMinus E)
  let patchWithNorm := @patchForFiber
    (fun p => inferInstanceAs (NormedAddCommGroup (TwistedMinus E p)))
  let patchWithReal := @patchWithNorm
    (fun p => inferInstanceAs (NormedSpace ℝ (TwistedMinus E p)))
  let patchWithTopology := @patchWithReal (minusRealPrebundle E).totalSpaceTopology
  let patchWithBundle := @patchWithTopology (minusRealPrebundle E).toFiberBundle
  let nativePatch := @patchWithBundle (minusRealPrebundle E).toVectorBundle
  intro hA hComplex hMetric V D C μ μS H a b c U column read Y X γ O hO hOU f w hLocal hWeak
  intro χ hχ hCompact hSupport
  let coord (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  let coeff (i : Fin 4) (k : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column k) (sphereMap c x) (Y i x))
  have hCov :=
    S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
      E A hA hComplex hMetric a b c
  have hCoeff (i : Fin 4) (k : Column) : ContinuousOn (coeff i k) O :=
    (hCov.1 i k).continuousOn.mono hOU
  have hExtend : NativeExtension D U c coord coeff := by
    intro φ hSmooth hCompactφ hSupportφ
    obtain ⟨τ, hτ, _, hτCoords, hτJet, hτExterior⟩ :=
      S4NativeCompactStereographicJetExtension.twistedMinus_global_compact_stereographic_jet_extension
        E A hA hComplex hMetric a b c φ hSmooth hCompactφ hSupportφ
    exact ⟨τ, hτ, hτCoords, hτJet, hτExterior⟩
  have hRaw : NativeRaw D :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).2
  have hEnergy : NativeEnergy (V := TwistedMinus E) U c coord := by
    intro r l hOutside z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedMinus_chart_supported_native_raw_energy
      E a b c r l hOutside z w hRead).2.2
  let patch := nativePatch D U c coord coeff O hO hOU f w hLocal hWeak
  exact patch hCoeff hExtend hRaw hEnergy χ hχ hCompact hSupport

run_cmd recordBoundary "EXACT_NATIVE_MINUS_WEAK_COORDINATE_APPROXIMATION_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakCoordinateCutoffApproximation

set_option linter.ambiguousOpen false
