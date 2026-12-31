import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantToLocalDistribution
import KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
import KnotHolonomy.ProofExecution20261113.S4SquaredCutoffCovariantL2Approximation
import KnotHolonomy.ProofExecution20261113.S4NativeWeightedRawSobolevPair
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeSquaredCutoffGraphApproximation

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
  let message := s!"B279:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_743cab266c41_B279_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B279" then
    IO.FS.withFile "B279_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem cutoff_square_derivative (ψ : S4 → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (p : S4) (v : Tangent p) :
    mvfderiv (𝓡 4) (fun q : S4 => (ψ q) ^ 2) p v =
      2 * ψ p * mvfderiv (𝓡 4) ψ p v := by
  have h := (hψ p).mdifferentiableAt (by simp)
  simp_rw [pow_two, mvfderiv_fun_mul h h, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cutoff_pullback_derivative (ψ : S4 → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (c : Bool) (x v : E4) :
    mvfderiv (𝓡 4) ψ (sphereMap c x) (nativeTangent c x v) =
      fderiv ℝ (fun y : E4 => ψ (sphereMap c y)) x v := by
  have hψAt : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ψ (sphereMap c x) :=
    (hψ (sphereMap c x)).mdifferentiableAt (by simp)
  have hmap : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x :=
    (sphereMap_smooth c ∞).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply x hψAt hmap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  change mvfderiv 𝓘(ℝ, E4) (ψ ∘ sphereMap c) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = _ at h
  rw [mvfderiv_eq_fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  change fderiv ℝ (fun y : E4 => ψ (sphereMap c y)) x v =
    mvfderiv (𝓡 4) ψ (sphereMap c x) (nativeTangent c x v) at h
  exact h.symm

private theorem cutoff_support_pullback (ψ : S4 → ℝ) (c : Bool) :
    tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ sphereMap c ⁻¹' tsupport ψ := by
  have hClosed : IsClosed (tsupport ψ) := isClosed_closure
  apply closure_minimal _ (hClosed.preimage (sphereMap_smooth c ∞).continuous)
  intro x hx
  exact subset_closure hx

private theorem squared_lp_error_tendsto (f : ℝ → ChartL2) (z : ChartL2)
    (h : Tendsto f (𝓝 (0 : ℝ)) (𝓝 z)) :
    Tendsto (fun n : ℕ => ‖f (epsilon n) - z‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
  simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    ((h.comp epsilon_tendsto).sub (tendsto_const_nhds (x := z))).norm.pow 2

run_cmd recordBoundary "ACTUAL_CUTOFF_SUPPORT_AND_DERIVATIVE_END"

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

private abbrev weakDerivative (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) (c : Bool)
    (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
    (coeff : Fin 4 → Column → E4 → Coordinates) (i : Fin 4) (x : E4) : Coordinates :=
  jetCoord coord c j i x - connectionTerm coeff i (sectionCoord coord c s) x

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

private abbrev NativeAffine (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V] : Prop :=
  ∀ (α β : S4 → ℝ), Continuous α → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β →
    ∀ (s t : RoundL2Raw V) (j k : RoundJetRaw V TensorModel),
      ∃ (r : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
        (∀ p : S4, r.1 p = t.1 p + α p • s.1 p) ∧
        (∀ (p : S4) (v : Tangent p),
          l.1 p v = k.1 p v + α p • j.1 p v + mvfderiv (𝓡 4) β p v • s.1 p)

private abbrev NativeEnergy (U : Set S4) (c : Bool)
    (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) : Prop :=
  ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
    (∀ p : S4, p ∉ U → s.1 p = 0 ∧ j.1 p = 0) → ∀ (z : ChartL2) (w : Fin 4 → ChartL2),
    (∀ᵐ x : E4 ∂μE, sectionCoord coord c s x = z x ∧
      ∀ i : Fin 4, jetCoord coord c j i x = w i x) →
    (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μRound) ≤ 16 * ‖z‖ ^ 2 ∧
    (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μRound) ≤ 4 * ∑ i : Fin 4, ‖w i‖ ^ 2

private theorem raw_difference (hAffine : NativeAffine V)
    (s t : RoundL2Raw V) (j k : RoundJetRaw V TensorModel) :
    ∃ (r : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
      (∀ p : S4, r.1 p = t.1 p - s.1 p) ∧
      (∀ (p : S4) (v : Tangent p), l.1 p v = k.1 p v - j.1 p v) := by
  obtain ⟨r, l, hr, hl⟩ := hAffine (fun _ => -1) (fun _ => 0)
    continuous_const contMDiff_const s t j k
  refine ⟨r, l, ?_, ?_⟩
  · intro p
    simpa only [neg_one_smul, sub_eq_add_neg] using hr p
  · intro p v
    simpa only [neg_one_smul, sub_eq_add_neg, mvfderiv_const, ContinuousLinearMap.zero_apply,
      zero_smul, add_zero] using hl p v

private theorem patch_approximation
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (U : Set S4) (hU : IsOpen U) (c : Bool)
    (coord : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (coeff : Fin 4 → Column → E4 → Coordinates)
    (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
    (hLocal : ∀ i : Fin 4,
      (∀ K : Set E4, IsCompact K → K ⊆ sphereMap c ⁻¹' U →
        MemLp (sectionCoord coord c s) 2 (μE.restrict K) ∧
        MemLp (weakDerivative coord c s j coeff i) 2 (μE.restrict K)) ∧
      (∀ φ : E4 → Coordinates, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ sphereMap c ⁻¹' U →
        Integrable (fun x : E4 => inner ℂ (weakDerivative coord c s j coeff i x) (φ x)) μE ∧
        Integrable (fun x : E4 => inner ℂ (sectionCoord coord c s x)
          (fderiv ℝ φ x (basis i))) μE ∧
        (∫ x : E4, inner ℂ (weakDerivative coord c s j coeff i x) (φ x) ∂μE) =
          -(∫ x : E4, inner ℂ (sectionCoord coord c s x) (fderiv ℝ φ x (basis i)) ∂μE)))
    (hCoeff : ∀ i k, ContinuousOn (coeff i k) (sphereMap c ⁻¹' U))
    (hExtend : NativeExtension D U c coord coeff) (hRaw : NativeRaw D)
    (hAffine : NativeAffine V) (hEnergy : NativeEnergy U c coord)
    (ψ : S4 → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψU : tsupport ψ ⊆ U ∩ Set.range (sphereMap c))
    (hCompact : HasCompactSupport (fun x : E4 => ψ (sphereMap c x)))
    (hSupport : tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ sphereMap c ⁻¹' U) :
    let χ := fun p : S4 => (ψ p) ^ 2;
    ∃ (s₀ : RoundL2Raw V) (j₀ : RoundJetRaw V TensorModel)
      (σ : ℕ → (p : S4) → V p)
      (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
      (∀ p : S4, s₀.1 p = χ p • s.1 p) ∧
      (∀ (p : S4) (v : Tangent p),
        j₀.1 p v = χ p • j.1 p v + mvfderiv (𝓡 4) χ p v • s.1 p) ∧
      (∀ n : ℕ, SmoothSection (σ n) ∧
        (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
        (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
      Tendsto (fun n : ℕ => ∫ p : S4, ‖(sₙ n).1 p - s₀.1 p‖ ^ 2 ∂μRound)
        atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n : ℕ => ∫ p : S4, ∑ i : Fin 5, ‖(jₙ n).1 p (X p i) -
        j₀.1 p (X p i)‖ ^ 2 ∂μRound) atTop (𝓝 (0 : ℝ)) := by
  classical
  intro χ
  let θ := fun x : E4 => ψ (sphereMap c x)
  let O := sphereMap c ⁻¹' U
  let f := sectionCoord coord c s
  let w := weakDerivative coord c s j coeff
  have hθ : ContDiff ℝ ∞ θ := (hψ.comp (sphereMap_smooth c ∞)).contDiff
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ := hψ.pow 2
  have hO : IsOpen O := hU.preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨hu, hv, φ, fields, fieldJets, hφ, hFieldLimit, hJetLimit⟩ :=
    S4SquaredCutoffCovariantL2Approximation.four_coordinate_squared_cutoff_covariant_l2_approximation
      O f w hO (fun i => (hLocal i).1) (fun i => (hLocal i).2)
      coeff hCoeff θ hθ hCompact hSupport
  have hForEach (n : ℕ) := hφ (epsilon n) (epsilon_positive n)
  have hExtended (n : ℕ) :=
    hExtend (φ (epsilon n)) (hForEach n).1 (hForEach n).2.1
      ((hForEach n).2.2.1.trans hSupport)
  choose σ hSmooth hσCoords hσJet hσExterior using hExtended
  have hRawEach (n : ℕ) := hRaw (σ n) (hSmooth n)
  choose sn jn hsn hjn using hRawEach
  have hZeroSmooth : SmoothSection (0 : (p : S4) → V p) :=
    Bundle.contMDiff_zeroSection ℝ V
  obtain ⟨zeroSection, zeroJet, hZeroSection, hZeroJet⟩ := hRaw 0 hZeroSmooth
  obtain ⟨s0, j0, hs0Value, hj0Value⟩ :=
    hAffine χ χ hχ.continuous hχ s zeroSection j zeroJet
  have hs0 (p : S4) : s0.1 p = χ p • s.1 p := by
    simpa only [hZeroSection p, Pi.zero_apply, zero_add] using hs0Value p
  have hj0 (p : S4) (v : Tangent p) :
      j0.1 p v = χ p • j.1 p v + mvfderiv (𝓡 4) χ p v • s.1 p := by
    simpa only [hZeroJet p, D.zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add]
      using hj0Value p v
  have hSupportSphere (n : ℕ) :
      sphereMap c '' tsupport (φ (epsilon n)) ⊆ tsupport ψ := by
    rintro p ⟨x, hx, rfl⟩
    exact cutoff_support_pullback ψ c ((hForEach n).2.2.1 hx)
  have hExterior (n : ℕ) (p : S4) (hp : p ∉ tsupport ψ) :
      σ n p = 0 ∧ D (σ n) p = 0 :=
    hσExterior n p (fun h => hp (hSupportSphere n h))
  have hTargetExterior (p : S4) (hp : p ∉ U) : s0.1 p = 0 ∧ j0.1 p = 0 := by
    have hNot : p ∉ tsupport ψ := fun h => hp (hψU h).1
    have hψ0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hNot
    have hχ0 : χ p = 0 := by simp [χ, hψ0]
    refine ⟨by rw [hs0, hχ0, zero_smul], ?_⟩
    ext v
    rw [hj0, show mvfderiv (𝓡 4) χ p v = 2 * ψ p * mvfderiv (𝓡 4) ψ p v
      from cutoff_square_derivative ψ hψ p v, hχ0, hψ0]
    simp only [mul_zero, zero_mul, zero_smul, add_zero, ContinuousLinearMap.zero_apply]
  have hTargetSection (x : E4) :
      sectionCoord coord c s0 x = (θ x ^ 2) • f x := by
    change coord (sphereMap c x) (s0.1 (sphereMap c x)) = _
    rw [hs0, map_smul]
  have hTargetJet (i : Fin 4) (x : E4) :
      jetCoord coord c j0 i x =
        (θ x ^ 2) • (w i x + connectionTerm coeff i f x) +
          (2 * θ x * fderiv ℝ θ x (basis i)) • f x := by
    change coord (sphereMap c x) (j0.1 (sphereMap c x) (Y c i x)) = _
    rw [hj0, map_add, map_smul, map_smul]
    have hDχ : mvfderiv (𝓡 4) χ (sphereMap c x) (Y c i x) =
        2 * θ x * fderiv ℝ θ x (basis i) :=
      (cutoff_square_derivative ψ hψ _ _).trans
        (congrArg (fun t : ℝ => 2 * θ x * t) (cutoff_pullback_derivative ψ hψ c x (basis i)))
    rw [hDχ, show w i x + connectionTerm coeff i f x = jetCoord coord c j i x
      from sub_add_cancel _ _]
  have hDifferences (n : ℕ) := raw_difference hAffine s0 (sn n) j0 (jn n)
  choose rs rj hrs hrj using hDifferences
  have hDiffExterior (n : ℕ) (p : S4) (hp : p ∉ U) :
      (rs n).1 p = 0 ∧ (rj n).1 p = 0 := by
    have hσ := hExterior n p (fun h => hp (hψU h).1)
    obtain ⟨hsZero, hjZero⟩ := hTargetExterior p hp
    refine ⟨by rw [hrs, hsn, hσ.1, hsZero, sub_zero], ?_⟩
    ext v
    rw [hrj, hjn, hσ.2, hjZero]
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
  let uLp : ChartL2 := hu.toLp _
  let vLp (i : Fin 4) : ChartL2 := (hv i).toLp _
  have hSectionRead (n : ℕ) (x : E4) : sectionCoord coord c (sn n) x = φ (epsilon n) x := by
    change coord (sphereMap c x) ((sn n).1 (sphereMap c x)) = _
    rw [hsn]
    exact hσCoords n x
  have hJetRead (n : ℕ) (i : Fin 4) (x : E4) :
      jetCoord coord c (jn n) i x = fderiv ℝ (φ (epsilon n)) x (basis i) +
        connectionTerm coeff i (φ (epsilon n)) x := by
    change coord (sphereMap c x) ((jn n).1 (sphereMap c x) (Y c i x)) = _
    rw [hjn]
    exact hσJet n i x
  have hDiffRead (n : ℕ) : ∀ᵐ x : E4 ∂μE,
      sectionCoord coord c (rs n) x = (fields (epsilon n) - uLp) x ∧
      ∀ i : Fin 4, jetCoord coord c (rj n) i x = (fieldJets i (epsilon n) - vLp i) x := by
    have hAllJets := ae_all_iff.2 fun i : Fin 4 =>
      ((hForEach n).2.2.2.2 i).and
        ((hv i).coeFn_toLp.and (Lp.coeFn_sub (fieldJets i (epsilon n)) (vLp i)))
    filter_upwards [(hForEach n).2.2.2.1, hu.coeFn_toLp,
      Lp.coeFn_sub (fields (epsilon n)) uLp, hAllJets] with x hφx hux hSub hxJets
    constructor
    · change (fields (epsilon n) - uLp) x = fields (epsilon n) x - uLp x at hSub
      change coord (sphereMap c x) ((rs n).1 (sphereMap c x)) = _
      rw [hrs, map_sub, hSub, hφx, hux]
      exact congrArg₂ (· - ·) (hSectionRead n x) (hTargetSection x)
    · intro i
      obtain ⟨hVx, hvx, hSub⟩ := hxJets i
      change (fieldJets i (epsilon n) - vLp i) x = fieldJets i (epsilon n) x - vLp i x at hSub
      change coord (sphereMap c x) ((rj n).1 (sphereMap c x) (Y c i x)) = _
      rw [hrj, map_sub, hSub, hVx, hvx]
      exact congrArg₂ (· - ·) (hJetRead n i x) (hTargetJet i x)
  have hEnergyBound (n : ℕ) :=
    hEnergy (rs n) (rj n) (hDiffExterior n) (fields (epsilon n) - uLp)
      (fun i => fieldJets i (epsilon n) - vLp i) (hDiffRead n)
  have hSqueezeSection :
      Tendsto (fun n : ℕ => 16 * ‖fields (epsilon n) - uLp‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (16 : ℝ))).mul (squared_lp_error_tendsto fields uLp hFieldLimit)
  have hDirectionsLimit : Tendsto
      (fun n : ℕ => ∑ i : Fin 4, ‖fieldJets i (epsilon n) - vLp i‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ
        (fun i _ => squared_lp_error_tendsto (fieldJets i) (vLp i) (hJetLimit i)))
  have hSqueezeJet :
      Tendsto (fun n : ℕ => 4 * ∑ i : Fin 4, ‖fieldJets i (epsilon n) - vLp i‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hDirectionsLimit
  refine ⟨s0, j0, σ, sn, jn, hs0, hj0, ?_, ?_, ?_⟩
  · exact fun n => ⟨hSmooth n, fun p => ⟨hsn n p, hjn n p⟩, hExterior n⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSqueezeSection
    · intro n
      exact integral_nonneg fun p => sq_nonneg _
    · intro n
      simpa only [hrs] using (hEnergyBound n).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSqueezeJet
    · intro n
      exact integral_nonneg fun p => Finset.sum_nonneg fun i _ => sq_nonneg _
    · intro n
      simpa only [hrj] using (hEnergyBound n).2

end NativePatch

run_cmd recordBoundary "ACTUAL_NATIVE_PATCH_ENERGY_CONVERGENCE_END"

private def coordinateLinear {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    (column : Column → (p : S4) → V p) (p : S4) : V p →ₗ[ℝ] Coordinates :=
  ((WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun k : Column => (innerSL ℂ (column k p)).toLinearMap))).restrictScalars ℝ

theorem twistedPlus_native_squared_cutoff_graph_approximation :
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
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let μ := S4RoundVolume.roundVolume;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
        (ev : Fin 5 → Jet →L[ℂ] Sec)
        (J : (p : S4) → C →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
      (∀ s : RoundL2Raw V,
        (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
          fun p : S4 => I p (s.1 p)) →
      (∀ s t : RoundL2Raw V,
        inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
          (Quotient.mk (roundL2SectionSetoid V) t) =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
        ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.plusBase E a b;
        let O := sphereMap c ⁻¹' U;
        ∀ (ψ : S4 → ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
          tsupport ψ ⊆ U ∩ Set.range (sphereMap c) →
          HasCompactSupport (fun x : E4 => ψ (sphereMap c x)) →
          tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ O →
          let χ := fun p : S4 => (ψ p) ^ 2;
          ∃ (s₀ : RoundL2Raw V) (j₀ : RoundJetRaw V TensorModel)
            (σ : ℕ → (p : S4) → V p)
            (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
            (∀ p : S4, s₀.1 p = χ p • s.1 p) ∧
            (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              j₀.1 p v = χ p • j.1 p v + mvfderiv (𝓡 4) χ p v • s.1 p) ∧
            (∀ n : ℕ,
              ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
              (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
              (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
            Tendsto (fun n : ℕ => ∫ p : S4, ‖(sₙ n).1 p - s₀.1 p‖ ^ 2 ∂μ)
              atTop (𝓝 (0 : ℝ)) ∧
            Tendsto (fun n : ℕ => ∫ p : S4, ∑ i : Fin 5, ‖(jₙ n).1 p (X p i) -
              j₀.1 p (X p i)‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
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
  intro hA hComplex hMetric
  intro V Sec Jet μ D projected gS gJ sInner jInner
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n C I encode ev J hJI hI hJ hEncode hInner hEval G s j hGraph a b c U O
    ψ hψ hψSupport hCompact hPullbackSupport
  let column (k : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p
  let coord (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  let coeff (i : Fin 4) (k : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column k) (sphereMap c x) (Y c i x))
  have hLocal (i : Fin 4) :=
    S4NativeWeakCovariantToLocalDistribution.native_weak_covariantPlus_implies_local_coordinate_distribution
      E A hA hComplex hMetric (gS := gS) (gJ := gJ)
      n I encode ev hEncode hInner hEval s j hGraph a b c i
  have hCov :=
    S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
      E A hA hComplex hMetric a b c
  have hCoeff (i : Fin 4) (k : Column) : ContinuousOn (coeff i k) O :=
    (hCov.1 i k).continuousOn
  have hExtend : NativeExtension D U c coord coeff := by
    intro φ hSmooth hCompactφ hSupportφ
    obtain ⟨τ, hτ, _, hτCoords, hτJet, hτExterior⟩ :=
      S4NativeCompactStereographicJetExtension.twistedPlus_global_compact_stereographic_jet_extension
        E A hA hComplex hMetric a b c φ hSmooth hCompactφ hSupportφ
    exact ⟨τ, hτ, hτCoords, hτJet, hτExterior⟩
  have hRaw : NativeRaw D :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).1
  have hAffine : NativeAffine V :=
    S4NativeWeightedRawSobolevPair.exists_affine_weighted_native_raw_sobolev_pair
      V n I J hJI hI hJ
  have hEnergy : NativeEnergy (V := TwistedPlus E) U c coord := by
    intro r l hOutside z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedPlus_chart_supported_native_raw_energy
      E a b c r l hOutside z w hRead).2.2
  have hOpen : IsOpen U := S4LocalTwistedCharts.plus_base_open E a b
  let patch := nativePatch D U hOpen c coord coeff s j
  let bridgedPatch := patch hLocal hCoeff hExtend hRaw hAffine hEnergy
  exact bridgedPatch ψ hψ hψSupport hCompact hPullbackSupport


run_cmd recordBoundary "EXACT_NATIVE_PLUS_GRAPH_APPROXIMATION_END"

theorem twistedMinus_native_squared_cutoff_graph_approximation :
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
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let μ := S4RoundVolume.roundVolume;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
        (ev : Fin 5 → Jet →L[ℂ] Sec)
        (J : (p : S4) → C →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
      (∀ s : RoundL2Raw V,
        (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
          fun p : S4 => I p (s.1 p)) →
      (∀ s t : RoundL2Raw V,
        inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
          (Quotient.mk (roundL2SectionSetoid V) t) =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
        ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∀ (a b : S4) (c : Bool),
        let U := S4LocalTwistedCharts.minusBase E a b;
        let O := sphereMap c ⁻¹' U;
        ∀ (ψ : S4 → ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
          tsupport ψ ⊆ U ∩ Set.range (sphereMap c) →
          HasCompactSupport (fun x : E4 => ψ (sphereMap c x)) →
          tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ O →
          let χ := fun p : S4 => (ψ p) ^ 2;
          ∃ (s₀ : RoundL2Raw V) (j₀ : RoundJetRaw V TensorModel)
            (σ : ℕ → (p : S4) → V p)
            (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
            (∀ p : S4, s₀.1 p = χ p • s.1 p) ∧
            (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              j₀.1 p v = χ p • j.1 p v + mvfderiv (𝓡 4) χ p v • s.1 p) ∧
            (∀ n : ℕ,
              ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
              (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
              (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
            Tendsto (fun n : ℕ => ∫ p : S4, ‖(sₙ n).1 p - s₀.1 p‖ ^ 2 ∂μ)
              atTop (𝓝 (0 : ℝ)) ∧
            Tendsto (fun n : ℕ => ∫ p : S4, ∑ i : Fin 5, ‖(jₙ n).1 p (X p i) -
              j₀.1 p (X p i)‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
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
  intro hA hComplex hMetric
  intro V Sec Jet μ D projected gS gJ sInner jInner
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n C I encode ev J hJI hI hJ hEncode hInner hEval G s j hGraph a b c U O
    ψ hψ hψSupport hCompact hPullbackSupport
  let column (k : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
      S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b k.2 p
  let coord (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  let coeff (i : Fin 4) (k : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column k) (sphereMap c x) (Y c i x))
  have hLocal (i : Fin 4) :=
    S4NativeWeakCovariantToLocalDistribution.native_weak_covariantMinus_implies_local_coordinate_distribution
      E A hA hComplex hMetric (gS := gS) (gJ := gJ)
      n I encode ev hEncode hInner hEval s j hGraph a b c i
  have hCov :=
    S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
      E A hA hComplex hMetric a b c
  have hCoeff (i : Fin 4) (k : Column) : ContinuousOn (coeff i k) O :=
    (hCov.1 i k).continuousOn
  have hExtend : NativeExtension D U c coord coeff := by
    intro φ hSmooth hCompactφ hSupportφ
    obtain ⟨τ, hτ, _, hτCoords, hτJet, hτExterior⟩ :=
      S4NativeCompactStereographicJetExtension.twistedMinus_global_compact_stereographic_jet_extension
        E A hA hComplex hMetric a b c φ hSmooth hCompactφ hSupportφ
    exact ⟨τ, hτ, hτCoords, hτJet, hτExterior⟩
  have hRaw : NativeRaw D :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).2
  have hAffine : NativeAffine V :=
    S4NativeWeightedRawSobolevPair.exists_affine_weighted_native_raw_sobolev_pair
      V n I J hJI hI hJ
  have hEnergy : NativeEnergy (V := TwistedMinus E) U c coord := by
    intro r l hOutside z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedMinus_chart_supported_native_raw_energy
      E a b c r l hOutside z w hRead).2.2
  have hOpen : IsOpen U := S4LocalTwistedCharts.minus_base_open E a b
  let patch := nativePatch D U hOpen c coord coeff s j
  let bridgedPatch := patch hLocal hCoeff hExtend hRaw hAffine hEnergy
  exact bridgedPatch ψ hψ hψSupport hCompact hPullbackSupport


run_cmd recordBoundary "EXACT_NATIVE_MINUS_GRAPH_APPROXIMATION_END"


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSquaredCutoffGraphApproximation

