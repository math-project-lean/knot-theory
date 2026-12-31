import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B274:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_87bee70dfea2_B274_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B274" then
    IO.FS.withFile "B274_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

section NativeJet

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, InnerProductSpace ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
  [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]

private abbrev frameCoordinates (column : Column → (p : S4) → V p)
    (p : S4) (z : V p) : Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) z)

private theorem frameCoordinates_zero (column : Column → (p : S4) → V p) (p : S4) :
    frameCoordinates column p 0 = 0 := by
  apply PiLp.ext
  intro j
  exact inner_zero_right (column j p)

private abbrev chartCoordinateDirection (c : Bool) (i : Fin 4) (x : E4) :=
  nativeTangent c x (basis i)

private abbrev chartCoefficients (D : CovariantDerivative (𝓡 4) TensorModel V)
    (column : Column → (p : S4) → V p) (c : Bool) (i : Fin 4) (j : Column) (x : E4) :=
  frameCoordinates column (sphereMap c x)
    (D (column j) (sphereMap c x) (chartCoordinateDirection c i x))

private abbrev smoothSection (τ : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p => Bundle.TotalSpace.mk' TensorModel p (τ p))

private theorem smooth_compact_chart_jet
    (D : CovariantDerivative (𝓡 4) TensorModel V) (U : Set S4)
    (column : Column → (p : S4) → V p) (c : Bool) (φ : E4 → Coordinates)
    (hCompact : HasCompactSupport φ) (hSupport : tsupport φ ⊆ sphereMap c ⁻¹' U)
    (hFrame : ∀ p : S4, p ∈ U → Orthonormal ℂ (fun j : Column => column j p))
    (hDifferentiate : ∀ τ : (p : S4) → V p, smoothSection τ →
      ∀ (i : Fin 4) (x : E4), x ∈ sphereMap c ⁻¹' U →
        frameCoordinates column (sphereMap c x)
          (D τ (sphereMap c x) (chartCoordinateDirection c i x)) =
          fderiv ℝ (fun y : E4 => frameCoordinates column (sphereMap c y) (τ (sphereMap c y)))
            x (basis i) +
            ∑ j : Column, (frameCoordinates column (sphereMap c x) (τ (sphereMap c x)) j) •
              chartCoefficients D column c i j x)
    (hExtend : ∃ τ : (p : S4) → V p, smoothSection τ ∧
      (∀ x : E4, τ (sphereMap c x) = ∑ j : Column, φ x j • column j (sphereMap c x)) ∧
      (∀ p : S4, p ∉ sphereMap c '' tsupport φ → τ p = 0)) :
    ∃ τ : (p : S4) → V p, smoothSection τ ∧
      (∀ x : E4, τ (sphereMap c x) = ∑ j : Column, φ x j • column j (sphereMap c x)) ∧
      (∀ x : E4, frameCoordinates column (sphereMap c x) (τ (sphereMap c x)) = φ x) ∧
      (∀ (i : Fin 4) (x : E4),
        frameCoordinates column (sphereMap c x)
          (D τ (sphereMap c x) (chartCoordinateDirection c i x)) =
            fderiv ℝ φ x (basis i) + ∑ j : Column, φ x j • chartCoefficients D column c i j x) ∧
      (∀ p : S4, p ∉ sphereMap c '' tsupport φ → τ p = 0 ∧ D τ p = 0) := by
  obtain ⟨τ, hSmooth, hReconstruct, hOutside⟩ := hExtend
  let K := sphereMap c '' tsupport φ
  have hKClosed : IsClosed K :=
    (hCompact.image (sphereMap_smooth c ∞).continuous).isClosed
  have hKsub : K ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    exact hSupport hx
  have hZeroSection : smoothSection (0 : (p : S4) → V p) :=
    Bundle.contMDiff_zeroSection ℝ V
  have hDZero (p : S4) (hp : p ∉ K) : D τ p = 0 := by
    have hGerm : ∀ᶠ q in 𝓝 p, τ q = (0 : (r : S4) → V r) q := by
      filter_upwards [hKClosed.isOpen_compl.mem_nhds hp] with q hq
      exact hOutside q hq
    have hEq := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hSmooth p).mdifferentiableAt (by simp))
      ((hZeroSection p).mdifferentiableAt (by simp)) Filter.univ_mem hGerm
    simpa only [D.zero, Pi.zero_apply] using hEq
  have hCoords (x : E4) :
      frameCoordinates column (sphereMap c x) (τ (sphereMap c x)) = φ x := by
    by_cases hx : sphereMap c x ∈ U
    · rw [hReconstruct x]
      apply PiLp.ext
      intro j
      exact (hFrame (sphereMap c x) hx).inner_right_fintype (fun k => φ x k) j
    · have hxK : sphereMap c x ∉ K := fun h => hx (hKsub h)
      have hxSupport : x ∉ tsupport φ := fun h => hx (hSupport h)
      rw [hOutside (sphereMap c x) hxK, frameCoordinates_zero,
        image_eq_zero_of_notMem_tsupport hxSupport]
  refine ⟨τ, hSmooth, hReconstruct, hCoords, ?_, fun p hp => ⟨hOutside p hp, hDZero p hp⟩⟩
  intro i x
  by_cases hx : sphereMap c x ∈ U
  · have h := hDifferentiate τ hSmooth i x hx
    rw [funext hCoords, hCoords x] at h
    exact h
  · have hxK : sphereMap c x ∉ K := fun h => hx (hKsub h)
    have hxSupport : x ∉ tsupport φ := fun h => hx (hSupport h)
    have hDerivative : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxSupport
    rw [hDZero (sphereMap c x) hxK, hDerivative, image_eq_zero_of_notMem_tsupport hxSupport]
    simp only [ContinuousLinearMap.zero_apply, frameCoordinates_zero, PiLp.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]

end NativeJet

run_cmd recordBoundary "CLOSED_SUPPORT_AND_READOUT_END"

theorem twistedPlus_global_compact_stereographic_jet_extension :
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
    ∀ (a b : S4) (c : Bool),
    let V := TwistedPlus E;
    let U := S4LocalTwistedCharts.plusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.plusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let column := fun (j : B) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (z : V p) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∃ τ : (p : S4) → V p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (τ p)) ∧
        (∀ x : E4, τ (sphereMap c x) = ∑ j : B, φ x j • column j (sphereMap c x)) ∧
        (∀ x : E4, coord (sphereMap c x) (τ (sphereMap c x)) = φ x) ∧
        (∀ (i : Fin 4) (x : E4),
          coord (sphereMap c x) (D τ (sphereMap c x) (Y i x)) =
            fderiv ℝ φ x (basis i) + ∑ j : B, φ x j • coeff i j x) ∧
        (∀ p : S4, p ∉ sphereMap c '' tsupport φ → τ p = 0 ∧ D τ p = 0) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro hA hComplex hMetric a b c
  dsimp only
  intro φ hφ hCompact hSupport
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let U := S4LocalTwistedCharts.plusBase E a b
  let column (j : Column) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
  have hFrame := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
  have hChart := S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
    E A hA hComplex hMetric a b c
  refine smooth_compact_chart_jet D U column c φ hCompact hSupport
    (fun p hp => (hFrame.2 p hp).1) ?_
    (S4TwistedChartCompactTests.twistedPlus_global_compact_chart_test
      E a b c φ hφ hCompact hSupport)
  intro τ hτ i x hx
  exact (hChart.2.2 τ hτ.contMDiffOn).2 i x hx


run_cmd recordBoundary "PLUS_NATIVE_JET_END"

theorem twistedMinus_global_compact_stereographic_jet_extension :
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
    ∀ (a b : S4) (c : Bool),
    let V := TwistedMinus E;
    let U := S4LocalTwistedCharts.minusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.minusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let column := fun (j : B) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (z : V p) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∃ τ : (p : S4) → V p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (τ p)) ∧
        (∀ x : E4, τ (sphereMap c x) = ∑ j : B, φ x j • column j (sphereMap c x)) ∧
        (∀ x : E4, coord (sphereMap c x) (τ (sphereMap c x)) = φ x) ∧
        (∀ (i : Fin 4) (x : E4),
          coord (sphereMap c x) (D τ (sphereMap c x) (Y i x)) =
            fderiv ℝ φ x (basis i) + ∑ j : B, φ x j • coeff i j x) ∧
        (∀ p : S4, p ∉ sphereMap c '' tsupport φ → τ p = 0 ∧ D τ p = 0) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hComplex hMetric a b c
  dsimp only
  intro φ hφ hCompact hSupport
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let U := S4LocalTwistedCharts.minusBase E a b
  let column (j : Column) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
  have hFrame := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
  have hChart := S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
    E A hA hComplex hMetric a b c
  refine smooth_compact_chart_jet D U column c φ hCompact hSupport
    (fun p hp => (hFrame.2 p hp).1) ?_
    (S4TwistedChartCompactTests.twistedMinus_global_compact_chart_test
      E a b c φ hφ hCompact hSupport)
  intro τ hτ i x hx
  exact (hChart.2.2 τ hτ.contMDiffOn).2 i x hx


run_cmd recordBoundary "MINUS_NATIVE_JET_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeCompactStereographicJetExtension
