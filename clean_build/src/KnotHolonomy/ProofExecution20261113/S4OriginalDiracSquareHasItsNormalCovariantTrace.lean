import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareProjectedCurvature
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import KnotHolonomy.ProofExecution20261113.S4ActualCovariantHessianTensor
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.S4OriginalDiracSquareHasItsNormalCovariantTrace

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B705:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev NativeField := S4NativeProjectedConnection.NativeVectorField

set_option linter.style.haveILetI false in
private theorem normedRealContinuousSMul (P : Type u) [NormedAddCommGroup P]
    [NormedSpace ℝ P] : ContinuousSMul ℝ P := by
  letI : IsBoundedSMul ℝ P := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := P)
  exact IsBoundedSMul.continuousSMul

private def curriedLinear {M P : Type*}
    [AddCommGroup M] [TopologicalSpace M] [Module ℝ M]
    [AddCommGroup P] [TopologicalSpace P] [Module ℝ P]
    [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    (H : M →L[ℝ] M →L[ℝ] P) :
    M →ₗ[ℝ] M →ₗ[ℝ] P :=
  LinearMap.mk₂ ℝ (fun v w => H v w)
    (fun v v' w => congrArg (fun L : M →L[ℝ] P => L w) (H.map_add v v'))
    (fun c v w => congrArg (fun L : M →L[ℝ] P => L w) (H.map_smul c v))
    (fun v w w' => (H v).map_add w w')
    (fun c v w => (H v).map_smul c w)

private theorem normal_hessian
    (Model : Type v) [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    (Fiber : Sphere → Type u) [TopologicalSpace (Bundle.TotalSpace Model Fiber)]
    [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℝ (Fiber x)]
    [∀ x, TopologicalSpace (Fiber x)] [∀ x, IsTopologicalAddGroup (Fiber x)]
    [∀ x, ContinuousSMul ℝ (Fiber x)] [FiberBundle Model Fiber] [VectorBundle ℝ Model Fiber]
    (D : CovariantDerivative (𝓡 4) Model Fiber)
    (hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞)
    (σ : (x : Sphere) → Fiber x)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun q : Sphere => Bundle.TotalSpace.mk' Model q (σ q)))
    (center : Sphere)
    (e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (center : E5))ᗮ)
    (N : E4 → Sphere)
    (hN : ∀ z : E4, (N z : E5) =
      Real.cos ‖z‖ • (center : E5) +
        Real.sinc ‖z‖ • ((e z : (ℝ ∙ (center : E5))ᗮ) : E5))
    (r : ℝ) (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (x : E4) (hx : x ∈ Metric.ball (0 : E4) r) :
    let B := Metric.ball (0 : E4) r;
    let p := N x;
    let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let DN := fun z : E4 => fderiv ℝ (fun y : E4 => (N y : E5)) z;
    let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (DN z (b i)) (DN z (b j));
    let gi := fun (i j : Fin 4) (z : E4) =>
      (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G z)) i j;
    let col := fun (i : Fin 4) (z : E4) =>
      S4NativeProjectedConnection.tangentProjection (N z) (DN z (b i));
    let d := fun (i : Fin 4) (f : E4 → ℝ) (z : E4) => fderiv ℝ f z (b i);
    let Γ := fun (k i j : Fin 4) (z : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
      gi k l z * (d i (fun y => G y j l) z + d j (fun y => G y i l) z - d l (fun y => G y i j) z);
    let X := fun (i : Fin 5) (q : Sphere) =>
      S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
    ∃ T : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] Fiber p,
      (∀ (i j : Fin 4) (U W : NativeField),
        S4NativeProjectedConnection.FieldMDiffAt U p →
        S4NativeProjectedConnection.FieldMDiffAt W p →
        MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (S4NativeProjectedConnection.ambientField W) p →
        U p = col i x → (∀ z ∈ B, W (N z) = col j z) →
        T (col i x) (col j x) = D (fun q => D σ q (W q)) p (col i x) -
          ∑ k : Fin 4, Γ k i j x • D σ p (col k x)) ∧
      (∑ i : Fin 5, (D (fun q => D σ q (X i q)) p (X i p) -
        D σ p (S4NativeProjectedConnection.projectedConnection (X i) p (X i p)))) =
        ∑ i : Fin 4, ∑ j : Fin 4, gi i j x • T (col i x) (col j x) := by
  intro B p b DN G gi col d Γ X
  obtain ⟨H, hEval, _⟩ :=
    S4ActualCovariantHessianTensor.the_same_covariant_hessian_is_a_native_bilinear_tensor_with_its_curvature_skew_part
      Model Fiber D hD σ hσ p
  let T : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] Fiber p :=
    curriedLinear H
  have hGeom :=
    S4SameNormalProjectedConnectionTrace.the_actual_normal_chart_has_the_same_projected_levi_civita_connection_and_trace
      center e N hN r hr hrπ
  refine ⟨T, ?_, ?_⟩
  · intro i j U W hU hW hAmbient hUi hWj
    have hCorrection :
        S4NativeProjectedConnection.projectedConnection W p (col i x) =
          ∑ k : Fin 4, Γ k i j x • col k x :=
      hGeom.2.2.2.2.1 x hx i j W hAmbient hWj
    have hWjx : W p = col j x := hWj x hx
    have hv := hEval U W hU hW
    change H (U p) (W p) = D (fun q => D σ q (W q)) p (U p) -
      D σ p (S4NativeProjectedConnection.projectedConnection W p (U p)) at hv
    rw [hUi, hWjx, hCorrection] at hv
    change H (col i x) (col j x) = _
    simpa only [map_sum, map_smul] using hv
  · have hX (i : Fin 5) : S4NativeProjectedConnection.FieldMDiffAt (X i) p :=
      (S4TwistedDiracSmooth.projected_constant_field_smooth
        (EuclideanSpace.single i (1 : ℝ))).mdifferentiableAt (by simp)
    have hDiagonal (i : Fin 5) : T (X i p) (X i p) =
        D (fun q => D σ q (X i q)) p (X i p) -
          D σ p (S4NativeProjectedConnection.projectedConnection (X i) p (X i p)) :=
      hEval (X i) (X i) (hX i) (hX i)
    calc
      _ = ∑ i : Fin 5, T (X i p) (X i p) :=
        Finset.sum_congr rfl (fun i _ => (hDiagonal i).symm)
      _ = _ := hGeom.2.2.2.2.2 x hx (Fiber p) T

run_cmd recordBoundary "SAME_NORMAL_COORDINATE_EVALUATION_AND_TRACE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem original_dirac_square_plus_has_its_normal_covariant_trace :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (t : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4StereographicMetric.S4) → TwistedPlus E q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
  (a center : S4StereographicMetric.S4),
let V := (ℝ ∙ (center : E5))ᗮ;
∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4StereographicMetric.S4),
  (∀ z : E4, (N z : E5) =
    Real.cos ‖z‖ • (center : E5) + Real.sinc ‖z‖ • ((e z : V) : E5)) →
∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
let B := Metric.ball (0 : E4) r;
∀ (x : E4), x ∈ B →
let p := N x;
p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet →
let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let DN := fun z : E4 => fderiv ℝ (fun y : E4 => (N y : E5)) z;
let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (DN z (b i)) (DN z (b j));
let gi := fun (i j : Fin 4) (z : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G z)) i j;
let col := fun (i : Fin 4) (z : E4) => S4NativeProjectedConnection.tangentProjection (N z) (DN z (b i));
let d := fun (i : Fin 4) (f : E4 → ℝ) (z : E4) => fderiv ℝ f z (b i);
let Γ := fun (k i j : Fin 4) (z : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
  gi k l z * (d i (fun y => G y j l) z + d j (fun y => G y i l) z - d l (fun y => G y i j) z);
let X := fun (i : Fin 5) (q : S4StereographicMetric.S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedPlus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ;
let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (X i p);
let γ := fun (i : Fin 5) (q : S4StereographicMetric.S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q);
let F := fun i j : Fin 5 =>
  (mvfderiv (𝓡 4) (γ j) p (X i p)) - (mvfderiv (𝓡 4) (γ i) p (X j p)) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p) +
  γ i p * γ j p - γ j p * γ i p;
∃ T : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] TwistedPlus E p,
  (∀ (i j : Fin 4) (U W : S4NativeProjectedConnection.NativeVectorField),
    S4NativeProjectedConnection.FieldMDiffAt U p → S4NativeProjectedConnection.FieldMDiffAt W p →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (S4NativeProjectedConnection.ambientField W) p →
    U p = col i x → (∀ z ∈ B, W (N z) = col j z) →
    T (col i x) (col j x) = D (fun q => D σ q (W q)) p (col i x) -
      ∑ k : Fin 4, Γ k i j x • D σ p (col k x)) ∧
  embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
  -(embed (∑ i : Fin 4, ∑ j : Fin 4, gi i j x • T (col i x) (col j x))) + (3 : ℂ) • embed (σ p) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
      (S4NativeSpinBundles.matrixActionComplex (F i j)).toLinearMap (embed (σ p)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ a center V e N hN r hr hrπ B x hx p hp b DN G gi col d Γ X D φ embed c γ F
  letI (q : Sphere) : ContinuousSMul ℝ (TwistedPlus E q) :=
    normedRealContinuousSMul (TwistedPlus E q)
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    S4TwistedCovariantDerivativeRegularity.tensor_connection_covariant_smooth.1 E A hA hC
  obtain ⟨T, hCoord, hTrace⟩ :=
    normal_hessian TensorModel (TwistedPlus E) D hD σ hσ center e N hN r hr hrπ x hx
  refine ⟨T, hCoord, ?_⟩
  rw [← hTrace]
  exact S4TwistedDiracSquareProjectedCurvature.twistedDiracSquarePlus_projected_gauge_curvature
    E A hA hC σ hσ a p hp

run_cmd recordBoundary "PLUS_ACTUAL_DIRAC_SQUARE_NORMAL_TRACE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem original_dirac_square_minus_has_its_normal_covariant_trace :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (t : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4StereographicMetric.S4) → TwistedMinus E q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
  (a center : S4StereographicMetric.S4),
let V := (ℝ ∙ (center : E5))ᗮ;
∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4StereographicMetric.S4),
  (∀ z : E4, (N z : E5) =
    Real.cos ‖z‖ • (center : E5) + Real.sinc ‖z‖ • ((e z : V) : E5)) →
∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
let B := Metric.ball (0 : E4) r;
∀ (x : E4), x ∈ B →
let p := N x;
p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet →
let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let DN := fun z : E4 => fderiv ℝ (fun y : E4 => (N y : E5)) z;
let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (DN z (b i)) (DN z (b j));
let gi := fun (i j : Fin 4) (z : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G z)) i j;
let col := fun (i : Fin 4) (z : E4) => S4NativeProjectedConnection.tangentProjection (N z) (DN z (b i));
let d := fun (i : Fin 4) (f : E4 → ℝ) (z : E4) => fderiv ℝ f z (b i);
let Γ := fun (k i j : Fin 4) (z : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
  gi k l z * (d i (fun y => G y j l) z + d j (fun y => G y i l) z - d l (fun y => G y i j) z);
let X := fun (i : Fin 5) (q : S4StereographicMetric.S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedMinus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ;
let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (X i p);
let γ := fun (i : Fin 5) (q : S4StereographicMetric.S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q);
let F := fun i j : Fin 5 =>
  (mvfderiv (𝓡 4) (γ j) p (X i p)) - (mvfderiv (𝓡 4) (γ i) p (X j p)) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p) +
  γ i p * γ j p - γ j p * γ i p;
∃ T : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] TwistedMinus E p,
  (∀ (i j : Fin 4) (U W : S4NativeProjectedConnection.NativeVectorField),
    S4NativeProjectedConnection.FieldMDiffAt U p → S4NativeProjectedConnection.FieldMDiffAt W p →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (S4NativeProjectedConnection.ambientField W) p →
    U p = col i x → (∀ z ∈ B, W (N z) = col j z) →
    T (col i x) (col j x) = D (fun q => D σ q (W q)) p (col i x) -
      ∑ k : Fin 4, Γ k i j x • D σ p (col k x)) ∧
  embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
  -(embed (∑ i : Fin 4, ∑ j : Fin 4, gi i j x • T (col i x) (col j x))) + (3 : ℂ) • embed (σ p) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
      (S4NativeSpinBundles.matrixActionComplex (F i j)).toLinearMap (embed (σ p)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ a center V e N hN r hr hrπ B x hx p hp b DN G gi col d Γ X D φ embed c γ F
  letI (q : Sphere) : ContinuousSMul ℝ (TwistedMinus E q) :=
    normedRealContinuousSMul (TwistedMinus E q)
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    S4TwistedCovariantDerivativeRegularity.tensor_connection_covariant_smooth.2 E A hA hC
  obtain ⟨T, hCoord, hTrace⟩ :=
    normal_hessian TensorModel (TwistedMinus E) D hD σ hσ center e N hN r hr hrπ x hx
  refine ⟨T, hCoord, ?_⟩
  rw [← hTrace]
  exact S4TwistedDiracSquareProjectedCurvature.twistedDiracSquareMinus_projected_gauge_curvature
    E A hA hC σ hσ a p hp

run_cmd recordBoundary "MINUS_ACTUAL_DIRAC_SQUARE_NORMAL_TRACE"

end KnotHolonomy.ProofExecution20261113.S4OriginalDiracSquareHasItsNormalCovariantTrace
