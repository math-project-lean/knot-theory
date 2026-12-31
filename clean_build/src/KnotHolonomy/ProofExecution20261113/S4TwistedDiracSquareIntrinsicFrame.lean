import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareProjectedCurvature
import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedHessianTrace
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCurvatureTensor
import KnotHolonomy.ProofExecution20261113.S4ProjectedGaugeCliffordFrame

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareIntrinsicFrame

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B204:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5d79fd09b84d_B204_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B204" then
    IO.FS.withFile "B204_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def projectedDirection (i : Fin 5) (q : S4) : TangentSpace (𝓡 4) q :=
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))

private theorem projectedDirection_differentiableAt (i : Fin 5) (p : S4) :
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, projectedDirection i q⟩ : TangentBundle (𝓡 4) S4)) p :=
  (S4TwistedDiracSmooth.projected_constant_field_smooth
    (EuclideanSpace.single i (1 : ℝ))).contMDiffAt.mdifferentiableAt (by simp)

run_cmd recordBoundary "PLUS_BEGIN"

theorem twistedDiracSquarePlus_intrinsic_frame :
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
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
  ∀ (σ : (q : S4) → TwistedPlus E q)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0),
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let L := S4NativeProjectedConnection.projectedConnection;
  let Ψ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
    D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p));
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let γ := fun (X : (q : S4) → TangentSpace (𝓡 4) q)
    (q : S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
  let Φ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
      (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
    γ X p * γ Y p - γ Y p * γ X p;
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
  let embed : TwistedPlus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ;
  ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p,
    (∀ (v z : TangentSpace (𝓡 4) p),
      H v z = Ψ (FiberBundle.extend S4StereographicMetric.E4 v) (FiberBundle.extend S4StereographicMetric.E4 z)) ∧
    (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
      H (X p) (Y p) = Ψ X Y) ∧
    ∃ F : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
    (∀ v w : TangentSpace (𝓡 4) p,
      F v w = Φ (FiberBundle.extend S4StereographicMetric.E4 v)
                (FiberBundle.extend S4StereographicMetric.E4 w)) ∧
    (∀ v : TangentSpace (𝓡 4) p, F v v = 0) ∧
    (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
      F (X p) (Y p) = Φ X Y) ∧
    (∀ (X Y : S4NativeGlobalCurvature.SmoothField)
      (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
      let bracket := _root_.VectorField.mlieBracket (𝓡 4)
        (fun q : S4 => X q) (fun q : S4 => Y q) p;
      chart.continuousLinearMapAt ℂ p
        (A (fun q => A σ q (Y q)) p (X p) -
          A (fun q => A σ q (X q)) p (Y p) - A σ p bracket) =
        S4NativeSpinBundles.matrixActionComplex (F (X p) (Y p))
          (chart.continuousLinearMapAt ℂ p (σ p))) ∧
    (let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model;
     let C : TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → W →ₗ[ℂ] W :=
       fun v w => TensorProduct.map
         (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
         (S4NativeSpinBundles.matrixActionComplex (F v w)).toLinearMap;
     embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
       -(embed (∑ j : Fin 4, H (b j) (b j))) + (3 : ℂ) • embed (σ p) +
       (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) (embed (σ p))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC σ hσ a p hp b hb
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let L := S4NativeProjectedConnection.projectedConnection
  let Ψ (X Y : (q : S4) → TangentSpace (𝓡 4) q) :=
    D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p))
  let γ (X : (q : S4) → TangentSpace (𝓡 4) q) (q : S4) :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q)
  let Φ (X Y : (q : S4) → TangentSpace (𝓡 4) q) :=
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
        (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
      γ X p * γ Y p - γ Y p * γ X p
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model
  let embed : TwistedPlus E p →ₗ[ℂ] W :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ
  obtain ⟨H, hHVal, hHLocal, hHTrace⟩ :=
    S4TwistedProjectedHessianTrace.twistedPlusHessian_tensor_and_trace E A hA hC σ hσ p
  obtain ⟨F, hFVal, hFAlt, hFLocal, hFAction⟩ :=
    S4FundamentalGaugeCurvatureTensor.fundamental_gauge_curvature_tensor_and_action E A hA hC a p hp
  refine ⟨H, hHVal, hHLocal, F, hFVal, hFAlt, hFLocal, hFAction, ?_⟩
  let C : TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → W →ₗ[ℂ] W :=
    fun v w => TensorProduct.map
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
      (S4NativeSpinBundles.matrixActionComplex (F v w)).toLinearMap
  let X := projectedDirection
  let c (i : Fin 5) := S4NativeClifford.nativeClifford p (X i p)
  let z := embed (σ p)
  have hTrace : (∑ i : Fin 5, Ψ (X i) (X i)) = ∑ j : Fin 4, H (b j) (b j) :=
    hHTrace b hb
  have hEach (i j : Fin 5) :
      TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
        (S4NativeSpinBundles.matrixActionComplex (Φ (X i) (X j))).toLinearMap z =
      C (X i p) (X j p) z := by
    have hCurvatureAt : F (X i p) (X j p) = Φ (X i) (X j) :=
      hFLocal (X i) (X j) (projectedDirection_differentiableAt i p)
        (projectedDirection_differentiableAt j p)
    rw [← hCurvatureAt]
  have hGaugeMap : (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, C (X i p) (X j p)) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0 :=
    S4ProjectedGaugeCliffordFrame.projected_gauge_clifford_eq_orthonormal_upper_triangle p F hFAlt b hb
  have hGauge : (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, C (X i p) (X j p) z) =
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) z := by
    simpa only [LinearMap.smul_apply, LinearMap.sum_apply] using
      congrArg (fun T : W →ₗ[ℂ] W => T z) hGaugeMap
  have hProjected :
      embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
      -(embed (∑ i : Fin 5, Ψ (X i) (X i))) + (3 : ℂ) • z +
      (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
        TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
          (S4NativeSpinBundles.matrixActionComplex (Φ (X i) (X j))).toLinearMap z :=
    S4TwistedDiracSquareProjectedCurvature.twistedDiracSquarePlus_projected_gauge_curvature
      E A hA hC σ hσ a p hp
  change embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
      -(embed (∑ j : Fin 4, H (b j) (b j))) + (3 : ℂ) • z +
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) z
  rw [hProjected, hTrace]
  simp only [hEach, hGauge]

run_cmd recordBoundary "PLUS_END"

run_cmd recordBoundary "MINUS_BEGIN"

theorem twistedDiracSquareMinus_intrinsic_frame :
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
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
  ∀ (σ : (q : S4) → TwistedMinus E q)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)))
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0),
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let L := S4NativeProjectedConnection.projectedConnection;
  let Ψ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
    D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p));
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let γ := fun (X : (q : S4) → TangentSpace (𝓡 4) q)
    (q : S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
  let Φ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
      (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
    γ X p * γ Y p - γ Y p * γ X p;
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
  let embed : TwistedMinus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ;
  ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p,
    (∀ (v z : TangentSpace (𝓡 4) p),
      H v z = Ψ (FiberBundle.extend S4StereographicMetric.E4 v) (FiberBundle.extend S4StereographicMetric.E4 z)) ∧
    (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
      H (X p) (Y p) = Ψ X Y) ∧
    ∃ F : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
    (∀ v w : TangentSpace (𝓡 4) p,
      F v w = Φ (FiberBundle.extend S4StereographicMetric.E4 v)
                (FiberBundle.extend S4StereographicMetric.E4 w)) ∧
    (∀ v : TangentSpace (𝓡 4) p, F v v = 0) ∧
    (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
      F (X p) (Y p) = Φ X Y) ∧
    (∀ (X Y : S4NativeGlobalCurvature.SmoothField)
      (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
      let bracket := _root_.VectorField.mlieBracket (𝓡 4)
        (fun q : S4 => X q) (fun q : S4 => Y q) p;
      chart.continuousLinearMapAt ℂ p
        (A (fun q => A σ q (Y q)) p (X p) -
          A (fun q => A σ q (X q)) p (Y p) - A σ p bracket) =
        S4NativeSpinBundles.matrixActionComplex (F (X p) (Y p))
          (chart.continuousLinearMapAt ℂ p (σ p))) ∧
    (let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model;
     let C : TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → W →ₗ[ℂ] W :=
       fun v w => TensorProduct.map
         (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
         (S4NativeSpinBundles.matrixActionComplex (F v w)).toLinearMap;
     embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
       -(embed (∑ j : Fin 4, H (b j) (b j))) + (3 : ℂ) • embed (σ p) +
       (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) (embed (σ p))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC σ hσ a p hp b hb
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let L := S4NativeProjectedConnection.projectedConnection
  let Ψ (X Y : (q : S4) → TangentSpace (𝓡 4) q) :=
    D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p))
  let γ (X : (q : S4) → TangentSpace (𝓡 4) q) (q : S4) :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q)
  let Φ (X Y : (q : S4) → TangentSpace (𝓡 4) q) :=
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
        (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
      γ X p * γ Y p - γ Y p * γ X p
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model
  let embed : TwistedMinus E p →ₗ[ℂ] W :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ
  obtain ⟨H, hHVal, hHLocal, hHTrace⟩ :=
    S4TwistedProjectedHessianTrace.twistedMinusHessian_tensor_and_trace E A hA hC σ hσ p
  obtain ⟨F, hFVal, hFAlt, hFLocal, hFAction⟩ :=
    S4FundamentalGaugeCurvatureTensor.fundamental_gauge_curvature_tensor_and_action E A hA hC a p hp
  refine ⟨H, hHVal, hHLocal, F, hFVal, hFAlt, hFLocal, hFAction, ?_⟩
  let C : TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → W →ₗ[ℂ] W :=
    fun v w => TensorProduct.map
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
      (S4NativeSpinBundles.matrixActionComplex (F v w)).toLinearMap
  let X := projectedDirection
  let c (i : Fin 5) := S4NativeClifford.nativeClifford p (X i p)
  let z := embed (σ p)
  have hTrace : (∑ i : Fin 5, Ψ (X i) (X i)) = ∑ j : Fin 4, H (b j) (b j) :=
    hHTrace b hb
  have hEach (i j : Fin 5) :
      TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
        (S4NativeSpinBundles.matrixActionComplex (Φ (X i) (X j))).toLinearMap z =
      C (X i p) (X j p) z := by
    have hCurvatureAt : F (X i p) (X j p) = Φ (X i) (X j) :=
      hFLocal (X i) (X j) (projectedDirection_differentiableAt i p)
        (projectedDirection_differentiableAt j p)
    rw [← hCurvatureAt]
  have hGaugeMap : (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, C (X i p) (X j p)) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0 :=
    S4ProjectedGaugeCliffordFrame.projected_gauge_clifford_eq_orthonormal_upper_triangle p F hFAlt b hb
  have hGauge : (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, C (X i p) (X j p) z) =
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) z := by
    simpa only [LinearMap.smul_apply, LinearMap.sum_apply] using
      congrArg (fun T : W →ₗ[ℂ] W => T z) hGaugeMap
  have hProjected :
      embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
      -(embed (∑ i : Fin 5, Ψ (X i) (X i))) + (3 : ℂ) • z +
      (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
        TensorProduct.map (Matrix.toEuclideanLin (c i * c j))
          (S4NativeSpinBundles.matrixActionComplex (Φ (X i) (X j))).toLinearMap z :=
    S4TwistedDiracSquareProjectedCurvature.twistedDiracSquareMinus_projected_gauge_curvature
      E A hA hC σ hσ a p hp
  change embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
      -(embed (∑ j : Fin 4, H (b j) (b j))) + (3 : ℂ) • z +
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0) z
  rw [hProjected, hTrace]
  simp only [hEach, hGauge]

run_cmd recordBoundary "MINUS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareIntrinsicFrame
