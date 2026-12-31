import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedHessianTrace
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareIntrinsicFrame
import KnotHolonomy.ProofExecution20261113.S4GaugeCliffordPositiveASDSelector
import KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
import KnotHolonomy.ProofExecution20261113.S4NativeRoundHodgeTwo
import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import Mathlib.LinearAlgebra.Basis.VectorSpace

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

namespace KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD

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
  let message := s!"B211:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3c168f525988_B211_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B211" then
    IO.FS.withFile "B211_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

def nativeRoundGaugeSelfDualAt :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a p : S4StereographicMetric.S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  (⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  fun E A hA hC a p hp =>
    let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (1 / 2 : ℝ) • (F + F.comp (S4NativeRoundHodgeTwo.roundHodgeTwo p).toLinearMap)

theorem nativeRoundGaugeSelfDualAt_exact :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a p : S4StereographicMetric.S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp;
  nativeRoundGaugeSelfDualAt E A hA hC a p hp =
    (1 / 2 : ℝ) • (F + F.comp (S4NativeRoundHodgeTwo.roundHodgeTwo p).toLinearMap) := by
  intro E A hA hC a p hp
  rfl

run_cmd recordBoundary "ACTUAL_SELF_DUAL_DATA_END"

theorem twistedDiracSquarePlus_eq_neg_trace_add_three_of_roundASD :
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
    (hsd : nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0),
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let L := S4NativeProjectedConnection.projectedConnection;
  let Ψ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
    D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p));
  ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p,
    (∀ (v z : TangentSpace (𝓡 4) p),
      H v z = Ψ (FiberBundle.extend S4StereographicMetric.E4 v) (FiberBundle.extend S4StereographicMetric.E4 z)) ∧
    (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
      H (X p) (Y p) = Ψ X Y) ∧
    (∀ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
      (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
      S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p =
        -(∑ i : Fin 4, H (b i) (b i)) + (3 : ℂ) • σ p) := by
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
  intro hA hC σ hσ a p hp hsd
  obtain ⟨b₀, hOrientation, hb₀⟩ :=
    S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  obtain ⟨H₀, hH₀Value, _, F₀, hF₀Value, hF₀Diagonal, _, _, hSquare⟩ :=
    S4TwistedDiracSquareIntrinsicFrame.twistedDiracSquarePlus_intrinsic_frame E A hA hC σ hσ a p hp b₀ hb₀
  obtain ⟨H, hHValue, hHLocal, hTrace⟩ :=
    S4TwistedProjectedHessianTrace.twistedPlusHessian_tensor_and_trace E A hA hC σ hσ p

  let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
  let star := S4NativeRoundHodgeTwo.roundHodgeTwo p
  have hCompare (v w : TangentSpace (𝓡 4) p) :
      F (exteriorPower.ιMulti ℝ 2 ![v, w]) = F₀ v w :=
    ((S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact E A hA hC a p hp).1 v w).trans
      (hF₀Value v w).symm
  have hSelfDual (x : ⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) :
      F x + F (star x) = 0 := by
    have hScaled : (1 / 2 : ℝ) • (F x + F (star x)) = 0 :=
      LinearMap.congr_fun hsd x
    have hDouble := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (2 : ℝ) • M) hScaled
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, smul_zero] using hDouble
  have hComplement (i j k l : Fin 4)
      (hc : star (exteriorPower.ιMulti ℝ 2 ![b₀ i, b₀ j]) =
        exteriorPower.ιMulti ℝ 2 ![b₀ k, b₀ l]) :
      F₀ (b₀ i) (b₀ j) + F₀ (b₀ k) (b₀ l) = 0 := by
    simpa only [hc, hCompare] using hSelfDual (exteriorPower.ιMulti ℝ 2 ![b₀ i, b₀ j])
  have hStar := (S4NativeRoundHodgeTwo.roundHodgeTwo_exact p).2 b₀ hOrientation hb₀
  have h01 : F₀ (b₀ 0) (b₀ 1) + F₀ (b₀ 2) (b₀ 3) = 0 :=
    hComplement 0 1 2 3 (hStar (0 : Fin 6))
  have h31 : F₀ (b₀ 3) (b₀ 1) = -F₀ (b₀ 1) (b₀ 3) := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [map_add, ContinuousLinearMap.add_apply, hF₀Diagonal, zero_add, add_zero] using
      hF₀Diagonal (b₀ 3 + b₀ 1)
  have h02 : F₀ (b₀ 0) (b₀ 2) - F₀ (b₀ 1) (b₀ 3) = 0 := by
    simpa only [h31, ← sub_eq_add_neg] using hComplement 0 2 3 1 (hStar (1 : Fin 6))
  have h03 : F₀ (b₀ 0) (b₀ 3) + F₀ (b₀ 1) (b₀ 2) = 0 :=
    hComplement 0 3 1 2 (hStar (2 : Fin 6))

  let P := S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)
  let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  let φ := (chart.continuousLinearMapAt ℂ p).toLinearMap
  let embed : TwistedPlus E p →ₗ[ℂ] W := TensorProduct.map P.subtype φ
  let J : (P ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] W :=
    TensorProduct.map P.subtype LinearMap.id
  let G : TwistedPlus E p →ₗ[ℂ] (P ⊗[ℂ] ASDSectors.SU2Model) :=
    TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) φ
  have hFactor : J.comp G = embed := by
    simpa only [LinearMap.comp_id, LinearMap.id_comp] using
      (TensorProduct.map_comp P.subtype (LinearMap.id : ASDSectors.SU2Model →ₗ[ℂ] ASDSectors.SU2Model)
        (LinearMap.id : P →ₗ[ℂ] P) φ).symm
  have hFactorAt : J (G (σ p)) = embed (σ p) := LinearMap.congr_fun hFactor (σ p)
  let C (v w : TangentSpace (𝓡 4) p) : W →ₗ[ℂ] W :=
    TensorProduct.map
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
      (S4NativeSpinBundles.matrixActionComplex (F₀ v w)).toLinearMap
  have hGauge :
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b₀ i) (b₀ j) else 0) (embed (σ p)) = 0 := by
    rw [← hFactorAt]
    exact S4GaugeCliffordPositiveASDSelector.positive_ASD_tensor_contraction_eq_zero
      p b₀ hOrientation hb₀ (fun i j => F₀ (b₀ i) (b₀ j)) h01 h02 h03 (G (σ p))

  let g : E.Fiber p ≃L[ℂ] ASDSectors.SU2Model := chart.continuousLinearEquivAt ℂ p hp
  let ψ : ASDSectors.SU2Model →ₗ[ℂ] E.Fiber p := g.symm.toLinearEquiv.toLinearMap
  have hg : g.toLinearEquiv.toLinearMap = φ := by
    change (g : E.Fiber p →L[ℂ] ASDSectors.SU2Model).toLinearMap =
      (chart.continuousLinearMapAt ℂ p).toLinearMap
    rw [chart.coe_continuousLinearEquivAt_eq' (R := ℂ) hp]
  have hGaugeLeft : ψ.comp φ = LinearMap.id := by
    rw [← hg]
    ext x
    exact g.symm_apply_apply x
  obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  let project : W →ₗ[ℂ] TwistedPlus E p := TensorProduct.map r ψ
  have hLeft : project.comp embed = LinearMap.id := by
    change (TensorProduct.map r ψ).comp (TensorProduct.map P.subtype φ) = LinearMap.id
    rw [← TensorProduct.map_comp, hr, hGaugeLeft, TensorProduct.map_id]
  have hInjective : Function.Injective embed := by
    have hInverse : Function.LeftInverse project embed := fun v => LinearMap.congr_fun hLeft v
    exact hInverse.injective

  have hSquare₀ :
      embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
        -(embed (∑ i : Fin 4, H₀ (b₀ i) (b₀ i))) + (3 : ℂ) • embed (σ p) +
        (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b₀ i) (b₀ j) else 0) (embed (σ p)) :=
    hSquare
  rw [hGauge, add_zero] at hSquare₀
  have hSameHessian (v w : TangentSpace (𝓡 4) p) : H₀ v w = H v w :=
    (hH₀Value v w).trans (hHValue v w).symm
  refine ⟨H, hHValue, hHLocal, ?_⟩
  intro b hb
  have hSameTrace : (∑ i : Fin 4, H₀ (b₀ i) (b₀ i)) = ∑ i : Fin 4, H (b i) (b i) := by
    simp only [hSameHessian]
    exact (hTrace b₀ hb₀).symm.trans (hTrace b hb)
  apply hInjective
  rw [map_add, map_neg, map_smul, hSquare₀, hSameTrace]

run_cmd recordBoundary "POSITIVE_DIRAC_SQUARE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
