import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle
universe u
local instance : InnerProductSpace ℂ H4 := PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
attribute [local instance] S4TwistedClifford.importSafePlusNormedSpaceReal
  S4TwistedClifford.importSafeMinusNormedSpaceReal
  S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
run_cmd do let e ← IO.getStderr; e.putStrLn "B159:SOURCE_BEGIN:NOT_PASS"; e.flush

private def spinGammaPlus (a p : S4) (v : TangentSpace (𝓡 4) p) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((plusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionPlus
      (fun q : S4 => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i

private def spinGammaMinus (a p : S4) (v : TangentSpace (𝓡 4) p) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((minusChart a).continuousLinearMapAt ℂ p
    (S4NativeSpinCovariantDerivative.spinConnectionMinus
      (fun q : S4 => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i

private def tensorGammaPlus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v : TangentSpace (𝓡 4) p) : TensorModel →L[ℂ] TensorModel :=
  TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (spinGammaPlus a p v))
      (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
    TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
      (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v))

private def tensorGammaMinus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v : TangentSpace (𝓡 4) p) : TensorModel →L[ℂ] TensorModel :=
  TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (spinGammaMinus a p v))
      (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
    TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
      (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v))

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:GAMMA_DRAFT:NOT_PASS"; e.flush

private theorem spinGammaPlus_add (a p : S4) (v w : TangentSpace (𝓡 4) p) :
    spinGammaPlus a p (v + w) = spinGammaPlus a p v + spinGammaPlus a p w := by
  ext i j
  simp [spinGammaPlus, map_add]

private theorem spinGammaMinus_add (a p : S4) (v w : TangentSpace (𝓡 4) p) :
    spinGammaMinus a p (v + w) = spinGammaMinus a p v + spinGammaMinus a p w := by
  ext i j
  simp [spinGammaMinus, map_add]

private theorem spinGammaPlus_smul (a p : S4) (r : ℝ) (v : TangentSpace (𝓡 4) p) :
    spinGammaPlus a p (r • v) = r • spinGammaPlus a p v := by
  ext i j
  simp [spinGammaPlus, map_smul]

private theorem spinGammaMinus_smul (a p : S4) (r : ℝ) (v : TangentSpace (𝓡 4) p) :
    spinGammaMinus a p (r • v) = r • spinGammaMinus a p v := by
  ext i j
  simp [spinGammaMinus, map_smul]

private theorem fundamentalGamma_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (b p : S4)
    (v w : TangentSpace (𝓡 4) p) :
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b p (v + w) =
      S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v +
      S4FundamentalConnectionCoordinates.fundamentalGamma E A b p w := by
  ext i j
  simp [S4FundamentalConnectionCoordinates.fundamentalGamma, map_add]

private theorem fundamentalGamma_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (b p : S4)
    (r : ℝ) (v : TangentSpace (𝓡 4) p) :
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b p (r • v) =
      r • S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v := by
  ext i j
  simp [S4FundamentalConnectionCoordinates.fundamentalGamma, map_smul]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:GAMMA_LINEAR_DRAFT:NOT_PASS"; e.flush

private theorem mvfderiv_complex_smul (f : S4 → ℂ) (ψ : S4 → TensorModel) (p : S4)
    (v : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel) ψ p) :
    mvfderiv (𝓡 4) (fun q => f q • ψ q) p v =
      f p • mvfderiv (𝓡 4) ψ p v + (mvfderiv (𝓡 4) f p v) • ψ p := by
  let df : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] TensorModel :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, TensorModel) ψ p
  have hF := hf.hasMFDerivAt
  have hψF := hψ.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, TensorModel) (fun q => f q • ψ q) p
      ((NormedSpace.fromTangentSpace (f p • ψ p)).symm.toContinuousLinearMap ∘L
        (f p • dψ + df.smulRight (ψ p))) := by
    exact ⟨hF.1.smul hψF.1, by simpa [df, dψ] using! hF.2.smul hψF.2⟩
  have he := congrArg (fun d => NormedSpace.fromTangentSpace (f p • ψ p) (d v)) hp.mfderiv
  simpa [mvfderiv, df, dψ] using he

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:COMPLEX_MVF_DRAFT:NOT_PASS"; e.flush

private theorem tensorGammaPlus_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v w : TangentSpace (𝓡 4) p) :
    tensorGammaPlus E A a b p (v + w) =
      tensorGammaPlus E A a b p v + tensorGammaPlus E A a b p w := by
  simp [tensorGammaPlus, spinGammaPlus_add, fundamentalGamma_add, map_add,
    TensorProduct.mapL_add_left, TensorProduct.mapL_add_right, add_add_add_comm]

private theorem tensorGammaMinus_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v w : TangentSpace (𝓡 4) p) :
    tensorGammaMinus E A a b p (v + w) =
      tensorGammaMinus E A a b p v + tensorGammaMinus E A a b p w := by
  simp [tensorGammaMinus, spinGammaMinus_add, fundamentalGamma_add, map_add,
    TensorProduct.mapL_add_left, TensorProduct.mapL_add_right, add_add_add_comm]

private theorem tensorGammaPlus_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (r : ℝ) (v : TangentSpace (𝓡 4) p) :
    tensorGammaPlus E A a b p (r • v) = r • tensorGammaPlus E A a b p v := by
  simp only [tensorGammaPlus, spinGammaPlus_smul, fundamentalGamma_smul,
    ← algebraMap_smul ℂ r, map_smul, TensorProduct.mapL_smul_left,
    TensorProduct.mapL_smul_right, smul_add]
  ext z
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    algebraMap_smul, smul_add]

private theorem tensorGammaMinus_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (r : ℝ) (v : TangentSpace (𝓡 4) p) :
    tensorGammaMinus E A a b p (r • v) = r • tensorGammaMinus E A a b p v := by
  simp only [tensorGammaMinus, spinGammaMinus_smul, fundamentalGamma_smul,
    ← algebraMap_smul ℂ r, map_smul, TensorProduct.mapL_smul_left,
    TensorProduct.mapL_smul_right, smul_add]
  ext z
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    algebraMap_smul, smul_add]

private def gammaVectorLinearPlus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (σ : (q : S4) → TwistedPlus E q) (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] TensorModel where
  toFun v := tensorGammaPlus E A p p p v
    (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2)
  map_add' v w := by simp [tensorGammaPlus_add]
  map_smul' r v := by simp [tensorGammaPlus_smul]

private def gammaVectorLinearMinus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (σ : (q : S4) → TwistedMinus E q) (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] TensorModel where
  toFun v := tensorGammaMinus E A p p p v
    (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2)
  map_add' v w := by simp [tensorGammaMinus_add]
  map_smul' r v := by simp [tensorGammaMinus_smul]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:VECTOR_LINEAR_DRAFT:NOT_PASS"; e.flush

private def tensorRawPlus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    ((q : S4) → TwistedPlus E q) → (p : S4) → TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p :=
  fun σ p => (((plusEquiv E p p p (plus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (fun q : S4 =>
      ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p +
        (gammaVectorLinearPlus E A σ p).toContinuousLinearMap)

private def tensorRawMinus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    ((q : S4) → TwistedMinus E q) → (p : S4) → TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p :=
  fun σ p => (((minusEquiv E p p p (minus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (fun q : S4 =>
      ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p +
        (gammaVectorLinearMinus E A σ p).toContinuousLinearMap)

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:RAW_CLM_DRAFT:NOT_PASS"; e.flush

private theorem plus_coordinate_mdiff (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedPlus E q) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel)
        (fun q => ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ p hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI : ContMDiffVectorBundle 1 TensorModel (TwistedPlus E) (𝓡 4) :=
    ContMDiffVectorBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : plusPretrivialization E p p ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(p, p), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp : p ∈ e.baseSet := plus_base_cover E p
  have h := (e.mdifferentiableAt_section_iff (𝓡 4) σ hp).mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

private theorem minus_coordinate_mdiff (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedMinus E q) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel)
        (fun q => ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ p hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  letI : ContMDiffVectorBundle 1 TensorModel (TwistedMinus E) (𝓡 4) :=
    ContMDiffVectorBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : minusPretrivialization E p p ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(p, p), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp : p ∈ e.baseSet := minus_base_cover E p
  have h := (e.mdifferentiableAt_section_iff (𝓡 4) σ hp).mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:COORDINATE_MDIFF_DRAFT:NOT_PASS"; e.flush

private theorem plus_coordinate_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (σ τ : (q : S4) → TwistedPlus E q) :
    (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((σ + τ) q))).2) =
    (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) +
    (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (τ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ plusBase E a b <;>
    simp [plusPretrivialization, Bundle.Pretrivialization.toFun', hq, map_add]

private theorem minus_coordinate_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (σ τ : (q : S4) → TwistedMinus E q) :
    (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((σ + τ) q))).2) =
    (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) +
    (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (τ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ minusBase E a b <;>
    simp [minusPretrivialization, Bundle.Pretrivialization.toFun', hq, map_add]

private theorem plus_coordinate_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (f : S4 → ℂ) (σ : (q : S4) → TwistedPlus E q) :
    (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) =
    f • (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ plusBase E a b <;>
    simp [plusPretrivialization, Bundle.Pretrivialization.toFun', hq, map_smul]

private theorem minus_coordinate_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (f : S4 → ℂ) (σ : (q : S4) → TwistedMinus E q) :
    (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) =
    f • (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ minusBase E a b <;>
    simp [minusPretrivialization, Bundle.Pretrivialization.toFun', hq, map_smul]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:COORDINATE_LINEAR_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawPlus_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ τ : (q : S4) → TwistedPlus E q) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
      tensorRawPlus E A (σ + τ) p = tensorRawPlus E A σ p + tensorRawPlus E A τ p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ τ p hσ hτ
  have hσ' := plus_coordinate_mdiff E σ p hσ
  have hτ' := plus_coordinate_mdiff E τ p hτ
  have hd := mvfderiv_add hσ' hτ'
  rw [← plus_coordinate_add E p p σ τ] at hd
  simp only [Pi.add_apply] at hd
  ext v
  simp only [tensorRawPlus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearPlus, Pi.add_apply] 
  rw [show mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q + τ q))).2) p v =
      (mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p v) +
      (mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (τ q))).2) p v) from congrArg (fun d => d v) hd]
  have hc := congrFun (plus_coordinate_add E p p σ τ) p
  simp only [Pi.add_apply] at hc
  simp only [hc, map_add, ContinuousLinearMap.add_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add]
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:PLUS_ADD_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawMinus_add (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ τ : (q : S4) → TwistedMinus E q) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
      tensorRawMinus E A (σ + τ) p = tensorRawMinus E A σ p + tensorRawMinus E A τ p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ τ p hσ hτ
  have hσ' := minus_coordinate_mdiff E σ p hσ
  have hτ' := minus_coordinate_mdiff E τ p hτ
  have hd := mvfderiv_add hσ' hτ'
  rw [← minus_coordinate_add E p p σ τ] at hd
  simp only [Pi.add_apply] at hd
  ext v
  simp only [tensorRawMinus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearMinus, Pi.add_apply] 
  rw [show mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q + τ q))).2) p v =
      (mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p v) +
      (mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (τ q))).2) p v) from congrArg (fun d => d v) hd]
  have hc := congrFun (minus_coordinate_add E p p σ τ) p
  simp only [Pi.add_apply] at hc
  simp only [hc, map_add, ContinuousLinearMap.add_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add]
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:MINUS_ADD_DRAFT:NOT_PASS"; e.flush

private theorem plus_coordinate_real_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (f : S4 → ℝ) (σ : (q : S4) → TwistedPlus E q) :
    (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) =
    f • (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ plusBase E a b
  · change (if h : q ∈ plusBase E a b then plusEquiv E a b q h (f q • σ q) else 0) =
      f q • (if h : q ∈ plusBase E a b then plusEquiv E a b q h (σ q) else 0)
    rw [dif_pos hq, dif_pos hq]
    exact ((plusEquiv E a b q hq).toContinuousLinearMap.restrictScalars ℝ).map_smul (f q) (σ q)
  · simp [plusPretrivialization, Bundle.Pretrivialization.toFun', hq]

private theorem minus_coordinate_real_smul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b : S4) (f : S4 → ℝ) (σ : (q : S4) → TwistedMinus E q) :
    (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) =
    f • (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  funext q
  classical
  by_cases hq : q ∈ minusBase E a b
  · change (if h : q ∈ minusBase E a b then minusEquiv E a b q h (f q • σ q) else 0) =
      f q • (if h : q ∈ minusBase E a b then minusEquiv E a b q h (σ q) else 0)
    rw [dif_pos hq, dif_pos hq]
    exact ((minusEquiv E a b q hq).toContinuousLinearMap.restrictScalars ℝ).map_smul (f q) (σ q)
  · simp [minusPretrivialization, Bundle.Pretrivialization.toFun', hq]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:REAL_COORDINATE_SMUL_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawPlus_leibniz (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedPlus E q) (f : S4 → ℝ) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f p →
      tensorRawPlus E A (f • σ) p = f p • tensorRawPlus E A σ p +
        (mvfderiv (𝓡 4) f p).smulRight (σ p) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ f p hσ hf
  have hσ' := plus_coordinate_mdiff E σ p hσ
  have hd := mvfderiv_smul hf hσ'
  rw [← plus_coordinate_real_smul E p p f σ] at hd
  ext v
  have hc := congrFun (plus_coordinate_real_smul E p p f σ) p
  simp only [tensorRawPlus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearPlus]
  rw [show mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) p v =
      f p • mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p v +
      (mvfderiv (𝓡 4) f p v) • ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel p (σ p))).2 from by
        simpa using congrArg (fun d => d v) hd]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hc, Pi.smul_apply]
  classical
  have hinv : (plusEquiv E p p p (plus_base_cover E p)).symm
      (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := by
    change (plusEquiv E p p p (plus_base_cover E p)).symm
      (if h : p ∈ plusBase E p p then plusEquiv E p p p h (σ p) else 0) = σ p
    rw [dif_pos (plus_base_cover E p), ContinuousLinearEquiv.symm_apply_apply]
  simp only [map_add, map_smul, smul_add]
  have hinv' : (((plusEquiv E p p p (plus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ)
      (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := hinv
  rw [hinv']
  have hg : tensorGammaPlus E A p p p v
      ((f • fun q => ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p) =
      f p • tensorGammaPlus E A p p p v
        (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) := by
    exact ((tensorGammaPlus E A p p p v).restrictScalars ℝ).map_smul _ _
  rw [hg, map_smul]
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:PLUS_LEIBNIZ_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawMinus_leibniz (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedMinus E q) (f : S4 → ℝ) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f p →
      tensorRawMinus E A (f • σ) p = f p • tensorRawMinus E A σ p +
        (mvfderiv (𝓡 4) f p).smulRight (σ p) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ f p hσ hf
  have hσ' := minus_coordinate_mdiff E σ p hσ
  have hd := mvfderiv_smul hf hσ'
  rw [← minus_coordinate_real_smul E p p f σ] at hd
  ext v
  have hc := congrFun (minus_coordinate_real_smul E p p f σ) p
  simp only [tensorRawMinus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearMinus]
  rw [show mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q ((f • σ) q))).2) p v =
      f p • mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p v +
      (mvfderiv (𝓡 4) f p v) • ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel p (σ p))).2 from by
        simpa using congrArg (fun d => d v) hd]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hc, Pi.smul_apply]
  classical
  have hinv : (minusEquiv E p p p (minus_base_cover E p)).symm
      (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := by
    change (minusEquiv E p p p (minus_base_cover E p)).symm
      (if h : p ∈ minusBase E p p then minusEquiv E p p p h (σ p) else 0) = σ p
    rw [dif_pos (minus_base_cover E p), ContinuousLinearEquiv.symm_apply_apply]
  simp only [map_add, map_smul, smul_add]
  have hinv' : (((minusEquiv E p p p (minus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ)
      (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := hinv
  rw [hinv']
  have hg : tensorGammaMinus E A p p p v
      ((f • fun q => ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p) =
      f p • tensorGammaMinus E A p p p v
        (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) := by
    exact ((tensorGammaMinus E A p p p v).restrictScalars ℝ).map_smul _ _
  rw [hg, map_smul]
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:MINUS_LEIBNIZ_DRAFT:NOT_PASS"; e.flush

def tensorConnectionPlus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative (𝓡 4) TensorModel (TwistedPlus E) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  refine ⟨tensorRawPlus E A, ?_⟩
  constructor
  · intro σ τ p hσ hτ hp
    exact tensorRawPlus_add E A σ τ p hσ hτ
  · intro σ f p hσ hf hp
    exact tensorRawPlus_leibniz E A σ f p hσ hf

def tensorConnectionMinus (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative (𝓡 4) TensorModel (TwistedMinus E) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  refine ⟨tensorRawMinus E A, ?_⟩
  constructor
  · intro σ τ p hσ hτ hp
    exact tensorRawMinus_add E A σ τ p hσ hτ
  · intro σ f p hσ hf hp
    exact tensorRawMinus_leibniz E A σ f p hσ hf

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:DATA_CTOR_DRAFT:NOT_PASS"; e.flush

private theorem tensorConnectionPlus_constructor_rfl
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    (tensorConnectionPlus E A).toFun = tensorRawPlus E A := by rfl

private theorem tensorConnectionMinus_constructor_rfl
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    (tensorConnectionMinus E A).toFun = tensorRawMinus E A := by rfl

theorem tensor_connection_data_values :
  (∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ:(q:S4)→TwistedPlus E q)(p:S4)(u:TangentSpace (𝓡 4) p),
 let a:=p; let b:=p;
 (plusEquiv E p p p (plus_base_cover E p)) (tensorConnectionPlus E A σ p u) =
 mvfderiv (𝓡 4) (fun q:S4 => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p u +
 (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (fun i j : Fin 2 => ((plusChart a).continuousLinearMapAt ℂ p
  (S4NativeSpinCovariantDerivative.spinConnectionPlus
    (fun q:S4 => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p u)) i)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
 TensorProduct.mapL (ContinuousLinearMap.id ℂ H2) (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p u))) (((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2)) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ:(q:S4)→TwistedMinus E q)(p:S4)(u:TangentSpace (𝓡 4) p),
 let a:=p; let b:=p;
 (minusEquiv E p p p (minus_base_cover E p)) (tensorConnectionMinus E A σ p u) =
 mvfderiv (𝓡 4) (fun q:S4 => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p u +
 (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (fun i j : Fin 2 => ((minusChart a).continuousLinearMapAt ℂ p
  (S4NativeSpinCovariantDerivative.spinConnectionMinus
    (fun q:S4 => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p u)) i)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
 TensorProduct.mapL (ContinuousLinearMap.id ℂ H2) (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p u))) (((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2))
:= by
  constructor
  · intro E A σ p v
    change (plusEquiv E p p p (plus_base_cover E p))
      ((plusEquiv E p p p (plus_base_cover E p)).symm (_ + _)) = _
    exact (plusEquiv E p p p (plus_base_cover E p)).apply_symm_apply _
  · intro E A σ p v
    change (minusEquiv E p p p (minus_base_cover E p))
      ((minusEquiv E p p p (minus_base_cover E p)).symm (_ + _)) = _
    exact (minusEquiv E p p p (minus_base_cover E p)).apply_symm_apply _

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:DATA_VALUES_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawPlus_complex (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedPlus E q) (f : S4 → ℂ) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p → ∀ (v : TangentSpace (𝓡 4) p),
      tensorRawPlus E A (f • σ) p v = f p • tensorRawPlus E A σ p v +
        (mvfderiv (𝓡 4) f p v) • σ p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ f p hσ hf v
  have hσ' := plus_coordinate_mdiff E σ p hσ
  have hd := mvfderiv_complex_smul f
    (fun q => ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2)
    p v hf hσ'
  change mvfderiv (𝓡 4) (f • (fun q => ((plusPretrivialization E p p)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2)) p v = _ at hd
  rw [← plus_coordinate_smul E p p f σ] at hd
  have hc := congrFun (plus_coordinate_smul E p p f σ) p
  simp only [tensorRawPlus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearPlus]
  rw [hd]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hc, Pi.smul_apply]
  classical
  have hinv : (plusEquiv E p p p (plus_base_cover E p)).symm
      (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := by
    change (plusEquiv E p p p (plus_base_cover E p)).symm
      (if h : p ∈ plusBase E p p then plusEquiv E p p p h (σ p) else 0) = σ p
    rw [dif_pos (plus_base_cover E p), ContinuousLinearEquiv.symm_apply_apply]
  have hinv' : (((plusEquiv E p p p (plus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ)
      (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := hinv
  have hcomplex (c : ℂ) (x : TensorModel) :
      (((plusEquiv E p p p (plus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ) (c • x) =
        c • (((plusEquiv E p p p (plus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ) x :=
    (plusEquiv E p p p (plus_base_cover E p)).symm.map_smul c x
  have hgamma (c : ℂ) (x : TensorModel) :
      tensorGammaPlus E A p p p v (c • x) = c • tensorGammaPlus E A p p p v x :=
    (tensorGammaPlus E A p p p v).map_smul c x
  have hg : tensorGammaPlus E A p p p v
      ((f • fun q => ((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p) =
      f p • tensorGammaPlus E A p p p v
        (((plusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) := by
    change tensorGammaPlus E A p p p v (f p • _) = _
    exact hgamma _ _
  simp only [map_add, hcomplex, hg, smul_add, hinv']
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:PLUS_COMPLEX_DRAFT:NOT_PASS"; e.flush

private theorem tensorRawMinus_complex (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (σ : (q : S4) → TwistedMinus E q) (f : S4 → ℂ) (p : S4),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p → ∀ (v : TangentSpace (𝓡 4) p),
      tensorRawMinus E A (f • σ) p v = f p • tensorRawMinus E A σ p v +
        (mvfderiv (𝓡 4) f p v) • σ p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ f p hσ hf v
  have hσ' := minus_coordinate_mdiff E σ p hσ
  have hd := mvfderiv_complex_smul f
    (fun q => ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2)
    p v hf hσ'
  change mvfderiv (𝓡 4) (f • (fun q => ((minusPretrivialization E p p)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2)) p v = _ at hd
  rw [← minus_coordinate_smul E p p f σ] at hd
  have hc := congrFun (minus_coordinate_smul E p p f σ) p
  simp only [tensorRawMinus, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    LinearMap.coe_toContinuousLinearMap', gammaVectorLinearMinus]
  rw [hd]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hc, Pi.smul_apply]
  classical
  have hinv : (minusEquiv E p p p (minus_base_cover E p)).symm
      (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := by
    change (minusEquiv E p p p (minus_base_cover E p)).symm
      (if h : p ∈ minusBase E p p then minusEquiv E p p p h (σ p) else 0) = σ p
    rw [dif_pos (minus_base_cover E p), ContinuousLinearEquiv.symm_apply_apply]
  have hinv' : (((minusEquiv E p p p (minus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ)
      (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) = σ p := hinv
  have hcomplex (c : ℂ) (x : TensorModel) :
      (((minusEquiv E p p p (minus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ) (c • x) =
        c • (((minusEquiv E p p p (minus_base_cover E p)).symm.toContinuousLinearMap).restrictScalars ℝ) x :=
    (minusEquiv E p p p (minus_base_cover E p)).symm.map_smul c x
  have hgamma (c : ℂ) (x : TensorModel) :
      tensorGammaMinus E A p p p v (c • x) = c • tensorGammaMinus E A p p p v x :=
    (tensorGammaMinus E A p p p v).map_smul c x
  have hg : tensorGammaMinus E A p p p v
      ((f • fun q => ((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p) =
      f p • tensorGammaMinus E A p p p v
        (((minusPretrivialization E p p) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2) := by
    change tensorGammaMinus E A p p p v (f p • _) = _
    exact hgamma _ _
  simp only [map_add, hcomplex, hg, smul_add, hinv']
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:MINUS_COMPLEX_DRAFT:NOT_PASS"; e.flush

theorem tensor_connection_local_laws :
  ((∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ τ:(q:S4)→TwistedPlus E q)(p:S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
 tensorConnectionPlus E A (σ+τ) p = tensorConnectionPlus E A σ p + tensorConnectionPlus E A τ p) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ:(q:S4)→TwistedPlus E q)(f:S4→ℂ)(p:S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f p → ∀ (u:TangentSpace (𝓡 4) p),
 tensorConnectionPlus E A (f•σ) p u = f p • tensorConnectionPlus E A σ p u + (mvfderiv (𝓡 4) f p u) • σ p)) ∧
((∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ τ:(q:S4)→TwistedMinus E q)(p:S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (τ q)) p →
 tensorConnectionMinus E A (σ+τ) p = tensorConnectionMinus E A σ p + tensorConnectionMinus E A τ p) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (σ:(q:S4)→TwistedMinus E q)(f:S4→ℂ)(p:S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (fun q:S4=>Bundle.TotalSpace.mk' TensorModel q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f p → ∀ (u:TangentSpace (𝓡 4) p),
 tensorConnectionMinus E A (f•σ) p u = f p • tensorConnectionMinus E A σ p u + (mvfderiv (𝓡 4) f p u) • σ p))
:= by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro E A σ τ p hσ hτ
    exact tensorRawPlus_add E A σ τ p hσ hτ
  · intro E A σ f p hσ hf v
    exact tensorRawPlus_complex E A σ f p hσ hf v
  · intro E A σ τ p hσ hτ
    exact tensorRawMinus_add E A σ τ p hσ hτ
  · intro E A σ f p hσ hf v
    exact tensorRawMinus_complex E A σ f p hσ hf v

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:LOCAL_LAWS_DRAFT:NOT_PASS"; e.flush

private theorem native_mvfderiv_complex_smul (f : S4 → ℂ) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    mvfderiv (𝓡 4) (fun q => f q • ψ q) p u =
      f p • mvfderiv (𝓡 4) ψ p u + (mvfderiv (𝓡 4) f p u) • ψ p := by
  let df : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p
  have hF := hf.hasMFDerivAt
  have hψF := hψ.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, H4) (fun q => f q • ψ q) p
      ((NormedSpace.fromTangentSpace (f p • ψ p)).symm.toContinuousLinearMap ∘L
        (f p • dψ + df.smulRight (ψ p))) := by
    exact ⟨hF.1.smul hψF.1, by simpa [df, dψ] using! hF.2.smul hψF.2⟩
  have he := congrArg (fun d => NormedSpace.fromTangentSpace (f p • ψ p) (d u)) hp.mfderiv
  simpa [mvfderiv, df, dψ] using he

private theorem act_smul_complex (a : S4GrassmannConnection.M) (z : H4) (c : ℂ) :
    S4GrassmannConnection.act a (c • z) = c • S4GrassmannConnection.act a z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_smul]

private theorem covariant_complex_smul (f : S4 → ℂ) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    S4GrassmannConnection.covariant p u (fun q => f q • ψ q) =
      (mvfderiv (𝓡 4) f p u) • ψ p + f p • S4GrassmannConnection.covariant p u ψ := by
  change mvfderiv (𝓡 4) (fun q => f q • ψ q) p u +
    S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (f p • ψ p) = _
  rw [native_mvfderiv_complex_smul f ψ p u hf hψ, act_smul_complex]
  change (f p • mvfderiv (𝓡 4) ψ p u + (mvfderiv (𝓡 4) f p u) • ψ p) +
      f p • S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p) =
    (mvfderiv (𝓡 4) f p u) • ψ p + f p • (mvfderiv (𝓡 4) ψ p u +
      S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p))
  simp only [smul_add]
  abel

private theorem act_add_vector (a : S4GrassmannConnection.M) (x y : H4) :
    S4GrassmannConnection.act a (x + y) = S4GrassmannConnection.act a x + S4GrassmannConnection.act a y := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_add]

private theorem ambient_mdiff_Plus (σ : (q : S4) → NativePlus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pplus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativePlus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

private theorem ambient_mdiff_Minus (σ : (q : S4) → NativeMinus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pminus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativeMinus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_AMBIENT_DRAFT:NOT_PASS"; e.flush

private theorem nativePlus_complex_leibniz (σ : (q : S4) → NativePlus q)
    (f : S4 → ℂ) (p : S4) (u : TangentSpace (𝓡 4) p)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p) :
    S4NativeSpinCovariantDerivative.spinConnectionPlus (f • σ) p u =
      f p • S4NativeSpinCovariantDerivative.spinConnectionPlus σ p u +
        (mvfderiv (𝓡 4) f p u) • σ p := by
  apply Subtype.ext
  change S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
    (S4GrassmannConnection.covariant p u (fun q => f q • (σ q : H4))) = _
  rw [covariant_complex_smul f _ p u hf (ambient_mdiff_Plus σ p hσ),
    act_add_vector, act_smul_complex, act_smul_complex]
  rw [show S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (σ p : H4) =
    (σ p : H4) from (σ p).property]
  change _ = f p • S4GrassmannConnection.act (S4AmbientClifford.Pplus p)
    (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))) +
      (mvfderiv (𝓡 4) f p u) • (σ p : H4)
  abel

private theorem nativeMinus_complex_leibniz (σ : (q : S4) → NativeMinus q)
    (f : S4 → ℂ) (p : S4) (u : TangentSpace (𝓡 4) p)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2))
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p) :
    S4NativeSpinCovariantDerivative.spinConnectionMinus (f • σ) p u =
      f p • S4NativeSpinCovariantDerivative.spinConnectionMinus σ p u +
        (mvfderiv (𝓡 4) f p u) • σ p := by
  apply Subtype.ext
  change S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
    (S4GrassmannConnection.covariant p u (fun q => f q • (σ q : H4))) = _
  rw [covariant_complex_smul f _ p u hf (ambient_mdiff_Minus σ p hσ),
    act_add_vector, act_smul_complex, act_smul_complex]
  rw [show S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (σ p : H4) =
    (σ p : H4) from (σ p).property]
  change _ = f p • S4GrassmannConnection.act (S4AmbientClifford.Pminus p)
    (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))) +
      (mvfderiv (𝓡 4) f p u) • (σ p : H4)
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_COMPLEX_DRAFT:NOT_PASS"; e.flush

private theorem plus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (plusChart a).baseSet := by
  let e := plusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem minus_frame_column_smooth (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q
        ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (minusChart a).baseSet := by
  let e := minusChart a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' H2 x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_FRAME_DRAFT:NOT_PASS"; e.flush

private theorem plus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (plusChart a).baseSet) (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (plusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := plusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativePlus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem minus_native_coordinate_smooth_at (a p : S4)
    (hp : p ∈ (minusChart a).baseSet) (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (minusChart a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := minusChart a
  have hpoint : (⟨p, σ p⟩ : TotalSpace H2 NativeMinus) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem native_coordinate_mvfderiv (q : S4) (f : S4 → H2)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H2) f q)
    (i : Fin 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x i) q v = (mvfderiv (𝓡 4) f q v) i := by
  let L := (EuclideanSpace.proj i : H2 →L[ℂ] ℂ).restrictScalars ℝ
  have hL : MDifferentiableAt 𝓘(ℝ, H2) 𝓘(ℝ, ℂ) L (f q) :=
    L.differentiableAt.mdifferentiableAt
  have h : mvfderiv (𝓡 4) (L ∘ f) q = L.comp (mvfderiv (𝓡 4) f q) := by
    rw [mvfderiv_comp q hL hf, mvfderiv_eq_fderiv, L.fderiv]
    rfl
  exact congrFun (congrArg DFunLike.coe h) v

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_COORDINATE_DRAFT:NOT_PASS"; e.flush

private theorem nativePlus_complex_smul_section_at (f : S4 → ℂ)
    (σ : (q : S4) → NativePlus q) (q : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace H2 NativePlus)) q) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, f x • σ x⟩ : TotalSpace H2 NativePlus)) q := by
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt H2 NativePlus q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt H2 NativePlus q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

private theorem nativeMinus_complex_smul_section_at (f : S4 → ℂ)
    (σ : (q : S4) → NativeMinus q) (q : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace H2 NativeMinus)) q) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun x => (⟨x, f x • σ x⟩ : TotalSpace H2 NativeMinus)) q := by
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt H2 NativeMinus q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt H2 NativeMinus q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_SECTION_DRAFT:NOT_PASS"; e.flush

private theorem nativePlus_coordinate_expansion
    (a : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ (plusChart a).baseSet)
    (σ : (q : S4) → NativePlus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    (plusChart a).continuousLinearMapAt ℂ p
      (S4NativeSpinCovariantDerivative.spinConnectionPlus σ p v) =
      mvfderiv (𝓡 4) (fun q => (plusChart a).continuousLinearMapAt ℂ q (σ q)) p v +
        S4NativeSpinBundles.matrixActionComplex (spinGammaPlus a p v)
          ((plusChart a).continuousLinearMapAt ℂ p (σ p)) := by
  let e := plusChart a
  let frame : Fin 2 → (q : S4) → NativePlus q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  let coord : S4 → H2 := fun q => e.continuousLinearMapAt ℂ q (σ q)
  let c : Fin 2 → S4 → ℂ := fun j q => coord q j
  let s : Fin 2 → (q : S4) → NativePlus q := fun j q => c j q • frame j q
  have hf (q : S4) (hq : q ∈ U) : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ coord q :=
    plus_native_coordinate_smooth_at a q (hsub hq) σ ((hσ q hq).contMDiffAt (hU.mem_nhds hq))
  have hc (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c j) U := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    exact (((EuclideanSpace.proj j : H2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp q (hf q hq)
  have hframe (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (frame j q)) U := by
    exact (plus_frame_column_smooth a j).mono hsub
  have hs (j : Fin 2) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s j q)) p := by
    exact nativePlus_complex_smul_section_at (c j) (frame j) p
      ((hc j p hp).contMDiffAt (hU.mem_nhds hp))
      ((hframe j p hp).contMDiffAt (hU.mem_nhds hp))
  have hdecomp : ∀ᶠ q in 𝓝 p, σ q = (s 0 + s 1) q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hb : (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) = coord q := by
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (coord q)
    calc
      σ q = e.symmL ℂ q (coord q) := (e.symmL_continuousLinearMapAt (hsub hq) (σ q)).symm
      _ = e.symmL ℂ q (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) := by rw [hb]
      _ = (s 0 + s 1) q := by simp [s, c, frame, Fin.sum_univ_two]
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q ((s 0 + s 1) q)) p := by
    exact (hs 0).add_section (hs 1)
  have hlocal := S4NativeSpinCovariantDerivative.spinConnectionPlus.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (hsum.mdifferentiableAt (by simp)) Filter.univ_mem hdecomp
  have hadd := S4NativeSpinCovariantDerivative.native_spin_local_add.1 (s 0) (s 1) p
    ((hs 0).mdifferentiableAt (by simp)) ((hs 1).mdifferentiableAt (by simp))
  have h0 := nativePlus_complex_leibniz (frame 0) (c 0) p v
    (((hframe 0 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hc 0 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have h1 := nativePlus_complex_leibniz (frame 1) (c 1) p v
    (((hframe 1 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hc 1 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have hA : S4NativeSpinCovariantDerivative.spinConnectionPlus σ p v =
      (c 0 p • S4NativeSpinCovariantDerivative.spinConnectionPlus (frame 0) p v +
        (mvfderiv (𝓡 4) (c 0) p v) • frame 0 p) +
      (c 1 p • S4NativeSpinCovariantDerivative.spinConnectionPlus (frame 1) p v +
        (mvfderiv (𝓡 4) (c 1) p v) • frame 1 p) := by
    rw [hlocal, hadd]
    simp only [ContinuousLinearMap.add_apply]
    change S4NativeSpinCovariantDerivative.spinConnectionPlus (c 0 • frame 0) p v +
      S4NativeSpinCovariantDerivative.spinConnectionPlus (c 1 • frame 1) p v = _
    rw [h0, h1]
  have hd0 := native_coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 0 v
  have hd1 := native_coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 1 v
  rw [hA]
  ext i
  change (e.continuousLinearMapAt ℂ p
    ((c 0 p • S4NativeSpinCovariantDerivative.spinConnectionPlus (frame 0) p v + mvfderiv (𝓡 4) (c 0) p v • frame 0 p) +
     (c 1 p • S4NativeSpinCovariantDerivative.spinConnectionPlus (frame 1) p v + mvfderiv (𝓡 4) (c 1) p v • frame 1 p))) i = _
  simp only [map_add, map_smul, frame, e.continuousLinearMapAt_symmL (hsub hp)]
  change _ = (mvfderiv (𝓡 4) coord p v) i + _
  rw [hd0, hd1]
  fin_cases i <;>
    simp [S4NativeSpinBundles.matrixActionComplex, spinGammaPlus, frame, coord, c,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, e] <;> ring

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_PLUS_EXPANSION_DRAFT:NOT_PASS"; e.flush

private theorem nativeMinus_coordinate_expansion
    (a : S4) (U : Set S4) (hU : IsOpen U) (hsub : U ⊆ (minusChart a).baseSet)
    (σ : (q : S4) → NativeMinus q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    (minusChart a).continuousLinearMapAt ℂ p
      (S4NativeSpinCovariantDerivative.spinConnectionMinus σ p v) =
      mvfderiv (𝓡 4) (fun q => (minusChart a).continuousLinearMapAt ℂ q (σ q)) p v +
        S4NativeSpinBundles.matrixActionComplex (spinGammaMinus a p v)
          ((minusChart a).continuousLinearMapAt ℂ p (σ p)) := by
  let e := minusChart a
  let frame : Fin 2 → (q : S4) → NativeMinus q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  let coord : S4 → H2 := fun q => e.continuousLinearMapAt ℂ q (σ q)
  let c : Fin 2 → S4 → ℂ := fun j q => coord q j
  let s : Fin 2 → (q : S4) → NativeMinus q := fun j q => c j q • frame j q
  have hf (q : S4) (hq : q ∈ U) : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ coord q :=
    minus_native_coordinate_smooth_at a q (hsub hq) σ ((hσ q hq).contMDiffAt (hU.mem_nhds hq))
  have hc (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c j) U := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    exact (((EuclideanSpace.proj j : H2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp q (hf q hq)
  have hframe (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (frame j q)) U := by
    exact (minus_frame_column_smooth a j).mono hsub
  have hs (j : Fin 2) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s j q)) p := by
    exact nativeMinus_complex_smul_section_at (c j) (frame j) p
      ((hc j p hp).contMDiffAt (hU.mem_nhds hp))
      ((hframe j p hp).contMDiffAt (hU.mem_nhds hp))
  have hdecomp : ∀ᶠ q in 𝓝 p, σ q = (s 0 + s 1) q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hb : (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) = coord q := by
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (coord q)
    calc
      σ q = e.symmL ℂ q (coord q) := (e.symmL_continuousLinearMapAt (hsub hq) (σ q)).symm
      _ = e.symmL ℂ q (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) := by rw [hb]
      _ = (s 0 + s 1) q := by simp [s, c, frame, Fin.sum_univ_two]
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q ((s 0 + s 1) q)) p := by
    exact (hs 0).add_section (hs 1)
  have hlocal := S4NativeSpinCovariantDerivative.spinConnectionMinus.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (hsum.mdifferentiableAt (by simp)) Filter.univ_mem hdecomp
  have hadd := S4NativeSpinCovariantDerivative.native_spin_local_add.2 (s 0) (s 1) p
    ((hs 0).mdifferentiableAt (by simp)) ((hs 1).mdifferentiableAt (by simp))
  have h0 := nativeMinus_complex_leibniz (frame 0) (c 0) p v
    (((hframe 0 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hc 0 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have h1 := nativeMinus_complex_leibniz (frame 1) (c 1) p v
    (((hframe 1 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hc 1 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have hA : S4NativeSpinCovariantDerivative.spinConnectionMinus σ p v =
      (c 0 p • S4NativeSpinCovariantDerivative.spinConnectionMinus (frame 0) p v +
        (mvfderiv (𝓡 4) (c 0) p v) • frame 0 p) +
      (c 1 p • S4NativeSpinCovariantDerivative.spinConnectionMinus (frame 1) p v +
        (mvfderiv (𝓡 4) (c 1) p v) • frame 1 p) := by
    rw [hlocal, hadd]
    simp only [ContinuousLinearMap.add_apply]
    change S4NativeSpinCovariantDerivative.spinConnectionMinus (c 0 • frame 0) p v +
      S4NativeSpinCovariantDerivative.spinConnectionMinus (c 1 • frame 1) p v = _
    rw [h0, h1]
  have hd0 := native_coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 0 v
  have hd1 := native_coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 1 v
  rw [hA]
  ext i
  change (e.continuousLinearMapAt ℂ p
    ((c 0 p • S4NativeSpinCovariantDerivative.spinConnectionMinus (frame 0) p v + mvfderiv (𝓡 4) (c 0) p v • frame 0 p) +
     (c 1 p • S4NativeSpinCovariantDerivative.spinConnectionMinus (frame 1) p v + mvfderiv (𝓡 4) (c 1) p v • frame 1 p))) i = _
  simp only [map_add, map_smul, frame, e.continuousLinearMapAt_symmL (hsub hp)]
  change _ = (mvfderiv (𝓡 4) coord p v) i + _
  rw [hd0, hd1]
  fin_cases i <;>
    simp [S4NativeSpinBundles.matrixActionComplex, spinGammaMinus, frame, coord, c,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, e] <;> ring

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:NATIVE_MINUS_EXPANSION_DRAFT:NOT_PASS"; e.flush

private theorem mvfderiv_tmul (f : S4 → H2) (g : S4 → ASDSectors.SU2Model)
    (p : S4) (v : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H2) f p)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) g p) :
    mvfderiv (𝓡 4) (fun q => f q ⊗ₜ[ℂ] g q) p v =
      (mvfderiv (𝓡 4) f p v) ⊗ₜ[ℂ] g p + f p ⊗ₜ[ℂ] (mvfderiv (𝓡 4) g p v) := by
  let B : H2 →L[ℝ] ASDSectors.SU2Model →L[ℝ] TensorModel :=
    (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  let P : S4 → H2 × ASDSectors.SU2Model := fun q => (f q, g q)
  let T : H2 × ASDSectors.SU2Model → TensorModel := fun z => B z.1 z.2
  have hP : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H2 × ASDSectors.SU2Model) P p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf.prodMk hg
  have hT : MDifferentiableAt 𝓘(ℝ, H2 × ASDSectors.SU2Model) 𝓘(ℝ, TensorModel) T (P p) :=
    (B.isBoundedBilinearMap.differentiableAt (P p)).mdifferentiableAt
  have h := mvfderiv_comp_apply p hT hP v
  rw [mvfderiv_eq_fderiv, (B.isBoundedBilinearMap.hasFDerivAt (P p)).fderiv] at h
  have hpm : mfderiv (𝓡 4) 𝓘(ℝ, H2 × ASDSectors.SU2Model) P p =
      (mfderiv (𝓡 4) 𝓘(ℝ, H2) f p).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) g p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mfderiv_prodMk hf hg
  rw [hpm] at h
  have hB_apply (x : H2) (y : ASDSectors.SU2Model) : B x y = x ⊗ₜ[ℂ] y := rfl
  have hfun : T ∘ P = (fun q => f q ⊗ₜ[ℂ] g q) := by
    funext q
    exact hB_apply (f q) (g q)
  rw [hfun] at h
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply] at h
  change mvfderiv (𝓡 4) (fun q => f q ⊗ₜ[ℂ] g q) p v =
    B (f p) (mvfderiv (𝓡 4) g p v) + B (mvfderiv (𝓡 4) f p v) (g p) at h
  rw [hB_apply, hB_apply] at h
  simpa only [add_comm] using h

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TMUL_DERIV_DRAFT:NOT_PASS"; e.flush

private theorem fundamental_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hpoint : (⟨p, σ p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:FUNDAMENTAL_COORD_DRAFT:NOT_PASS"; e.flush

private theorem plus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (s : NativePlus p) (t : E.Fiber p) :
    ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((plusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    plus_equiv_tmul E a b p hp s t

private theorem minus_tensor_coordinate_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (s : NativeMinus p) (t : E.Fiber p) :
    ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel p (s ⊗ₜ[ℂ] t))).2 =
    ((minusChart a) (Bundle.TotalSpace.mk' H2 p s)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (Bundle.TotalSpace.mk' ASDSectors.SU2Model p t)).2 := by
  classical
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hp] using
    minus_equiv_tmul E a b p hp s t

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_TMUL_DRAFT:NOT_PASS"; e.flush

private theorem plus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  rw [plus_tensor_coordinate_tmul E a b q hq]
  rw [(plusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

private theorem minus_tensor_coordinate_tmul_eventually (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q) :
    (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) =ᶠ[𝓝 p]
    (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  rw [minus_tensor_coordinate_tmul E a b q hq]
  rw [(minusChart a).continuousLinearMapAt_apply_of_mem ℂ hq.1 (s q),
    (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hq.2 (t q)]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_GERM_DRAFT:NOT_PASS"; e.flush

private theorem plus_tensor_coordinate_tmul_derivative (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H2)
      (fun q => (plusChart a).continuousLinearMapAt ℂ q (s q)) p)
    (ht : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model)
      (fun q => (fundamentalChart E b).continuousLinearMapAt ℂ q (t q)) p)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v =
    (mvfderiv (𝓡 4) (fun q => (plusChart a).continuousLinearMapAt ℂ q (s q)) p v) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ p (t p)) +
    ((plusChart a).continuousLinearMapAt ℂ p (s p)) ⊗ₜ[ℂ]
      (mvfderiv (𝓡 4) (fun q => (fundamentalChart E b).continuousLinearMapAt ℂ q (t q)) p v) := by
  have he := plus_tensor_coordinate_tmul_eventually E a b p hp s t
  have hd : mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p =
      mvfderiv (𝓡 4) (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext w
    rfl
  rw [hd]
  exact mvfderiv_tmul _ _ p v hs ht

private theorem minus_tensor_coordinate_tmul_derivative (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H2)
      (fun q => (minusChart a).continuousLinearMapAt ℂ q (s q)) p)
    (ht : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model)
      (fun q => (fundamentalChart E b).continuousLinearMapAt ℂ q (t q)) p)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v =
    (mvfderiv (𝓡 4) (fun q => (minusChart a).continuousLinearMapAt ℂ q (s q)) p v) ⊗ₜ[ℂ]
      ((fundamentalChart E b).continuousLinearMapAt ℂ p (t p)) +
    ((minusChart a).continuousLinearMapAt ℂ p (s p)) ⊗ₜ[ℂ]
      (mvfderiv (𝓡 4) (fun q => (fundamentalChart E b).continuousLinearMapAt ℂ q (t q)) p v) := by
  have he := minus_tensor_coordinate_tmul_eventually E a b p hp s t
  have hd : mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p =
      mvfderiv (𝓡 4) (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext w
    rfl
  rw [hd]
  exact mvfderiv_tmul _ _ p v hs ht

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_MVF_DRAFT:NOT_PASS"; e.flush

private theorem tensorGammaPlus_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v : TangentSpace (𝓡 4) p) (x : H2) (y : ASDSectors.SU2Model) :
    tensorGammaPlus E A a b p v (x ⊗ₜ[ℂ] y) =
      (S4NativeSpinBundles.matrixActionComplex (spinGammaPlus a p v) x) ⊗ₜ[ℂ] y +
      x ⊗ₜ[ℂ] (S4NativeSpinBundles.matrixActionComplex
        (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v) y) := by
  simp [tensorGammaPlus, TensorProduct.mapL_tmul]

private theorem tensorGammaMinus_tmul (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (v : TangentSpace (𝓡 4) p) (x : H2) (y : ASDSectors.SU2Model) :
    tensorGammaMinus E A a b p v (x ⊗ₜ[ℂ] y) =
      (S4NativeSpinBundles.matrixActionComplex (spinGammaMinus a p v) x) ⊗ₜ[ℂ] y +
      x ⊗ₜ[ℂ] (S4NativeSpinBundles.matrixActionComplex
        (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p v) y) := by
  simp [tensorGammaMinus, TensorProduct.mapL_tmul]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_GAMMA_TMUL_DRAFT:NOT_PASS"; e.flush

private theorem tensor_product_rule_algebra
    (x dx gx : H2) (y dy gy : ASDSectors.SU2Model) :
    (dx ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] dy) + (gx ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] gy) =
      (dx + gx) ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] (dy + gy) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_RULE_ALGEBRA_DRAFT:NOT_PASS"; e.flush
private theorem plus_selected_decomp_coordinate (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p)
    (U : Set S4) (hU : IsOpen U) (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v +
      tensorGammaPlus E A p p p v (((plusPretrivialization E p p)
        (Bundle.TotalSpace.mk' TensorModel p (s p ⊗ₜ[ℂ] t p))).2) =
    plusEquiv E p p p (plus_base_cover E p)
      (S4NativeSpinCovariantDerivative.spinConnectionPlus s p v ⊗ₜ[ℂ] t p +
        s p ⊗ₜ[ℂ] A t p v) := by
  let W := U ∩ plusBase E p p
  have hW : IsOpen W := hU.inter (plus_base_open E p p)
  have hpW : p ∈ W := ⟨hp, plus_base_cover E p⟩
  have hsW := hs.mono (show W ⊆ U from Set.inter_subset_left)
  have htW := ht.mono (show W ⊆ U from Set.inter_subset_left)
  have hspin := nativePlus_coordinate_expansion p W hW
    (fun q hq => hq.2.1) s hsW p hpW v
  have hfund := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
    E A hC p W hW (fun q hq => hq.2.2) t htW p hpW v
  have hsm := (plus_native_coordinate_smooth_at p p (plus_base_cover E p).1 s
    ((hs p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have htm := (fundamental_coordinate_smooth_at E p p (plus_base_cover E p).2 t
    ((ht p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  rw [plus_tensor_coordinate_tmul_derivative E p p p (plus_base_cover E p) s t hsm htm v]
  rw [plus_tensor_coordinate_tmul E p p p (plus_base_cover E p)]
  rw [← (plusChart p).continuousLinearMapAt_apply_of_mem ℂ (plus_base_cover E p).1,
    ← (fundamentalChart E p).continuousLinearMapAt_apply_of_mem ℂ (plus_base_cover E p).2]
  rw [tensorGammaPlus_tmul, tensor_product_rule_algebra]
  rw [← hspin, ← hfund]
  simp only [map_add, plus_equiv_tmul E p p p (plus_base_cover E p),
    ← (plusChart p).continuousLinearMapAt_apply_of_mem ℂ (plus_base_cover E p).1,
    ← (fundamentalChart E p).continuousLinearMapAt_apply_of_mem ℂ (plus_base_cover E p).2]

private theorem minus_selected_decomp_coordinate (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p)
    (U : Set S4) (hU : IsOpen U) (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) U)
    (ht : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v +
      tensorGammaMinus E A p p p v (((minusPretrivialization E p p)
        (Bundle.TotalSpace.mk' TensorModel p (s p ⊗ₜ[ℂ] t p))).2) =
    minusEquiv E p p p (minus_base_cover E p)
      (S4NativeSpinCovariantDerivative.spinConnectionMinus s p v ⊗ₜ[ℂ] t p +
        s p ⊗ₜ[ℂ] A t p v) := by
  let W := U ∩ minusBase E p p
  have hW : IsOpen W := hU.inter (minus_base_open E p p)
  have hpW : p ∈ W := ⟨hp, minus_base_cover E p⟩
  have hsW := hs.mono (show W ⊆ U from Set.inter_subset_left)
  have htW := ht.mono (show W ⊆ U from Set.inter_subset_left)
  have hspin := nativeMinus_coordinate_expansion p W hW
    (fun q hq => hq.2.1) s hsW p hpW v
  have hfund := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
    E A hC p W hW (fun q hq => hq.2.2) t htW p hpW v
  have hsm := (minus_native_coordinate_smooth_at p p (minus_base_cover E p).1 s
    ((hs p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have htm := (fundamental_coordinate_smooth_at E p p (minus_base_cover E p).2 t
    ((ht p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  rw [minus_tensor_coordinate_tmul_derivative E p p p (minus_base_cover E p) s t hsm htm v]
  rw [minus_tensor_coordinate_tmul E p p p (minus_base_cover E p)]
  rw [← (minusChart p).continuousLinearMapAt_apply_of_mem ℂ (minus_base_cover E p).1,
    ← (fundamentalChart E p).continuousLinearMapAt_apply_of_mem ℂ (minus_base_cover E p).2]
  rw [tensorGammaMinus_tmul, tensor_product_rule_algebra]
  rw [← hspin, ← hfund]
  simp only [map_add, minus_equiv_tmul E p p p (minus_base_cover E p),
    ← (minusChart p).continuousLinearMapAt_apply_of_mem ℂ (minus_base_cover E p).1,
    ← (fundamentalChart E p).continuousLinearMapAt_apply_of_mem ℂ (minus_base_cover E p).2]



theorem tensor_connection_actual_decomposable :
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (U:Set S4), IsOpen U →
 ∀ (s:(q:S4)→NativePlus q)(t:(q:S4)→E.Fiber q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q=>Bundle.TotalSpace.mk' H2 q (s q)) U →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U →
 ∀ (p:S4), p∈U → ∀ (u:TangentSpace (𝓡 4) p),
 tensorConnectionPlus E A (fun q=>s q ⊗ₜ[ℂ] t q) p u =
 (S4NativeSpinCovariantDerivative.spinConnectionPlus s p u) ⊗ₜ[ℂ] (t p) +
 (s p) ⊗ₜ[ℂ] (A t p u)) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (U:Set S4), IsOpen U →
 ∀ (s:(q:S4)→NativeMinus q)(t:(q:S4)→E.Fiber q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞ (fun q=>Bundle.TotalSpace.mk' H2 q (s q)) U →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) U →
 ∀ (p:S4), p∈U → ∀ (u:TangentSpace (𝓡 4) p),
 tensorConnectionMinus E A (fun q=>s q ⊗ₜ[ℂ] t q) p u =
 (S4NativeSpinCovariantDerivative.spinConnectionMinus s p u) ⊗ₜ[ℂ] (t p) +
 (s p) ⊗ₜ[ℂ] (A t p u)) := by
  constructor
  · intro E A hC U hU s t hs ht p hp v
    apply (plusEquiv E p p p (plus_base_cover E p)).injective
    rw [tensor_connection_data_values.1 E A]
    change (mvfderiv (𝓡 4) (fun q => ((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v +
      tensorGammaPlus E A p p p v (((plusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel p (s p ⊗ₜ[ℂ] t p))).2)) = _
    exact plus_selected_decomp_coordinate E A hC U hU s t hs ht p hp v
  · intro E A hC U hU s t hs ht p hp v
    apply (minusEquiv E p p p (minus_base_cover E p)).injective
    rw [tensor_connection_data_values.2 E A]
    change (mvfderiv (𝓡 4) (fun q => ((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q))).2) p v +
      tensorGammaMinus E A p p p v (((minusPretrivialization E p p)
      (Bundle.TotalSpace.mk' TensorModel p (s p ⊗ₜ[ℂ] t p))).2)) = _
    exact minus_selected_decomp_coordinate E A hC U hU s t hs ht p hp v

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:DECOMPOSABLE_DRAFT:NOT_PASS"; e.flush

private def tensorCoordinateBasis : Basis (Fin 2 × Fin 2) ℂ TensorModel :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private theorem tensor_coordinate_basis_sum (z : TensorModel) :
    (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
       (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = z := by
  simpa only [Basis.coord_apply, tensorCoordinateBasis, Basis.tensorProduct_apply', OrthonormalBasis.coe_toBasis] using
    (tensorCoordinateBasis.sum_repr z)

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_BASIS_DRAFT:NOT_PASS"; e.flush
private theorem plus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (z : TwistedPlus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (plusEquiv E a b p hp z)) •
      ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := plusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, plus_equiv_symm_tmul,
        (plusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

private theorem minus_tensor_frame_expansion (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (z : TwistedMinus E p) :
    z = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (minusEquiv E a b p hp z)) •
      ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
       (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
  let e := minusEquiv E a b p hp
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (e z)) •
       ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
        (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
      rw [tensor_coordinate_basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, e, minus_equiv_symm_tmul,
        (minusChart a).symmL_apply hp.1, (fundamentalChart E b).symmL_apply hp.2]

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:FRAME_EXPANSION_DRAFT:NOT_PASS"; e.flush
private theorem tensor_basis_coordinate_mvfderiv (q : S4) (f : S4 → TensorModel)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel) f q)
    (ij : Fin 2 × Fin 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => tensorCoordinateBasis.coord ij (f x)) q v =
      tensorCoordinateBasis.coord ij (mvfderiv (𝓡 4) f q v) := by
  let L := (tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ
  have hL : MDifferentiableAt 𝓘(ℝ, TensorModel) 𝓘(ℝ, ℂ) L (f q) :=
    L.differentiableAt.mdifferentiableAt
  have h : mvfderiv (𝓡 4) (L ∘ f) q = L.comp (mvfderiv (𝓡 4) f q) := by
    rw [mvfderiv_comp q hL hf, mvfderiv_eq_fderiv, L.fderiv]
    rfl
  exact congrFun (congrArg DFunLike.coe h) v

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:TENSOR_COORD_DERIV_DRAFT:NOT_PASS"; e.flush
set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b)
    (s : (q : S4) → NativePlus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := plus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((plusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [plus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_tensor_section_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b)
    (s : (q : S4) → NativeMinus q) (t : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p)
    (ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) p) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (s q ⊗ₜ[ℂ] t q)) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  apply (e.contMDiffAt_section_iff hp').mpr
  have hf := minus_native_coordinate_smooth_at a p hp.1 s hs
  have hg := fundamental_coordinate_smooth_at E b p hp.2 t ht
  let B := (TensorProduct.mkL ℂ H2 ASDSectors.SU2Model).bilinearRestrictScalars ℝ
  have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q => ((minusChart a).continuousLinearMapAt ℂ q (s q)) ⊗ₜ[ℂ]
        ((fundamentalChart E b).continuousLinearMapAt ℂ q (t q))) p := by
    simpa [B] using ((B.contDiff.contMDiff.contMDiffAt.comp p hf).clm_apply hg)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [minus_tensor_coordinate_tmul_eventually E a b p hp s t] with q hq
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using hq


private theorem plus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ plusBase E a b →
      ∀ (σ : (q : S4) → TwistedPlus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h

private theorem minus_chart_coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4), p ∈ minusBase E a b →
      ∀ (σ : (q : S4) → TwistedMinus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let e := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas e := ⟨⟨_, he, rfl⟩⟩
  have hp' : p ∈ e.baseSet := hp
  have h := (e.contMDiffAt_section_iff hp').mp hσ
  simpa [e, VectorPrebundle.trivializationOfMemPretrivializationAtlas,
    FiberPrebundle.trivializationOfMemPretrivializationAtlas] using h


private theorem fundamental_frame_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
          ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]
section
local instance : NormedSpace ℝ TensorModel := NormedSpace.restrictScalars ℝ ℂ TensorModel
local instance : IsScalarTower ℝ ℂ TensorModel := IsScalarTower.restrictScalars ℝ ℂ TensorModel

set_option maxSynthPendingDepth 4 in
private theorem tensor_model_complex_smul_smooth :
    ContDiff ℝ ∞ (fun z : ℂ × TensorModel => z.1 • z.2) := by
  exact contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := TensorModel)

set_option maxSynthPendingDepth 4 in
private theorem plus_twisted_complex_smul_section_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (f : S4 → ℂ) (σ : (q : S4) → TwistedPlus E q) (q : S4),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace TensorModel (TwistedPlus E))) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace TensorModel (TwistedPlus E))) q := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro f σ q hf hσ
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt TensorModel (TwistedPlus E) q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel (TwistedPlus E) q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      ((fun z : ℂ × TensorModel => z.1 • z.2) ∘
        (fun x : S4 => (f x, (e ⟨x, σ x⟩).2))) q
    exact ContDiff.comp_contMDiffAt (𝕜 := ℝ) (I := 𝓡 4)
      (F := ℂ × TensorModel) (F' := TensorModel) (n := ∞)
      (g := fun z : ℂ × TensorModel => z.1 • z.2)
      (f := fun x : S4 => (f x, (e ⟨x, σ x⟩).2)) (x := q)
      tensor_model_complex_smul_smooth (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

set_option maxSynthPendingDepth 4 in
private theorem minus_twisted_complex_smul_section_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (f : S4 → ℂ) (σ : (q : S4) → TwistedMinus E q) (q : S4),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace TensorModel (TwistedMinus E))) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace TensorModel (TwistedMinus E))) q := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro f σ q hf hσ
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt TensorModel (TwistedMinus E) q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel (TwistedMinus E) q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      ((fun z : ℂ × TensorModel => z.1 • z.2) ∘
        (fun x : S4 => (f x, (e ⟨x, σ x⟩).2))) q
    exact ContDiff.comp_contMDiffAt (𝕜 := ℝ) (I := 𝓡 4)
      (F := ℂ × TensorModel) (F' := TensorModel) (n := ∞)
      (g := fun z : ℂ × TensorModel => z.1 • z.2)
      (f := fun x : S4 => (f x, (e ⟨x, σ x⟩).2)) (x := q)
      tensor_model_complex_smul_smooth (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))


end

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:ANY_CHART_HELPERS_DRAFT:NOT_PASS"; e.flush
private theorem plus_tensor_section_frame_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ plusBase E a b) (σ : (q : S4) → TwistedPlus E q) :
    ∀ᶠ q in 𝓝 p, σ q =
      (∑ ij : Fin 2 × Fin 2,
        tensorCoordinateBasis.coord ij ((plusPretrivialization E a b)
          (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
        ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
         (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) : TwistedPlus E q) := by
  filter_upwards [(plus_base_open E a b).mem_nhds hp] with q hq
  simpa only [plusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
    plus_tensor_frame_expansion E a b q hq (σ q)

private theorem minus_tensor_section_frame_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a b p : S4) (hp : p ∈ minusBase E a b) (σ : (q : S4) → TwistedMinus E q) :
    ∀ᶠ q in 𝓝 p, σ q =
      (∑ ij : Fin 2 × Fin 2,
        tensorCoordinateBasis.coord ij ((minusPretrivialization E a b)
          (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
        ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
         (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) : TwistedMinus E q) := by
  filter_upwards [(minus_base_open E a b).mem_nhds hp] with q hq
  simpa only [minusPretrivialization, Bundle.Pretrivialization.toFun', dif_pos hq] using
    minus_tensor_frame_expansion E a b q hq (σ q)


private theorem plus_tensor_connection_sum (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (g : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q) (p : S4),
      (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
      ∀ t : Finset (Fin 2 × Fin 2),
        tensorConnectionPlus E A (∑ i ∈ t, g i) p =
          ∑ i ∈ t, tensorConnectionPlus E A (g i) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro g p hg t
  classical
  induction t using Finset.induction_on with
  | empty => simp [(tensorConnectionPlus E A).isCovariantDerivativeOnUniv.zero]
  | @insert i t hi ih =>
    have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j ∈ t, g j) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := t) (fun j hj => hg j))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (tensorConnectionPlus E A).isCovariantDerivativeOnUniv.add (hg i) ht, ih]

private theorem minus_tensor_connection_sum (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (g : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q) (p : S4),
      (∀ i, MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q (g i q)) p) →
      ∀ t : Finset (Fin 2 × Fin 2),
        tensorConnectionMinus E A (∑ i ∈ t, g i) p =
          ∑ i ∈ t, tensorConnectionMinus E A (g i) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro g p hg t
  classical
  induction t using Finset.induction_on with
  | empty => simp [(tensorConnectionMinus E A).isCovariantDerivativeOnUniv.zero]
  | @insert i t hi ih =>
    have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ j ∈ t, g j) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := t) (fun j hj => hg j))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (tensorConnectionMinus E A).isCovariantDerivativeOnUniv.add (hg i) ht, ih]


private theorem plus_tensor_frame_term_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4) (hp : p ∈ plusBase E a b) (σ : (q : S4) → TwistedPlus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ∀ ij : Fin 2 × Fin 2,
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q
          (tensorCoordinateBasis.coord ij ((plusPretrivialization E a b)
            (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
            ((plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
             (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ ij
  let coord : S4 → TensorModel := fun q => ((plusPretrivialization E a b)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
  let sf : (q : S4) → NativePlus q := fun q =>
    (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
  let tf : (q : S4) → E.Fiber q := fun q =>
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
  have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p :=
    plus_chart_coordinate_smooth_at E a b p hp σ hσ
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
    exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hcoord
  have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) p :=
    ((plus_frame_column_smooth a ij.1 p hp.1).contMDiffAt ((plusChart a).open_baseSet.mem_nhds hp.1))
  have ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (tf q)) p :=
    ((fundamental_frame_column_smooth E b ij.2 p hp.2).contMDiffAt ((fundamentalChart E b).open_baseSet.mem_nhds hp.2))
  have hframe := plus_tensor_section_smooth_at E a b p hp sf tf hs ht
  exact plus_twisted_complex_smul_section_at E c (fun q => sf q ⊗ₜ[ℂ] tf q) p hc hframe

private theorem minus_tensor_frame_term_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    ∀ (a b p : S4) (hp : p ∈ minusBase E a b) (σ : (q : S4) → TwistedMinus E q),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) p →
      ∀ ij : Fin 2 × Fin 2,
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q
          (tensorCoordinateBasis.coord ij ((minusPretrivialization E a b)
            (Bundle.TotalSpace.mk' TensorModel q (σ q))).2 •
            ((minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
             (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)))) p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp σ hσ ij
  let coord : S4 → TensorModel := fun q => ((minusPretrivialization E a b)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
  let sf : (q : S4) → NativeMinus q := fun q =>
    (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
  let tf : (q : S4) → E.Fiber q := fun q =>
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
  have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ coord p :=
    minus_chart_coordinate_smooth_at E a b p hp σ hσ
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
    exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hcoord
  have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) p :=
    ((minus_frame_column_smooth a ij.1 p hp.1).contMDiffAt ((minusChart a).open_baseSet.mem_nhds hp.1))
  have ht : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (tf q)) p :=
    ((fundamental_frame_column_smooth E b ij.2 p hp.2).contMDiffAt ((fundamentalChart E b).open_baseSet.mem_nhds hp.2))
  have hframe := minus_tensor_section_smooth_at E a b p hp sf tf hs ht
  exact minus_twisted_complex_smul_section_at E c (fun q => sf q ⊗ₜ[ℂ] tf q) p hc hframe


private theorem matrix_action_columns (F : Fin 2 → H2) (j : Fin 2) :
    S4NativeSpinBundles.matrixActionComplex (fun i k => (F k) i)
      ((EuclideanSpace.basisFun (Fin 2) ℂ) j) = F j := by
  ext i
  fin_cases i <;> fin_cases j <;>
    simp [S4NativeSpinBundles.matrixActionComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem plus_tensor_frame_gamma (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (hp : p ∈ plusBase E a b) (v : TangentSpace (𝓡 4) p)
    (i j : Fin 2) :
    tensorGammaPlus E A a b p v
      (((EuclideanSpace.basisFun (Fin 2) ℂ) i) ⊗ₜ[ℂ]
       ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) =
    plusEquiv E a b p hp
      ((S4NativeSpinCovariantDerivative.spinConnectionPlus
        (fun q => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)) p v) ⊗ₜ[ℂ]
       ((fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) +
       ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) i)) ⊗ₜ[ℂ]
       (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) := by
  rw [tensorGammaPlus_tmul, map_add, plus_equiv_tmul, plus_equiv_tmul]
  simp only [← (plusChart a).continuousLinearMapAt_apply_of_mem ℂ hp.1,
    ← (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hp.2,
    (plusChart a).continuousLinearMapAt_symmL hp.1,
    (fundamentalChart E b).continuousLinearMapAt_symmL hp.2]
  change S4NativeSpinBundles.matrixActionComplex (fun r s =>
      ((plusChart a).continuousLinearMapAt ℂ p
        (S4NativeSpinCovariantDerivative.spinConnectionPlus
          (fun q => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) s)) p v)) r)
      ((EuclideanSpace.basisFun (Fin 2) ℂ) i) ⊗ₜ[ℂ] _ +
    _ ⊗ₜ[ℂ] S4NativeSpinBundles.matrixActionComplex (fun r s =>
      ((fundamentalChart E b).continuousLinearMapAt ℂ p
        (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) s)) p v)) r)
      ((EuclideanSpace.basisFun (Fin 2) ℂ) j) = _
  rw [matrix_action_columns, matrix_action_columns]

private theorem minus_tensor_frame_gamma (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (hp : p ∈ minusBase E a b) (v : TangentSpace (𝓡 4) p)
    (i j : Fin 2) :
    tensorGammaMinus E A a b p v
      (((EuclideanSpace.basisFun (Fin 2) ℂ) i) ⊗ₜ[ℂ]
       ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) =
    minusEquiv E a b p hp
      ((S4NativeSpinCovariantDerivative.spinConnectionMinus
        (fun q => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)) p v) ⊗ₜ[ℂ]
       ((fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) +
       ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) i)) ⊗ₜ[ℂ]
       (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) := by
  rw [tensorGammaMinus_tmul, map_add, minus_equiv_tmul, minus_equiv_tmul]
  simp only [← (minusChart a).continuousLinearMapAt_apply_of_mem ℂ hp.1,
    ← (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hp.2,
    (minusChart a).continuousLinearMapAt_symmL hp.1,
    (fundamentalChart E b).continuousLinearMapAt_symmL hp.2]
  change S4NativeSpinBundles.matrixActionComplex (fun r s =>
      ((minusChart a).continuousLinearMapAt ℂ p
        (S4NativeSpinCovariantDerivative.spinConnectionMinus
          (fun q => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) s)) p v)) r)
      ((EuclideanSpace.basisFun (Fin 2) ℂ) i) ⊗ₜ[ℂ] _ +
    _ ⊗ₜ[ℂ] S4NativeSpinBundles.matrixActionComplex (fun r s =>
      ((fundamentalChart E b).continuousLinearMapAt ℂ p
        (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) s)) p v)) r)
      ((EuclideanSpace.basisFun (Fin 2) ℂ) j) = _
  rw [matrix_action_columns, matrix_action_columns]


private theorem tensor_basis_derivative_reconstruct (f : S4 → TensorModel) (p : S4)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel) f p)
    (v : TangentSpace (𝓡 4) p) :
    (∑ ij : Fin 2 × Fin 2,
      (mvfderiv (𝓡 4) (fun q => tensorCoordinateBasis.coord ij (f q)) p v) •
        ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
         (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = mvfderiv (𝓡 4) f p v := by
  calc
    _ = ∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij (mvfderiv (𝓡 4) f p v)) •
        ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
         (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := by
      apply Finset.sum_congr rfl
      intro ij hij
      rw [tensor_basis_coordinate_mvfderiv p f hf ij v]
    _ = _ := tensor_coordinate_basis_sum _

private theorem tensor_basis_linear_reconstruct (L : TensorModel →L[ℂ] TensorModel) (z : TensorModel) :
    (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      L ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
         (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) = L z := by
  calc
    _ = L (∑ ij : Fin 2 × Fin 2, (tensorCoordinateBasis.coord ij z) •
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
       (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by simp only [map_sum, map_smul]
    _ = L z := congrArg L (tensor_coordinate_basis_sum z)


private theorem plus_tensor_frame_term_connection (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
    ∀ (a b : S4) (U : Set S4), IsOpen U → U ⊆ plusBase E a b →
    ∀ (σ : (q : S4) → TwistedPlus E q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p) (ij : Fin 2 × Fin 2),
    let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij
      ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let sf : (q : S4) → NativePlus q := fun q =>
      (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
    let tf : (q : S4) → E.Fiber q := fun q =>
      (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
    tensorConnectionPlus E A (fun q => c q • (sf q ⊗ₜ[ℂ] tf q)) p v =
      c p • (S4NativeSpinCovariantDerivative.spinConnectionPlus sf p v ⊗ₜ[ℂ] tf p +
        sf p ⊗ₜ[ℂ] A tf p v) + (mvfderiv (𝓡 4) c p v) • (sf p ⊗ₜ[ℂ] tf p) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC a b U hU hsub σ hσ p hp v ij
  let coord : S4 → TensorModel := fun q => ((plusPretrivialization E a b)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
  let sf : (q : S4) → NativePlus q := fun q =>
    (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
  let tf : (q : S4) → E.Fiber q := fun q =>
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
  have hsf : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) U :=
    (plus_frame_column_smooth a ij.1).mono (fun q hq => (hsub hq).1)
  have htf : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (tf q)) U :=
    (fundamental_frame_column_smooth E b ij.2).mono (fun q hq => (hsub hq).2)
  have hsfAt := (hsf p hp).contMDiffAt (hU.mem_nhds hp)
  have htfAt := (htf p hp).contMDiffAt (hU.mem_nhds hp)
  have hframe := plus_tensor_section_smooth_at E a b p (hsub hp) sf tf hsfAt htfAt
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
    have hc0 := plus_chart_coordinate_smooth_at E a b p (hsub hp) σ
      ((hσ p hp).contMDiffAt (hU.mem_nhds hp))
    exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hc0
  have hleib := tensor_connection_local_laws.1.2 E A (fun q => sf q ⊗ₜ[ℂ] tf q) c p
    (hframe.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) v
  have hd := tensor_connection_actual_decomposable.1 E A hC U hU sf tf hsf htf p hp v
  change tensorConnectionPlus E A (fun q => c q • (sf q ⊗ₜ[ℂ] tf q)) p v = _ at hleib
  rw [hd] at hleib
  exact hleib

private theorem minus_tensor_frame_term_connection (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
    ∀ (a b : S4) (U : Set S4), IsOpen U → U ⊆ minusBase E a b →
    ∀ (σ : (q : S4) → TwistedMinus E q),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
    ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p) (ij : Fin 2 × Fin 2),
    let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij
      ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let sf : (q : S4) → NativeMinus q := fun q =>
      (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
    let tf : (q : S4) → E.Fiber q := fun q =>
      (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
    tensorConnectionMinus E A (fun q => c q • (sf q ⊗ₜ[ℂ] tf q)) p v =
      c p • (S4NativeSpinCovariantDerivative.spinConnectionMinus sf p v ⊗ₜ[ℂ] tf p +
        sf p ⊗ₜ[ℂ] A tf p v) + (mvfderiv (𝓡 4) c p v) • (sf p ⊗ₜ[ℂ] tf p) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC a b U hU hsub σ hσ p hp v ij
  let coord : S4 → TensorModel := fun q => ((minusPretrivialization E a b)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  let c : S4 → ℂ := fun q => tensorCoordinateBasis.coord ij (coord q)
  let sf : (q : S4) → NativeMinus q := fun q =>
    (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)
  let tf : (q : S4) → E.Fiber q := fun q =>
    (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)
  have hsf : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (sf q)) U :=
    (minus_frame_column_smooth a ij.1).mono (fun q hq => (hsub hq).1)
  have htf : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (tf q)) U :=
    (fundamental_frame_column_smooth E b ij.2).mono (fun q hq => (hsub hq).2)
  have hsfAt := (hsf p hp).contMDiffAt (hU.mem_nhds hp)
  have htfAt := (htf p hp).contMDiffAt (hU.mem_nhds hp)
  have hframe := minus_tensor_section_smooth_at E a b p (hsub hp) sf tf hsfAt htfAt
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ c p := by
    have hc0 := minus_chart_coordinate_smooth_at E a b p (hsub hp) σ
      ((hσ p hp).contMDiffAt (hU.mem_nhds hp))
    exact (((tensorCoordinateBasis.coord ij).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p hc0
  have hleib := tensor_connection_local_laws.2.2 E A (fun q => sf q ⊗ₜ[ℂ] tf q) c p
    (hframe.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) v
  have hd := tensor_connection_actual_decomposable.2 E A hC U hU sf tf hsf htf p hp v
  change tensorConnectionMinus E A (fun q => c q • (sf q ⊗ₜ[ℂ] tf q)) p v = _ at hleib
  rw [hd] at hleib
  exact hleib


private theorem plus_tensor_frame_term_coordinate (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (hp : p ∈ plusBase E a b) (v : TangentSpace (𝓡 4) p)
    (ij : Fin 2 × Fin 2) (c dc : ℂ) :
    plusEquiv E a b p hp
      (c • ((S4NativeSpinCovariantDerivative.spinConnectionPlus
        (fun q => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)) p v) ⊗ₜ[ℂ]
        ((fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) +
        ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)) ⊗ₜ[ℂ]
        (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) p v)) +
       dc • ((plusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
        (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2))) =
    c • tensorGammaPlus E A a b p v
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ] (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
    dc • ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ] (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := by
  rw [map_add, map_smul, map_smul, ← plus_tensor_frame_gamma E A a b p hp v ij.1 ij.2,
    plus_equiv_tmul]
  simp only [← (plusChart a).continuousLinearMapAt_apply_of_mem ℂ hp.1,
    ← (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hp.2,
    (plusChart a).continuousLinearMapAt_symmL hp.1,
    (fundamentalChart E b).continuousLinearMapAt_symmL hp.2]

private theorem minus_tensor_frame_term_coordinate (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a b p : S4) (hp : p ∈ minusBase E a b) (v : TangentSpace (𝓡 4) p)
    (ij : Fin 2 × Fin 2) (c dc : ℂ) :
    minusEquiv E a b p hp
      (c • ((S4NativeSpinCovariantDerivative.spinConnectionMinus
        (fun q => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)) p v) ⊗ₜ[ℂ]
        ((fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) +
        ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1)) ⊗ₜ[ℂ]
        (A (fun q => (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) p v)) +
       dc • ((minusChart a).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1) ⊗ₜ[ℂ]
        (fundamentalChart E b).symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.2))) =
    c • tensorGammaMinus E A a b p v
      ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ] (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
    dc • ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ] (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := by
  rw [map_add, map_smul, map_smul, ← minus_tensor_frame_gamma E A a b p hp v ij.1 ij.2,
    minus_equiv_tmul]
  simp only [← (minusChart a).continuousLinearMapAt_apply_of_mem ℂ hp.1,
    ← (fundamentalChart E b).continuousLinearMapAt_apply_of_mem ℂ hp.2,
    (minusChart a).continuousLinearMapAt_symmL hp.1,
    (fundamentalChart E b).continuousLinearMapAt_symmL hp.2]


theorem tensor_connection_any_chart :
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (a b:S4)(U:Set S4), IsOpen U → ∀ (hsub : U ⊆ plusBase E a b),
 ∀ (σ:(q:S4)→TwistedPlus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
 ∀ (p:S4)(hp:p∈U)(u:TangentSpace (𝓡 4) p),
 (plusEquiv E a b p (hsub hp)) (tensorConnectionPlus E A σ p u) =
 mvfderiv (𝓡 4) (fun q:S4 => ((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p u +
 (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (fun i j : Fin 2 => ((plusChart a).continuousLinearMapAt ℂ p
  (S4NativeSpinCovariantDerivative.spinConnectionPlus
    (fun q:S4 => (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p u)) i)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
 TensorProduct.mapL (ContinuousLinearMap.id ℂ H2) (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p u))) (((plusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2)) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (a b:S4)(U:Set S4), IsOpen U → ∀ (hsub : U ⊆ minusBase E a b),
 ∀ (σ:(q:S4)→TwistedMinus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
 ∀ (p:S4)(hp:p∈U)(u:TangentSpace (𝓡 4) p),
 (minusEquiv E a b p (hsub hp)) (tensorConnectionMinus E A σ p u) =
 mvfderiv (𝓡 4) (fun q:S4 => ((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p u +
 (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (fun i j : Fin 2 => ((minusChart a).continuousLinearMapAt ℂ p
  (S4NativeSpinCovariantDerivative.spinConnectionMinus
    (fun q:S4 => (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p u)) i)) (ContinuousLinearMap.id ℂ ASDSectors.SU2Model) +
 TensorProduct.mapL (ContinuousLinearMap.id ℂ H2) (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A b p u))) (((minusPretrivialization E a b) (Bundle.TotalSpace.mk' TensorModel p (σ p))).2)) := by
  constructor
  · intro E
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro A hC a b U hU hsub σ hσ p hp v
    let coord : S4 → TensorModel := fun q => ((plusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let c : (Fin 2 × Fin 2) → S4 → ℂ := fun ij q => tensorCoordinateBasis.coord ij (coord q)
    let sf : Fin 2 → (q : S4) → NativePlus q := fun i q =>
      (plusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)
    let tf : Fin 2 → (q : S4) → E.Fiber q := fun j q =>
      (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
    let g : (Fin 2 × Fin 2) → (q : S4) → TwistedPlus E q := fun ij q =>
      c ij q • (sf ij.1 q ⊗ₜ[ℂ] tf ij.2 q)
    have hσAt := (hσ p hp).contMDiffAt (hU.mem_nhds hp)
    have hcoord : MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel) coord p :=
      (plus_chart_coordinate_smooth_at E a b p (hsub hp) σ hσAt).mdifferentiableAt (by simp)
    have hg (ij : Fin 2 × Fin 2) : MDifferentiableAt (𝓡 4)
        ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (fun q => Bundle.TotalSpace.mk' TensorModel q (g ij q)) p :=
      (plus_tensor_frame_term_smooth_at E a b p (hsub hp) σ hσAt ij).mdifferentiableAt (by simp)
    have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ ij : Fin 2 × Fin 2, g ij) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := Finset.univ) (fun ij hij => hg ij))
    have hgerm : ∀ᶠ q in 𝓝 p, σ q = (∑ ij : Fin 2 × Fin 2, g ij) q := by
      filter_upwards [plus_tensor_section_frame_germ E a b p (hsub hp) σ] with q hq
      simpa only [g, c, coord, sf, tf, Finset.sum_apply] using hq
    have heq := (tensorConnectionPlus E A).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσAt.mdifferentiableAt (by simp)) hsum Filter.univ_mem hgerm
    have hterm (ij : Fin 2 × Fin 2) :
        plusEquiv E a b p (hsub hp) (tensorConnectionPlus E A (g ij) p v) =
          c ij p • tensorGammaPlus E A a b p v
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
          (mvfderiv (𝓡 4) (c ij) p v) •
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := by
      have ht := plus_tensor_frame_term_connection E A hC a b U hU hsub σ hσ p hp v ij
      change tensorConnectionPlus E A (g ij) p v = _ at ht
      rw [ht]
      exact plus_tensor_frame_term_coordinate E A a b p (hsub hp) v ij (c ij p)
        (mvfderiv (𝓡 4) (c ij) p v)
    change plusEquiv E a b p (hsub hp) (tensorConnectionPlus E A σ p v) =
      mvfderiv (𝓡 4) coord p v + tensorGammaPlus E A a b p v (coord p)
    rw [heq, plus_tensor_connection_sum E A g p hg Finset.univ]
    simp only [ContinuousLinearMap.sum_apply, map_sum]
    calc
      _ = ∑ ij : Fin 2 × Fin 2,
          (c ij p • tensorGammaPlus E A a b p v
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
           (mvfderiv (𝓡 4) (c ij) p v) •
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
        apply Finset.sum_congr rfl
        intro ij hij
        exact hterm ij
      _ = (∑ ij : Fin 2 × Fin 2, c ij p • tensorGammaPlus E A a b p v
          ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
           (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) +
          ∑ ij : Fin 2 × Fin 2, (mvfderiv (𝓡 4) (c ij) p v) •
          ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
           (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := Finset.sum_add_distrib
      _ = tensorGammaPlus E A a b p v (coord p) + mvfderiv (𝓡 4) coord p v := by
        rw [tensor_basis_linear_reconstruct, tensor_basis_derivative_reconstruct coord p hcoord v]
      _ = _ := add_comm _ _
  · intro E
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro A hC a b U hU hsub σ hσ p hp v
    let coord : S4 → TensorModel := fun q => ((minusPretrivialization E a b)
      (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
    let c : (Fin 2 × Fin 2) → S4 → ℂ := fun ij q => tensorCoordinateBasis.coord ij (coord q)
    let sf : Fin 2 → (q : S4) → NativeMinus q := fun i q =>
      (minusChart a).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) i)
    let tf : Fin 2 → (q : S4) → E.Fiber q := fun j q =>
      (fundamentalChart E b).symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
    let g : (Fin 2 × Fin 2) → (q : S4) → TwistedMinus E q := fun ij q =>
      c ij q • (sf ij.1 q ⊗ₜ[ℂ] tf ij.2 q)
    have hσAt := (hσ p hp).contMDiffAt (hU.mem_nhds hp)
    have hcoord : MDifferentiableAt (𝓡 4) 𝓘(ℝ, TensorModel) coord p :=
      (minus_chart_coordinate_smooth_at E a b p (hsub hp) σ hσAt).mdifferentiableAt (by simp)
    have hg (ij : Fin 2 × Fin 2) : MDifferentiableAt (𝓡 4)
        ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (fun q => Bundle.TotalSpace.mk' TensorModel q (g ij q)) p :=
      (minus_tensor_frame_term_smooth_at E a b p (hsub hp) σ hσAt ij).mdifferentiableAt (by simp)
    have hsum : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun q => Bundle.TotalSpace.mk' TensorModel q ((∑ ij : Fin 2 × Fin 2, g ij) q)) p := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (s := Finset.univ) (fun ij hij => hg ij))
    have hgerm : ∀ᶠ q in 𝓝 p, σ q = (∑ ij : Fin 2 × Fin 2, g ij) q := by
      filter_upwards [minus_tensor_section_frame_germ E a b p (hsub hp) σ] with q hq
      simpa only [g, c, coord, sf, tf, Finset.sum_apply] using hq
    have heq := (tensorConnectionMinus E A).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσAt.mdifferentiableAt (by simp)) hsum Filter.univ_mem hgerm
    have hterm (ij : Fin 2 × Fin 2) :
        minusEquiv E a b p (hsub hp) (tensorConnectionMinus E A (g ij) p v) =
          c ij p • tensorGammaMinus E A a b p v
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
          (mvfderiv (𝓡 4) (c ij) p v) •
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := by
      have ht := minus_tensor_frame_term_connection E A hC a b U hU hsub σ hσ p hp v ij
      change tensorConnectionMinus E A (g ij) p v = _ at ht
      rw [ht]
      exact minus_tensor_frame_term_coordinate E A a b p (hsub hp) v ij (c ij p)
        (mvfderiv (𝓡 4) (c ij) p v)
    change minusEquiv E a b p (hsub hp) (tensorConnectionMinus E A σ p v) =
      mvfderiv (𝓡 4) coord p v + tensorGammaMinus E A a b p v (coord p)
    rw [heq, minus_tensor_connection_sum E A g p hg Finset.univ]
    simp only [ContinuousLinearMap.sum_apply, map_sum]
    calc
      _ = ∑ ij : Fin 2 × Fin 2,
          (c ij p • tensorGammaMinus E A a b p v
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) +
           (mvfderiv (𝓡 4) (c ij) p v) •
            ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
             (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) := by
        apply Finset.sum_congr rfl
        intro ij hij
        exact hterm ij
      _ = (∑ ij : Fin 2 × Fin 2, c ij p • tensorGammaMinus E A a b p v
          ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
           (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2)) +
          ∑ ij : Fin 2 × Fin 2, (mvfderiv (𝓡 4) (c ij) p v) •
          ((EuclideanSpace.basisFun (Fin 2) ℂ) ij.1 ⊗ₜ[ℂ]
           (EuclideanSpace.basisFun (Fin 2) ℂ) ij.2) := Finset.sum_add_distrib
      _ = tensorGammaMinus E A a b p v (coord p) + mvfderiv (𝓡 4) coord p v := by
        rw [tensor_basis_linear_reconstruct, tensor_basis_derivative_reconstruct coord p hcoord v]
      _ = _ := add_comm _ _

run_cmd do let e ← IO.getStderr; e.putStrLn "B159:ANY_CHART_WHOLE_DRAFT:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative

-- Restore the original 142 instances for the appended full-contract audit context.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
