import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracDifferentialCurvatureTrace
import KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedCurvatureActualTensorAction

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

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

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareProjectedCurvature

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric

private abbrev S4 := S4StereographicMetric.S4
private abbrev SpinMatrix := S4ChiralCurvatureSelector.M
private abbrev GaugeModel := ASDSectors.SU2Model
private abbrev AmbientTensor := H4 ⊗[ℂ] GaugeModel

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B197:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fde527d02cf5_B197_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B197" then
    IO.FS.withFile "B197_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev projectedDirection (i : Fin 5) (p : S4) : TangentSpace (𝓡 4) p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private def projectedSmoothField (i : Fin 5) : S4NativeGlobalCurvature.SmoothField :=
  ⟨projectedDirection i, S4TwistedDiracSmooth.projected_constant_field_smooth
    (EuclideanSpace.single i (1 : ℝ))⟩

private def spinTensorMap : SpinMatrix →ₗ[ℂ] (AmbientTensor →ₗ[ℂ] AmbientTensor) where
  toFun := fun m => TensorProduct.map (Matrix.toEuclideanLin m) LinearMap.id
  map_add' m n := by rw [map_add, TensorProduct.map_add_left]
  map_smul' r m := by rw [map_smul, TensorProduct.map_smul_left, RingHom.id_apply]

private theorem spinTensorMap_one : spinTensorMap (1 : SpinMatrix) = LinearMap.id := by
  change TensorProduct.map (Matrix.toLpLin 2 2 (1 : SpinMatrix))
    (LinearMap.id : GaugeModel →ₗ[ℂ] GaugeModel) = _
  rw [Matrix.toLpLin_one, TensorProduct.map_id]

private theorem matrix_linear_product (m n : SpinMatrix) :
    (Matrix.toEuclideanLin (m * n) : H4 →ₗ[ℂ] H4) =
      (Matrix.toEuclideanLin m).comp (Matrix.toEuclideanLin n) :=
  Matrix.toLpLin_mul_same 2 m n

private theorem matrix_native_product_apply (m n : SpinMatrix) (z : H4) :
    Matrix.toEuclideanLin (m * n) z =
      S4NativeSpinBundles.act m (S4NativeSpinBundles.act n z) := by
  change Matrix.toLpLin 2 2 (m * n) z = _
  rw [Matrix.toLpLin_mul_same] <;>
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, S4ProjectorFrames.pact]

run_cmd recordBoundary "SPIN_MATRIX_MAP_END"

private theorem embed_doubleCliffordPlus
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p)
    (φ : E.Fiber p →ₗ[ℂ] GaugeModel) (z : TwistedPlus E p) :
    let embed : TwistedPlus E p →ₗ[ℂ] AmbientTensor :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ
    embed (S4TwistedClifford.twistedCliffordMinus E p v
        (S4TwistedClifford.twistedCliffordPlus E p w z)) =
      spinTensorMap (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w)
        (embed z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    rw [S4TwistedClifford.twisted_clifford_tmul.1, S4TwistedClifford.twisted_clifford_tmul.2]
    simp only [TensorProduct.map_tmul, spinTensorMap, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply]
    change ((S4NativeSpinBundles.nativeCliffordMinus p v
      (S4NativeSpinBundles.nativeCliffordPlus p w s) : H4) ⊗ₜ[ℂ] φ t) =
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v *
        S4NativeClifford.nativeClifford p w) (s : H4)) ⊗ₜ[ℂ] φ t
    apply congrArg (fun h : H4 => h ⊗ₜ[ℂ] φ t)
    rw [(S4NativeSpinBundles.nativeClifford_action_values p v).2,
      (S4NativeSpinBundles.nativeClifford_action_values p w).1]
    exact (matrix_native_product_apply (S4NativeClifford.nativeClifford p v)
      (S4NativeClifford.nativeClifford p w) (s : H4)).symm
  | add s t hs ht =>
    simp only [map_add, hs, ht]

private theorem embed_doubleCliffordMinus
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p)
    (φ : E.Fiber p →ₗ[ℂ] GaugeModel) (z : TwistedMinus E p) :
    let embed : TwistedMinus E p →ₗ[ℂ] AmbientTensor :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ
    embed (S4TwistedClifford.twistedCliffordPlus E p v
        (S4TwistedClifford.twistedCliffordMinus E p w z)) =
      spinTensorMap (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w)
        (embed z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    rw [S4TwistedClifford.twisted_clifford_tmul.2, S4TwistedClifford.twisted_clifford_tmul.1]
    simp only [TensorProduct.map_tmul, spinTensorMap, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply]
    change ((S4NativeSpinBundles.nativeCliffordPlus p v
      (S4NativeSpinBundles.nativeCliffordMinus p w s) : H4) ⊗ₜ[ℂ] φ t) =
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v *
        S4NativeClifford.nativeClifford p w) (s : H4)) ⊗ₜ[ℂ] φ t
    apply congrArg (fun h : H4 => h ⊗ₜ[ℂ] φ t)
    rw [(S4NativeSpinBundles.nativeClifford_action_values p v).1,
      (S4NativeSpinBundles.nativeClifford_action_values p w).2]
    exact (matrix_native_product_apply (S4NativeClifford.nativeClifford p v)
      (S4NativeClifford.nativeClifford p w) (s : H4)).symm
  | add s t hs ht =>
    simp only [map_add, hs, ht]

run_cmd recordBoundary "DOUBLE_CLIFFORD_EMBEDDING_END"

private theorem split_spin_gauge_action (m n : SpinMatrix)
    (g : GaugeModel →ₗ[ℂ] GaugeModel) (z : AmbientTensor) :
    spinTensorMap m ((spinTensorMap n + TensorProduct.map LinearMap.id g : AmbientTensor →ₗ[ℂ] AmbientTensor) z) =
      spinTensorMap (m * n) z + TensorProduct.map (Matrix.toEuclideanLin m) g z := by
  change TensorProduct.map (Matrix.toEuclideanLin m) LinearMap.id
      ((TensorProduct.map (Matrix.toEuclideanLin n) LinearMap.id + TensorProduct.map LinearMap.id g :
        AmbientTensor →ₗ[ℂ] AmbientTensor) z) =
    TensorProduct.map (Matrix.toEuclideanLin (m * n)) LinearMap.id z +
      TensorProduct.map (Matrix.toEuclideanLin m) g z
  rw [LinearMap.add_apply, map_add, TensorProduct.map_map, TensorProduct.map_map]
  simp only [LinearMap.id_comp, LinearMap.comp_id, ← matrix_linear_product]

private theorem projected_spin_action (p : S4) (z : AmbientTensor) :
    let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (projectedDirection i p)
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
      spinTensorMap ((c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p
        (projectedDirection i p) (projectedDirection j p)) z = (3 : ℂ) • z := by
  let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (projectedDirection i p)
  let T (i j : Fin 5) := (c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p
    (projectedDirection i p) (projectedDirection j p)
  have hNative : (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, T i j) = (3 : ℂ) • (1 : SpinMatrix) :=
    S4ProjectedFiniteSpinCurvatureContraction.projected_finite_spin_curvature_contraction p
  let eval : SpinMatrix →ₗ[ℂ] AmbientTensor :=
    (LinearMap.applyₗ (R := ℂ) z).comp spinTensorMap
  have hOne : eval (1 : SpinMatrix) = z := by
    change spinTensorMap (1 : SpinMatrix) z = z
    rw [spinTensorMap_one, LinearMap.id_apply]
  have h := congrArg (fun m : SpinMatrix => eval m) hNative
  simp only [map_smul, map_sum, hOne] at h
  exact h

private theorem projected_curvature_action_sum (p : S4) (z : AmbientTensor)
    (g : Fin 5 → Fin 5 → GaugeModel →ₗ[ℂ] GaugeModel) :
    let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (projectedDirection i p)
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
      spinTensorMap (c i * c j)
        ((spinTensorMap (S4ChiralCurvatureSelector.finiteCurvature p
          (projectedDirection i p) (projectedDirection j p)) +
          TensorProduct.map LinearMap.id (g i j) : AmbientTensor →ₗ[ℂ] AmbientTensor) z) =
      (3 : ℂ) • z + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
        TensorProduct.map (Matrix.toEuclideanLin (c i * c j)) (g i j) z := by
  dsimp only
  simp only [split_spin_gauge_action, Finset.sum_add_distrib, smul_add]
  rw [projected_spin_action p z]

run_cmd recordBoundary "PROJECTED_SPIN_AND_GAUGE_SUM_END"

theorem twistedDiracSquarePlus_projected_gauge_curvature :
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
  (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ q (X j q);
let H := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p
    (S4NativeProjectedConnection.projectedConnection (X j) p (X i p));
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedPlus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ;
let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (X i p);
let γ := fun (i : Fin 5) (q : S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q);
let F := fun i j : Fin 5 =>
  (mvfderiv (𝓡 4) (γ j) p (X i p)) - (mvfderiv (𝓡 4) (γ i) p (X j p)) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p) +
  γ i p * γ j p - γ j p * γ i p;
embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
  -(embed (∑ i : Fin 5, H i i)) + (3 : ℂ) • embed (σ p) +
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
  dsimp only
  intro hA hC σ hσ a p hp
  let X := projectedDirection
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let H (i j : Fin 5) := D (η j) p (X i p) -
    D σ p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p))
  let bracket (i j : Fin 5) := _root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p
  let R (i j : Fin 5) := D (η j) p (X i p) - D (η i) p (X j p) - D σ p (bracket i j)
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let embed : TwistedPlus E p →ₗ[ℂ] AmbientTensor :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype φ
  let c (i : Fin 5) := S4NativeClifford.nativeClifford p (X i p)
  let γ (i : Fin 5) (q : S4) := S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q)
  let F (i j : Fin 5) :=
    mvfderiv (𝓡 4) (γ j) p (X i p) - mvfderiv (𝓡 4) (γ i) p (X j p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p (bracket i j) +
      γ i p * γ j p - γ j p * γ i p
  let gauge (i j : Fin 5) := (S4NativeSpinBundles.matrixActionComplex (F i j)).toLinearMap
  let S (i j : Fin 5) := S4ChiralCurvatureSelector.finiteCurvature p (X i p) (X j p)
  let Q (i j : Fin 5) :=
    S4TwistedClifford.twistedCliffordMinus E p (X i p)
      (S4TwistedClifford.twistedCliffordPlus E p (X j p) (R i j))
  have hCurvature (i j : Fin 5) : embed (R i j) =
      (spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p)) :=
    S4TwistedCurvatureActualTensorAction.twistedPlusCurvature_actual_tensor_action
      E A hA hC (projectedSmoothField i) (projectedSmoothField j) σ hσ a p hp
  have hTerm (i j : Fin 5) : embed (Q i j) =
      spinTensorMap (c i * c j)
        ((spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p))) := by
    calc
      embed (Q i j) = spinTensorMap (c i * c j) (embed (R i j)) :=
        embed_doubleCliffordPlus E p (X i p) (X j p) φ (R i j)
      _ = _ := congrArg (fun z : AmbientTensor => spinTensorMap (c i * c j) z) (hCurvature i j)
  have hTrace :
      embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
        -(embed (∑ i : Fin 5, H i i)) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, embed (Q i j) := by
    have h := congrArg (fun z : TwistedPlus E p => embed z)
      (S4TwistedDiracDifferentialCurvatureTrace.diracMinus_diracPlus_actualCurvatureTrace E A hA hC σ hσ p)
    change embed (S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p) =
      embed (-(∑ i : Fin 5, H i i) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Q i j) at h
    simpa only [map_add, map_neg, map_smul, map_sum] using h
  have hSum : (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
      spinTensorMap (c i * c j)
        ((spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p))) =
      (3 : ℂ) • embed (σ p) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
        TensorProduct.map (Matrix.toEuclideanLin (c i * c j)) (gauge i j) (embed (σ p)) :=
    projected_curvature_action_sum p (embed (σ p)) gauge
  simp_rw [hTerm] at hTrace
  rw [hSum, ← add_assoc] at hTrace
  exact hTrace

run_cmd recordBoundary "PLUS_DIRAC_SQUARE_END"

theorem twistedDiracSquareMinus_projected_gauge_curvature :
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
  (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ q (X j q);
let H := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p
    (S4NativeProjectedConnection.projectedConnection (X j) p (X i p));
let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap;
let embed : TwistedMinus E p →ₗ[ℂ] (S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ;
let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (X i p);
let γ := fun (i : Fin 5) (q : S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q);
let F := fun i j : Fin 5 =>
  (mvfderiv (𝓡 4) (γ j) p (X i p)) - (mvfderiv (𝓡 4) (γ i) p (X j p)) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p) +
  γ i p * γ j p - γ j p * γ i p;
embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
  -(embed (∑ i : Fin 5, H i i)) + (3 : ℂ) • embed (σ p) +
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
  dsimp only
  intro hA hC σ hσ a p hp
  let X := projectedDirection
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let H (i j : Fin 5) := D (η j) p (X i p) -
    D σ p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p))
  let bracket (i j : Fin 5) := _root_.VectorField.mlieBracket (𝓡 4) (X i) (X j) p
  let R (i j : Fin 5) := D (η j) p (X i p) - D (η i) p (X j p) - D σ p (bracket i j)
  let φ := ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p).toLinearMap
  let embed : TwistedMinus E p →ₗ[ℂ] AmbientTensor :=
    TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype φ
  let c (i : Fin 5) := S4NativeClifford.nativeClifford p (X i p)
  let γ (i : Fin 5) (q : S4) := S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X i q)
  let F (i j : Fin 5) :=
    mvfderiv (𝓡 4) (γ j) p (X i p) - mvfderiv (𝓡 4) (γ i) p (X j p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p (bracket i j) +
      γ i p * γ j p - γ j p * γ i p
  let gauge (i j : Fin 5) := (S4NativeSpinBundles.matrixActionComplex (F i j)).toLinearMap
  let S (i j : Fin 5) := S4ChiralCurvatureSelector.finiteCurvature p (X i p) (X j p)
  let Q (i j : Fin 5) :=
    S4TwistedClifford.twistedCliffordPlus E p (X i p)
      (S4TwistedClifford.twistedCliffordMinus E p (X j p) (R i j))
  have hCurvature (i j : Fin 5) : embed (R i j) =
      (spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p)) :=
    S4TwistedCurvatureActualTensorAction.twistedMinusCurvature_actual_tensor_action
      E A hA hC (projectedSmoothField i) (projectedSmoothField j) σ hσ a p hp
  have hTerm (i j : Fin 5) : embed (Q i j) =
      spinTensorMap (c i * c j)
        ((spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p))) := by
    calc
      embed (Q i j) = spinTensorMap (c i * c j) (embed (R i j)) :=
        embed_doubleCliffordMinus E p (X i p) (X j p) φ (R i j)
      _ = _ := congrArg (fun z : AmbientTensor => spinTensorMap (c i * c j) z) (hCurvature i j)
  have hTrace :
      embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
        -(embed (∑ i : Fin 5, H i i)) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, embed (Q i j) := by
    have h := congrArg (fun z : TwistedMinus E p => embed z)
      (S4TwistedDiracDifferentialCurvatureTrace.diracPlus_diracMinus_actualCurvatureTrace E A hA hC σ hσ p)
    change embed (S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p) =
      embed (-(∑ i : Fin 5, H i i) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Q i j) at h
    simpa only [map_add, map_neg, map_smul, map_sum] using h
  have hSum : (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
      spinTensorMap (c i * c j)
        ((spinTensorMap (S i j) + TensorProduct.map LinearMap.id (gauge i j) :
          AmbientTensor →ₗ[ℂ] AmbientTensor) (embed (σ p))) =
      (3 : ℂ) • embed (σ p) + (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
        TensorProduct.map (Matrix.toEuclideanLin (c i * c j)) (gauge i j) (embed (σ p)) :=
    projected_curvature_action_sum p (embed (σ p)) gauge
  simp_rw [hTerm] at hTrace
  rw [hSum, ← add_assoc] at hTrace
  exact hTrace

run_cmd recordBoundary "MINUS_DIRAC_SQUARE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareProjectedCurvature
