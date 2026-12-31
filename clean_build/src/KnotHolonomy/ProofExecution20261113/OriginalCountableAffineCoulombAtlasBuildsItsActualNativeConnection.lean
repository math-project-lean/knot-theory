import KnotHolonomy.ProofExecution20261113.NativeSU2ConnectionFromSameFundamentalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeASDWindowHasItsActualClassicalCurvature

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Filter MeasureTheory Matrix Bundle Manifold
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

universe u

private def ExpectedActualType0 : Prop := (
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    
   (∀ i x, p i (f i x) = x ∧ f i (p i x) = x) ∧
    (∀ i, IsOpen (U i)) ∧ ∀ i j, IsOpen (W i j)
)

private def ExpectedActualType1 : Prop := (
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    (∀ i, 0 < s i) →
    
   (⋃ i, U i) = Set.univ →
      ∃ indexAt : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ι, ∀ y, p (indexAt y) y ∈ Q (indexAt y) ∧ y ∈ U (indexAt y)
)

private def ExpectedActualType2 : Prop := (
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    let T := fun i j x => p j (f i x)
    (∀ i, 0 < s i) →
    
    ∀ i j y, (y ∈ U i ∩ U j ↔ p i y ∈ W i j) ∧
      T i j (p i y) = p j y ∧ f j (T i j (p i y)) = y
)

private def ExpectedActualType3 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    ∀ (H : ι → ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    let h := fun i j x => H i j (p i x)
    let T := fun i j x => p j (f i x)
    (∀ i, 0 < s i) →
    (∀ i x, x ∈ Q i → H i i x = 1) →
    (∀ i j x, x ∈ W i j → H i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i j k x, x ∈ W i j → T i j x ∈ W j k → x ∈ W i k →
      H i j x * H j k (T i j x) = H i k x) →
    
    (∀ i x, x ∈ U i → h i i x = 1) ∧
    (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x)
)

private def ExpectedActualType4 : Prop := (
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    ∀ (H : ι → ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    let h := fun i j x => H i j (p i x)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    
    (∀ i j, ContDiffOn ℝ ∞ (H i j) (W i j)) →
    ∀ i j (a b : Fin 2), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x => h i j x a b) (U i ∩ U j)
)

private def ExpectedActualType5 : Prop := (
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let B := fun i k y => (s i)⁻¹ • C i k (p i y)
    let coeff := fun i (a b : Fin 2) (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
      ∑ k : Fin 4, v k • (KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) a b
    let I := 𝓘(ℝ, E)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    ∃ aForm : ι → Fin 2 → Fin 2 → (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → TangentSpace I y →L[ℝ] ℂ,
    (∀ i a b (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I y), aForm i a b y v = coeff i a b y v) ∧ (∀ i a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, aForm i a b y⟩ :
        Bundle.TotalSpace (E →L[ℝ] ℂ) (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => TangentSpace I y →L[ℝ] ℂ))) (U i))
)

private def ExpectedActualType6 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    ∀ (H : ι → ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    let h := fun i j x => H i j (p i x)
    let T := fun i j x => p j (f i x)
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let B := fun i k y => (s i)⁻¹ • C i k (p i y)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    (∀ i j, ContDiffOn ℝ ∞ (H i j) (W i j)) →
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    ∀ (DH : ι → ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    (∀ i j k x, x ∈ W i j → KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (H i j) k x = DH i j k x) →
    (∀ i j k x, x ∈ W i j →
      DH i j k x = H i j x * ((s i / s j) • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C j k (T i j x))) -
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x) * H i j x) →
    
    ∀ i j k y, y ∈ U i → y ∈ U j →
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (h i j) k y = (s i)⁻¹ • DH i j k (p i y) ∧
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (h i j) k y =
        h i j y * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B j k y) - KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y) * h i j y
)

private def ExpectedActualType7 : Prop := (
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let B := fun i k y => (s i)⁻¹ • C i k (p i y)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    ∀ i y, y ∈ U i → ∀ k l : Fin 4,
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
        (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y))
        (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) j) k l y =
      (s i)⁻¹ ^ 2 • KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
        (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x))
        (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) j) k l (p i y)
)

private def ExpectedActualType8 : Prop := (
  let M := Matrix (Fin 2) (Fin 2) ℂ
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    ∀ (H : ι → ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    let h := fun i j x => H i j (p i x)
    let T := fun i j x => p j (f i x)
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    (∀ i j, ContDiffOn ℝ ∞ (H i j) (W i j)) →
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    ∀ (DH : ι → ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    (∀ i j k x, x ∈ W i j → KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (H i j) k x = DH i j k x) →
    (∀ i j k x, x ∈ W i j →
      DH i j k x = H i j x * ((s i / s j) • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C j k (T i j x))) -
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x) * H i j x) →
    
    ∀ i j y (v : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), y ∈ U i → y ∈ U j →
      (fderiv ℝ (h i j) y) v =
        ∑ k : Fin 4, v k • ((s i)⁻¹ • DH i j k (p i y))
)

private def ExpectedActualType9 : Prop := (
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let B := fun i k y => (s i)⁻¹ • C i k (p i y)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    let Fq := fun i => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
      (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x)) j)
    let Fp := fun i => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
      (fun k x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k x)) (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k x)) j)
    (∀ i x, x ∈ Q i → ∀ p : Fin 6,
      Fq i (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst p) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond p) x +
      Fq i (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) x = 0) →
    ∀ i y, y ∈ U i → ∀ p : Fin 6,
      Fp i (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst p) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond p) y +
      Fp i (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair p)) y = 0
)

private def ExpectedActualType10 : Prop := (
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
  let M := Matrix (Fin 2) (Fin 2) ℂ
  ∀ (ι : Type u) [Countable ι] (c : ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ι → ℝ) (Q : ι → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let f := fun i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c i + s i • x
    let p := fun i (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (s i)⁻¹ • (y - c i)
    let U := fun i => f i '' Q i
    let W := fun i j => Q i ∩ f i ⁻¹' U j
    ∀ (H : ι → ι → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    let h := fun i j x => H i j (p i x)
    let T := fun i j x => p j (f i x)
    ∀ (C : ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let B := fun i k y => (s i)⁻¹ • C i k (p i y)
    let coeff := fun i (a b : Fin 2) (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
      ∑ k : Fin 4, v k • (KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (B i k y)) a b
    
    let I := 𝓘(ℝ, E)
    (∀ i, 0 < s i) →
    (∀ i, IsOpen (Q i)) →
    (⋃ i, U i) = Set.univ →
    (∀ i x, x ∈ Q i → H i i x = 1) →
    (∀ i j x, x ∈ W i j → H i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i j k x, x ∈ W i j → T i j x ∈ W j k → x ∈ W i k →
      H i j x * H j k (T i j x) = H i k x) →
    (∀ i j, ContDiffOn ℝ ∞ (H i j) (W i j)) →
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (Q i)) →
    ∀ (DH : ι → ι → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → M),
    (∀ i j k x, x ∈ W i j → KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (H i j) k x = DH i j k x) →
    (∀ i j k x, x ∈ W i j →
      DH i j k x = H i j x * ((s i / s j) • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C j k (T i j x))) -
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (C i k x) * H i j x) →
    
    ∃ indexAt : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ι, (∀ x, x ∈ U (indexAt x)) ∧
    ∃ aForm : ι → Fin 2 → Fin 2 → (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → TangentSpace I y →L[ℝ] ℂ,
    let form := fun (i : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x) =>
      Matrix.of (fun a b : Fin 2 => aForm i a b x v)
    (∀ i a b (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I y), aForm i a b y v = coeff i a b y v) ∧ (∀ i a b, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, aForm i a b y⟩ :
        Bundle.TotalSpace (E →L[ℝ] ℂ) (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => TangentSpace I y →L[ℝ] ℂ))) (U i)) ∧ (∀ (i j : ι) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ U i → x ∈ U j → ∀ v : TangentSpace I x,
      Matrix.of (fun a b : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => h i j y a b) x v)) =
          h i j x * form j x v - form i x v * h i j x) ∧
    ∃ (Zℝ : VectorBundleCore ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι) (Zℂ : VectorBundleCore ℂ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 F ι),
    Zℝ.baseSet = U ∧ Zℂ.baseSet = U ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j x (v : F), Zℂ.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) ∧
    (∀ i j x (v : F), Zℝ.coordChange i j x v = Zℂ.coordChange i j x v) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
    ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞, ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
      Δ ≠ 0 ∧
      (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
        ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → ∀ v w : F,
        inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
        Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
      ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4,
        N.Fiber = Zℝ.Fiber ∧
        HEq N.totalTopology Zℝ.toTopologicalSpace ∧
        HEq N.fiberBundle Zℝ.fiberBundle ∧
        HEq N.realVectorBundle Zℝ.vectorBundle ∧
        HEq N.complexVectorBundle Zℂ.vectorBundle ∧
        (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
        (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
        (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
        (∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, HEq (N.determinant x) Δ) ∧
        ∃ A : CovariantDerivative I F N.Fiber,
          CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
          (∀ (f : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℂ) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → N.Fiber x),
            ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
            ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
              (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
            ∀ (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (v : TangentSpace I x),
              A (fun y => f y • σ y) x v =
                f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
          (letI : Zℝ.IsContMDiff I ∞ := sm;
           letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedAddCommGroup (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedAddCommGroup F);
           letI : ∀ x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4, NormedSpace ℝ (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedSpace ℝ F);
           ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
             HEq A AZ ∧
             CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
             ∀ (i : ι) (σ : (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) → Zℝ.Fiber x) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), x ∈ U i →
               MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                 (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
               ∀ v : TangentSpace I x,
                 ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                   (show F from fderiv ℝ
                     (fun y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                   Matrix.toEuclideanLin (form i x v)
                     (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2))
)


open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open NativeSU2ConnectionFromSameFundamentalCocycle (same_fundamental_cocycle_builds_native_SU2_connection)

private abbrev E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4

private def toPhysical (c : E4) (s : ℝ) (x : E4) : E4 := c + s • x

private def fromPhysical (c : E4) (s : ℝ) (y : E4) : E4 := s⁻¹ • (y - c)

private theorem from_to (c : E4) {s : ℝ} (hs : s ≠ 0) (x : E4) :
    fromPhysical c s (toPhysical c s x) = x := by
  rw [fromPhysical, toPhysical, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem to_from (c : E4) {s : ℝ} (hs : s ≠ 0) (y : E4) :
    toPhysical c s (fromPhysical c s y) = y := by
  rw [toPhysical, fromPhysical, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

private theorem mem_physical_image {c : E4} {s : ℝ} (hs : s ≠ 0) {Q : Set E4} {y : E4} :
    y ∈ toPhysical c s '' Q ↔ fromPhysical c s y ∈ Q := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [from_to c hs]
  · intro hy
    exact ⟨fromPhysical c s y, hy, to_from c hs y⟩

private theorem physical_open {c : E4} {s : ℝ} (hs : s ≠ 0) {Q : Set E4}
    (hQ : IsOpen Q) : IsOpen (toPhysical c s '' Q) := by
  let e : E4 ≃ₜ E4 := (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft c)
  change IsOpen (e '' Q)
  exact e.isOpenMap Q hQ

private theorem fromPhysical_smooth (c : E4) (s : ℝ) :
    ContDiff ℝ ∞ (fromPhysical c s) := by
  unfold fromPhysical
  fun_prop

private theorem physical_overlap_mem {ι : Type u} {c : ι → E4} {s : ι → ℝ} {Q : ι → Set E4}
    (hs : ∀ i, 0 < s i) (i j : ι) (y : E4) :
    y ∈ toPhysical (c i) (s i) '' Q i ∩ toPhysical (c j) (s j) '' Q j ↔
      fromPhysical (c i) (s i) y ∈ Q i ∩
        toPhysical (c i) (s i) ⁻¹' (toPhysical (c j) (s j) '' Q j) := by
  change (y ∈ toPhysical (c i) (s i) '' Q i ∧ y ∈ toPhysical (c j) (s j) '' Q j) ↔
    (fromPhysical (c i) (s i) y ∈ Q i ∧
      toPhysical (c i) (s i) (fromPhysical (c i) (s i) y) ∈ toPhysical (c j) (s j) '' Q j)
  rw [to_from (c i) (hs i).ne', mem_physical_image (hs i).ne']

theorem the_actual_countable_affine_cover_keeps_its_two_coordinate_inverses :
    ExpectedActualType0 := by
  intro ι _ c s Q f p U W hs hQ
  have hU (i : ι) : IsOpen (U i) := physical_open (hs i).ne' (hQ i)
  refine ⟨fun i x => ⟨from_to (c i) (hs i).ne' x, to_from (c i) (hs i).ne' x⟩, hU, ?_⟩
  intro i j
  have hf : Continuous (f i) := by dsimp only [f]; fun_prop
  exact (hQ i).inter ((hU j).preimage hf)

theorem the_actual_countable_affine_cover_chooses_a_containing_actual_index :
    ExpectedActualType1 := by
  intro ι _ c s Q f p U hs hCover
  have h (y : E4) : ∃ i, y ∈ U i := Set.mem_iUnion.mp (hCover ▸ Set.mem_univ y)
  choose indexAt hAt using h
  exact ⟨indexAt, fun y => ⟨(mem_physical_image (hs (indexAt y)).ne').mp (hAt y), hAt y⟩⟩

theorem the_actual_countable_overlap_has_its_same_two_physical_points :
    ExpectedActualType2 := by
  intro ι _ c s Q f p U W T hs i j y
  have hi : f i (p i y) = y := to_from (c i) (hs i).ne' y
  have hj : f j (p j y) = y := to_from (c j) (hs j).ne' y
  have ht : T i j (p i y) = p j y := by change p j (f i (p i y)) = _; rw [hi]
  exact ⟨physical_overlap_mem hs i j y, ht, by rw [ht, hj]⟩

theorem the_actual_countable_affine_cocycle_keeps_its_literal_physical_values :
    ExpectedActualType3 := by
  intro ι _ c s Q f p U W H h T hs hid hSU hmul
  have hMem (i j : ι) (x : E4) (hi : x ∈ U i) (hj : x ∈ U j) : p i x ∈ W i j :=
    (physical_overlap_mem hs i j x).mp ⟨hi, hj⟩
  refine ⟨fun i x hx => hid i (p i x) ((mem_physical_image (hs i).ne').mp hx),
    fun i j x hi hj => hSU i j (p i x) (hMem i j x hi hj), ?_⟩
  intro i j k x hi hj hk
  have ht : T i j (p i x) = p j x := by
    change p j (f i (p i x)) = _
    rw [show f i (p i x) = x from to_from (c i) (hs i).ne' x]
  change H i j (p i x) * H j k (p j x) = H i k (p i x)
  rw [← ht]
  exact hmul i j k (p i x) (hMem i j x hi hj) (by rw [ht]; exact hMem j k x hj hk)
    (hMem i k x hi hk)

private def matrixEntry (a b : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem physical_transition_smooth {ι : Type u} {c : ι → E4} {s : ι → ℝ}
    {Q : ι → Set E4} {H : ι → ι → E4 → Matrix2}
    (hs : ∀ i, 0 < s i)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j)
      (Q i ∩ toPhysical (c i) (s i) ⁻¹' (toPhysical (c j) (s j) '' Q j))) (i j : ι) :
    ContDiffOn ℝ ∞ (H i j ∘ fromPhysical (c i) (s i))
      (toPhysical (c i) (s i) '' Q i ∩ toPhysical (c j) (s j) '' Q j) :=
  (hH i j).comp (fromPhysical_smooth (c i) (s i)).contDiffOn
    (fun y hy => (physical_overlap_mem hs i j y).mp hy)

theorem the_actual_countable_overlap_has_its_smooth_physical_entries :
    ExpectedActualType4 := by
  intro ι _ c s Q f p U W H h hs _hQ hH i j a b
  exact ((matrixEntry a b).contDiff.comp_contDiffOn
    (physical_transition_smooth hs hH i j)).contMDiffOn

private def colorRead : V →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixRead
      map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
      map_smul' := fun r v => by
        ext i j
        let b := EuclideanSpace.basisFun (Fin 2) ℂ
        change ((r • ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model v) (b j)) i =
          r • ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model v) (b j)) i
        rw [_root_.smul_apply, PiLp.smul_apply] }

private theorem colorRead_smul (r : ℝ) (v : V) : matrixRead (r • v) = r • matrixRead v :=
  map_smul colorRead r v

private def coefficientForm (k : Fin 4) : ℂ →L[ℝ] (E4 →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ E4 ℂ (PiLp.proj 2 (fun _ : Fin 4 => ℝ) k)

private theorem form_inCoordinates (x₀ x : E4) (L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) ℂ (fun _ : E4 => ℂ)
      x₀ x x₀ x L = (@id (E4 →L[ℝ] ℂ) L) := by
  have hx : x ∈ (tangentBundleCore 𝓘(ℝ, E) E4).baseSet (achart E x₀) := by
    change x ∈ (chartAt E x₀).source
    simp
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization E4 ℂ).continuousLinearMapAt ℝ x ∘SL
    (L ∘SL (trivializationAt E (tangentBundleCore 𝓘(ℝ, E) E4).Fiber x₀).symmL ℝ x) = L
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    (tangentBundleCore 𝓘(ℝ, E) E4).trivializationAt_symmL hx]
  change L ∘SL (tangentBundleCore 𝓘(ℝ, E) E4).coordChange (achart E x₀) (achart E x) x = L
  rw [tangentBundleCore_coordChange_model_space]
  ext v
  rfl

private theorem form_smooth_of_coefficients {S : Set E4} {a : E4 → E4 →L[ℝ] ℂ}
    (h : ContDiffOn ℝ ∞ a S) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, a y⟩ : Bundle.TotalSpace (E →L[ℝ] ℂ)
        (fun x : E4 => TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ))) S := by
  intro x hx
  apply (contMDiffWithinAt_hom_bundle _).mpr
  refine ⟨contMDiffWithinAt_id, ?_⟩
  have hEq : (fun y : E4 => ContinuousLinearMap.inCoordinates E
      (TangentSpace 𝓘(ℝ, E)) ℂ (fun _ : E4 => ℂ) x y x y (a y)) = a :=
    funext fun y => form_inCoordinates x y (a y)
  change ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] ℂ) ∞
    (fun y : E4 => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
      ℂ (fun _ : E4 => ℂ) x y x y (a y)) S x
  rw [hEq]
  exact h.contMDiffOn x hx

theorem the_actual_countable_affine_color_fields_have_their_smooth_physical_forms :
    ExpectedActualType5 := by
  intro ι _ c s Q f p U C B coeff I hs _hQ hC
  let aForm (i : ι) (a b : Fin 2) (y : E4) : E4 →L[ℝ] ℂ :=
    ∑ k : Fin 4, coefficientForm k (matrixRead (B i k y) a b)
  refine ⟨aForm, ?_, ?_⟩
  · intro i a b y v
    let w : E4 := v
    change (∑ k : Fin 4, coefficientForm k (matrixRead (B i k y) a b)) w =
      ∑ k : Fin 4, w k • matrixRead (B i k y) a b
    rw [_root_.sum_apply]
    rfl
  · intro i a b
    apply form_smooth_of_coefficients
    apply ContDiffOn.sum
    intro k _
    have hCi : ContDiffOn ℝ ∞ (fun y => C i k (p i y)) (U i) :=
      (hC i k).comp (fromPhysical_smooth (c i) (s i)).contDiffOn
        (fun y hy => (mem_physical_image (hs i).ne').mp hy)
    have hBi : ContDiffOn ℝ ∞ (B i k) (U i) := by
      change ContDiffOn ℝ ∞ ((fun _ : E4 => (s i)⁻¹) • (fun y => C i k (p i y))) (U i)
      exact contDiffOn_const.smul hCi
    exact (coefficientForm k).contDiff.comp_contDiffOn
      ((matrixEntry a b).contDiff.comp_contDiffOn (colorRead.contDiff.comp_contDiffOn hBi))

private theorem hasFDerivAt_fromPhysical (c : E4) (s : ℝ) (y : E4) :
    HasFDerivAt (fromPhysical c s) (s⁻¹ • ContinuousLinearMap.id ℝ E4) y :=
  ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).const_smul s⁻¹

private theorem derivative_fromPhysical {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E4 → G} {c : E4} {s : ℝ} {y : E4}
    (hg : DifferentiableAt ℝ g (fromPhysical c s y)) (v : E4) :
    fderiv ℝ (g ∘ fromPhysical c s) y v = s⁻¹ • fderiv ℝ g (fromPhysical c s y) v := by
  rw [(hg.hasFDerivAt.comp y (hasFDerivAt_fromPhysical c s y)).fderiv]
  exact map_smul (fderiv ℝ g (fromPhysical c s y)) _ v

private theorem overlap_directional {ι : Type u} {c : ι → E4} {s : ι → ℝ} {Q : ι → Set E4}
    {H : ι → ι → E4 → Matrix2} (hs : ∀ i, 0 < s i) (hQ : ∀ i, IsOpen (Q i))
    (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j)
      (Q i ∩ toPhysical (c i) (s i) ⁻¹' (toPhysical (c j) (s j) '' Q j)))
    (i j : ι) (y : E4) (hi : y ∈ toPhysical (c i) (s i) '' Q i) (hj : y ∈ toPhysical (c j) (s j) '' Q j)
    (v : E4) :
    fderiv ℝ (H i j ∘ fromPhysical (c i) (s i)) y v =
      (s i)⁻¹ • fderiv ℝ (H i j) (fromPhysical (c i) (s i) y) v := by
  have hx := (physical_overlap_mem hs i j y).mp ⟨hi, hj⟩
  have hf : Continuous (toPhysical (c i) (s i)) := by unfold toPhysical; fun_prop
  have hW := (hQ i).inter ((physical_open (c := c j) (hs j).ne' (hQ j)).preimage hf)
  exact derivative_fromPhysical (((hH i j).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) v

theorem the_actual_countable_affine_overlap_keeps_its_same_physical_derivative_row :
    ExpectedActualType6 := by
  intro ι _ c s Q f p U W H h T C B hs hQ hH _hC DH hRead hEquation i j k y hi hj
  have hx := (physical_overlap_mem hs i j y).mp ⟨hi, hj⟩
  have ht : T i j (p i y) = p j y := by
    change p j (f i (p i y)) = _
    rw [show f i (p i y) = y from to_from (c i) (hs i).ne' y]
  have hD : derivativeRow (h i j) k y = (s i)⁻¹ • DH i j k (p i y) := by
    change fderiv ℝ (H i j ∘ fromPhysical (c i) (s i)) y (S4StereographicMetric.basis k) = _
    rw [overlap_directional hs hQ hH i j y hi hj]
    exact congrArg ((s i)⁻¹ • ·) (hRead i j k (p i y) hx)
  refine ⟨hD, ?_⟩
  rw [hD, hEquation i j k (p i y) hx, ht]
  change (s i)⁻¹ • (H i j (p i y) * ((s i / s j) • matrixRead (C j k (p j y))) -
    matrixRead (C i k (p i y)) * H i j (p i y)) =
    H i j (p i y) * matrixRead ((s j)⁻¹ • C j k (p j y)) -
      matrixRead ((s i)⁻¹ • C i k (p i y)) * H i j (p i y)
  rw [colorRead_smul, colorRead_smul, smul_sub, Matrix.smul_mul, ← Matrix.mul_smul, smul_smul]
  congr 2
  field_simp [(hs i).ne']

theorem the_actual_countable_affine_curvature_has_its_same_physical_scaling :
    ExpectedActualType7 := by
  intro ι _ c s Q f p U C B hs hQ hC i y hy k l
  have hx : p i y ∈ Q i := (mem_physical_image (hs i).ne').mp hy
  have hVal (k : Fin 4) : matrixRead (B i k y) = (s i)⁻¹ • matrixRead (C i k (p i y)) :=
    colorRead_smul _ _
  have hRow (j k : Fin 4) :
      derivativeRow (fun y => matrixRead (B i k y)) j y =
        (s i)⁻¹ ^ 2 • derivativeRow (fun x => matrixRead (C i k x)) j (p i y) := by
    let g : E4 → Matrix2 := fun x => matrixRead (C i k x)
    have hgSmooth : ContDiffOn ℝ ∞ g (Q i) := colorRead.contDiff.comp_contDiffOn (hC i k)
    have hg : DifferentiableAt ℝ g (p i y) :=
      (hgSmooth.contDiffAt ((hQ i).mem_nhds hx)).differentiableAt (by simp)
    have he : (fun y => matrixRead (B i k y)) = (s i)⁻¹ • (g ∘ p i) :=
      funext fun x => colorRead_smul _ _
    rw [he]
    have hp : HasFDerivAt (p i) ((s i)⁻¹ • ContinuousLinearMap.id ℝ E4) y :=
      hasFDerivAt_fromPhysical (c i) (s i) y
    have hd := congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis j))
      ((hg.hasFDerivAt.comp y hp).const_smul (s i)⁻¹).fderiv
    change fderiv ℝ ((s i)⁻¹ • (g ∘ p i)) y (S4StereographicMetric.basis j) =
      (s i)⁻¹ • fderiv ℝ g (p i y) ((s i)⁻¹ • S4StereographicMetric.basis j) at hd
    change fderiv ℝ ((s i)⁻¹ • (g ∘ p i)) y (S4StereographicMetric.basis j) =
      (s i)⁻¹ ^ 2 • fderiv ℝ g (p i y) (S4StereographicMetric.basis j)
    rw [hd, map_smul, smul_smul, pow_two]
  simp only [nativeMatrixCurvature, hRow, hVal, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, pow_two, smul_add, smul_sub]

private theorem basis_expands (v : E4) : (∑ k : Fin 4, v k • S4StereographicMetric.basis k) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

theorem the_actual_countable_overlap_reads_its_same_derivative_on_every_tangent_vector :
    ExpectedActualType8 := by
  intro ι _ c s Q f p U W H h T C hs hQ hH hC DH hRead hEquation i j y v hi hj
  have hD (k : Fin 4) := (the_actual_countable_affine_overlap_keeps_its_same_physical_derivative_row
    ι c s Q H C hs hQ hH hC DH hRead hEquation i j k y hi hj).1
  calc
    fderiv ℝ (h i j) y v =
        fderiv ℝ (h i j) y (∑ k : Fin 4, v k • S4StereographicMetric.basis k) :=
      congrArg (fderiv ℝ (h i j) y) (basis_expands v).symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (v k • ·) (hD k)

open ASDGeometry (pairFirst pairSecond complementaryPair)

theorem the_actual_countable_affine_curvature_keeps_its_same_asd_rows :
    ExpectedActualType9 := by
  intro ι _ c s Q f p U C B hs hQ hC Fq Fp hAsd i y hy q
  have hscale (k l : Fin 4) : Fp i k l y = (s i)⁻¹ ^ 2 • Fq i k l (p i y) :=
    the_actual_countable_affine_curvature_has_its_same_physical_scaling ι c s Q C hs hQ hC i y hy k l
  rw [hscale, hscale, ← smul_add, hAsd i (p i y) ((mem_physical_image (hs i).ne').mp hy) q, smul_zero]

private theorem manifold_matrix_derivative {g : E4 → Matrix2} {x : E4}
    (hg : DifferentiableAt ℝ g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    Matrix.of (fun a b : Fin 2 =>
      (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => g y a b) x v)) = fderiv ℝ g x v := by
  ext a b
  rw [Matrix.of_apply, mfderiv_eq_fderiv]
  change fderiv ℝ (fun y => g y a b) x v = (fderiv ℝ g x v) a b
  have hentry := ((matrixEntry a b).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => g y a b) x = _ at hentry
  rw [hentry]
  rfl

theorem the_actual_countable_affine_forms_supply_the_same_native_su2_connection :
    ExpectedActualType10 := by
  intro ι _ c s Q f p U W H h T C B coeff I hs hQ hCover hId hSU hMul hH hC DH hRead hEquation
  have hU (i : ι) : IsOpen (U i) := physical_open (hs i).ne' (hQ i)
  obtain ⟨indexAt, hIndex⟩ :=
    the_actual_countable_affine_cover_chooses_a_containing_actual_index ι c s Q hs hCover
  obtain ⟨hDiag, hGroup, hTriple⟩ :=
    the_actual_countable_affine_cocycle_keeps_its_literal_physical_values ι c s Q H hs hId hSU hMul
  have hEntry :=
    the_actual_countable_overlap_has_its_smooth_physical_entries ι c s Q H hs hQ hH
  obtain ⟨aForm, hExact, hSmooth⟩ :=
    the_actual_countable_affine_color_fields_have_their_smooth_physical_forms ι c s Q C hs hQ hC
  let form (i : ι) (x : E4) (v : TangentSpace I x) : Matrix2 :=
    Matrix.of (fun a b => aForm i a b x v)
  have hForm (i : ι) (x : E4) (v : TangentSpace I x) :
      form i x v = ∑ k : Fin 4, (show E4 from v) k • matrixRead (B i k x) := by
    ext a b
    rw [Matrix.sum_apply]
    exact hExact i a b x v
  have hGauge (i j : ι) (x : E4) (hi : x ∈ U i) (hj : x ∈ U j) (v : TangentSpace I x) :
      Matrix.of (fun a b : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => h i j y a b) x v)) =
          h i j x * form j x v - form i x v * h i j x := by
    have hContDiff : ContDiffOn ℝ ∞ (h i j) (U i ∩ U j) :=
      physical_transition_smooth hs hH i j
    have hDiff : DifferentiableAt ℝ (h i j) x :=
      (hContDiff.contDiffAt (((hU i).inter (hU j)).mem_nhds ⟨hi, hj⟩)).differentiableAt (by simp)
    rw [manifold_matrix_derivative hDiff, hForm j x v, hForm i x v]
    have hD := the_actual_countable_overlap_reads_its_same_derivative_on_every_tangent_vector
      ι c s Q H C hs hQ hH hC DH hRead hEquation i j x v hi hj
    rw [hD]
    have hCoe (k : Fin 4) :
        (s i)⁻¹ • DH i j k (p i x) =
          h i j x * matrixRead (B j k x) - matrixRead (B i k x) * h i j x := by
      obtain ⟨hd, he⟩ := the_actual_countable_affine_overlap_keeps_its_same_physical_derivative_row
        ι c s Q H C hs hQ hH hC DH hRead hEquation i j k x hi hj
      exact hd.symm.trans he
    let w : E4 := v
    change (∑ k : Fin 4, w k • ((s i)⁻¹ • DH i j k (p i x))) =
      h i j x * (∑ k : Fin 4, w k • matrixRead (B j k x)) -
        (∑ k : Fin 4, w k • matrixRead (B i k x)) * h i j x
    calc
      _ = ∑ k : Fin 4, (h i j x * (w k • matrixRead (B j k x)) -
          (w k • matrixRead (B i k x)) * h i j x) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hCoe k, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul]
      _ = _ := by rw [Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨indexAt, fun x => (hIndex x).2, aForm, hExact, hSmooth, hGauge, ?_⟩
  obtain ⟨Zℝ, Zℂ, hBaseR, hBaseC, hIndexR, hIndexC, hCoordC, hCoordR, hCore, hNative⟩ :=
    same_fundamental_cocycle_builds_native_SU2_connection E4 ι U indexAt h aForm
      hU (fun x => (hIndex x).2) hDiag hTriple hEntry hGroup hSmooth hGauge
  refine ⟨Zℝ, Zℂ, hBaseR, hBaseC, hIndexR, hIndexC, ?_, ?_, hCore, ?_⟩
  · intro i j x v
    exact congrArg (fun L : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model => L v)
      (hCoordC i j x)
  · intro i j x v
    rw [hCoordR]
    rfl
  · obtain ⟨sm, Δ, hΔ, hΔNe, hΔNorm, hΔPres, N, hFiber, hTopology, hBundle, hReal, hComplex,
      hNorm, hHermitian, hRealNorm, hDet, A, hASmooth, hLeibniz, AZ, hA, hAZSmooth, hChart⟩ :=
        hNative
    refine ⟨sm, Δ, hΔ, hΔNe, hΔNorm, hΔPres, N, hFiber, hTopology, hBundle, hReal, hComplex,
      hNorm, hHermitian, hRealNorm, hDet, A, hASmooth, hLeibniz, AZ, hA, hAZSmooth, ?_⟩
    intro i σ x hx hσ v
    have h := hChart i σ x hx hσ v
    rw [mfderiv_eq_fderiv] at h
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

