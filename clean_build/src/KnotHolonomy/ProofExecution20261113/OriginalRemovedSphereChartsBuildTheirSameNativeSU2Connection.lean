import KnotHolonomy.ProofExecution20261113.NativeSU2ConnectionFromSameFundamentalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Matrix Bundle Manifold
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix

namespace KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection

-- B2069 uses the operator norm, while the original gauge rows use the entrywise norm.
-- Compare their derivatives entry by entry on the same open sets.
section OperatorNorm
open scoped Matrix.Norms.L2Operator
open RoundS4CyclicGeometry (E4)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

private abbrev operatorSmooth (f : E4 → Matrix2) (W : Set E4) :=
  ContDiffOn ℝ ∞ f W

private abbrev operatorRow (f : E4 → Matrix2) (k : Fin 4) (y : E4) :=
  derivativeRow f k y

private abbrev operatorCurvature (F : Fin 4 → E4 → Matrix2) :=
  nativeMatrixCurvature F (fun j k => operatorRow (F k) j)

private def operatorEntry (a b : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def operatorOfEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem operator_smooth_of_entries {f : E4 → Matrix2} {W : Set E4}
    (h : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => f y a b) W) : operatorSmooth f W :=
  operatorOfEntries.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (h a))

private theorem operator_smooth_entry {f : E4 → Matrix2} {W : Set E4}
    (hf : operatorSmooth f W) (a b : Fin 2) : ContDiffOn ℝ ∞ (fun y => f y a b) W :=
  (operatorEntry a b).contDiff.comp_contDiffOn hf

private theorem operator_row_entry {f : E4 → Matrix2} {W : Set E4}
    (hf : operatorSmooth f W) (hW : IsOpen W) {y : E4} (hy : y ∈ W) (k a : Fin 2)
    (c : Fin 4) :
    (operatorRow f c y) k a = derivativeRow (fun z => f z k a) c y := by
  have hd := (hf.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have he := ((operatorEntry k a).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  exact (congrArg (fun L : E4 →L[ℝ] ℂ => L (S4StereographicMetric.basis c)) he).symm

end OperatorNorm

open scoped Matrix.Norms.Elementwise

universe u

private def ExpectedActualType0 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Dcut : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := {y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let indexAt : X4 → Bool := by
      classical
      exact fun x => if x ∈ Uout then false else true
    0 < R →
    
      IsOpen Uin ∧ IsOpen Uout ∧ Uout ∪ Uin = (Set.univ : Set X4) ∧
      (∀ x, x ∈ U (indexAt x)) ∧
      Uout ∩ Uin = KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Dcut
)

private def ExpectedActualType1 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let coord := fun (i : Bool) (x : X4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH x else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH x
    let bchart := fun (i : Bool) (y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity y else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero y
    let D := fun i : Bool => if i then Din else Dout
    0 < R →
    
      (∀ i x, x ∈ U i → coord i x ∈ D i ∧ bchart i (coord i x) = x) ∧
      (∀ i y, y ∈ D i → bchart i y ∈ U i ∧ coord i (bchart i y) = y) ∧
      (∀ x, x ∈ Uout ∩ Uin → coord false x = KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition (coord true x)) ∧
      ∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (coord i) (U i)
)

private def ExpectedActualType2 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Dcut : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := {y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let coord := fun (i : Bool) (x : X4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH x else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH x
    0 < R →
    ∀ (C : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    let h := fun (i j : Bool) (x : X4) =>
      ((if i = j then (1 : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
        else if j then C (coord true x) else (C (coord true x))⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Dcut) →
    (∀ i x, x ∈ U i → h i i x = 1) ∧
      (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ i j a b, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => h i j x a b) (U i ∩ U j)
)

private def ExpectedActualType3 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let coord := fun (i : Bool) (x : X4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH x else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH x
    let D := fun i : Bool => if i then Din else Dout
    0 < R →
    ∀ Ain Aout : Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V,
    let A := fun (i : Bool) k => if i then Ain k else Aout k
    (∀ i k, ContDiffOn ℝ ∞ (A i k) (D i)) →
    let coeff := fun (i : Bool) (a b : Fin 2) (x : X4) (v : TangentSpace I x) =>
      ∑ k : Fin 4, (show KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 from mfderiv I 𝓘(ℝ, E) (coord i) x v) k •
        (KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (A i k (coord i x))) a b
    ∃ a : Bool → Fin 2 → Fin 2 → (x : X4) → TangentSpace I x →L[ℝ] ℂ,
      (∀ i j k x v, x ∈ U i → a i j k x v = coeff i j k x v) ∧ (∀ i j k, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun x : X4 => (⟨x, a i j k x⟩ : Bundle.TotalSpace (E →L[ℝ] ℂ)
          (fun x : X4 => TangentSpace I x →L[ℝ] ℂ))) (U i))
)

private def ExpectedActualType4 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let I := 𝓘(ℝ, E)
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Dcut : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := {y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let coord := fun (i : Bool) (x : X4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH x else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH x
    let D := fun i : Bool => if i then Din else Dout
    0 < R →
    ∀ (C : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    let h := fun (i j : Bool) (x : X4) =>
      ((if i = j then (1 : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
        else if j then C (coord true x) else (C (coord true x))⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Dcut) →
    ∀ Ain Aout : Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V,
    let A := fun (i : Bool) k => if i then Ain k else Aout k
    let Ainv := fun (k : Fin 4) y =>
      ∑ l : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian y l k • Aout l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition y)
    (∀ i k, ContDiffOn ℝ ∞ (A i k) (D i)) →
    (∀ k y, y ∈ Dcut →
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun z => (C z : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) k y =
        (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ain k y) - KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ainv k y) * (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    let coeff := fun (i : Bool) (a b : Fin 2) (x : X4) (v : TangentSpace I x) =>
      ∑ k : Fin 4, (show KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 from mfderiv I 𝓘(ℝ, E) (coord i) x v) k •
        (KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (A i k (coord i x))) a b
    ∃ a : Bool → Fin 2 → Fin 2 → (x : X4) → TangentSpace I x →L[ℝ] ℂ,
      let form := fun (i : Bool) (x : X4) (v : TangentSpace I x) =>
        Matrix.of (fun j k => a i j k x v)
      (∀ i j k x v, x ∈ U i → a i j k x v = coeff i j k x v) ∧ (∀ i j k, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun x : X4 => (⟨x, a i j k x⟩ : Bundle.TotalSpace (E →L[ℝ] ℂ)
          (fun x : X4 => TangentSpace I x →L[ℝ] ℂ))) (U i)) ∧ (∀ i j x, x ∈ U i → x ∈ U j → ∀ v : TangentSpace I x,
        Matrix.of (fun l r : Fin 2 =>
          (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h i j q l r) x v)) =
          h i j x * form j x v - form i x v * h i j x)
)

private def ExpectedActualType5 : Prop := (
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Dcut : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := {y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
    let D := fun i : Bool => if i then Din else Dout
    0 < R →
    ∀ (C : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Dcut) →
    ∀ Ain Aout : Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V,
    let A := fun (i : Bool) k => if i then Ain k else Aout k
    let Ainv := fun (k : Fin 4) y =>
      ∑ l : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian y l k • Aout l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition y)
    (∀ i k, ContDiffOn ℝ ∞ (A i k) (D i)) →
    (∀ k y, y ∈ Dcut →
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun z => (C z : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) k y =
        (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ain k y) - KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ainv k y) * (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    let Fi := KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
      (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ain k y))
      (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ain k y)) j)
    let Fo := KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
      (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Aout k y))
      (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Aout k y)) j)
    let Fp := KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature.nativeMatrixCurvature
      (fun k y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ainv k y))
      (fun j k => KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun y => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ainv k y)) j)
    ∀ y ∈ Dcut, ∀ k l : Fin 4,
      Fp k l y = ∑ i : Fin 4, ∑ j : Fin 4,
        (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian y i k * KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian y j l) • Fo i j (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition y) ∧
      Fp k l y = (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * Fi k l y * ((C y)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2).val
)

private def ExpectedActualType6 : Prop := (
  let X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.S4
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
  let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
  let I := 𝓘(ℝ, E)
  ∀ R : ℝ,
    let Din := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (R * (3 / 32))
    let Dout := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (32 / R)
    let Dcut : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := {y : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
    let Uin : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinity '' Din
    let Uout : Set X4 := KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZero '' Dout
    let U := fun i : Bool => if i then Uin else Uout
    let indexAt : X4 → Bool := by
      classical
      exact fun x => if x ∈ Uout then false else true
    let coord := fun (i : Bool) (x : X4) =>
      if i then KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartInfinityOPH x else KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.chartZeroOPH x
    let D := fun i : Bool => if i then Din else Dout
    0 < R →
    ∀ (C : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    let h := fun (i j : Bool) (x : X4) =>
      ((if i = j then (1 : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
        else if j then C (coord true x) else (C (coord true x))⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) a b) Dcut) →
    ∀ Ain Aout : Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V,
    let A := fun (i : Bool) k => if i then Ain k else Aout k
    let Ainv := fun (k : Fin 4) y =>
      ∑ l : Fin 4, KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.jacobian y l k • Aout l (KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive.transition y)
    (∀ i k, ContDiffOn ℝ ∞ (A i k) (D i)) →
    (∀ k y, y ∈ Dcut →
      KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets.derivativeRow (fun z => (C z : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) k y =
        (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ain k y) - KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (Ainv k y) * (C y : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    let coeff := fun (i : Bool) (a b : Fin 2) (x : X4) (v : TangentSpace I x) =>
      ∑ k : Fin 4, (show KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 from mfderiv I 𝓘(ℝ, E) (coord i) x v) k •
        (KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (A i k (coord i x))) a b
    ∃ a : Bool → Fin 2 → Fin 2 → (x : X4) → TangentSpace I x →L[ℝ] ℂ,
      let form := fun (i : Bool) (x : X4) (v : TangentSpace I x) =>
        Matrix.of (fun j k => a i j k x v)
      (∀ i j k x v, x ∈ U i → a i j k x v = coeff i j k x v) ∧ (∀ i j k, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun x : X4 => (⟨x, a i j k x⟩ : Bundle.TotalSpace (E →L[ℝ] ℂ)
          (fun x : X4 => TangentSpace I x →L[ℝ] ℂ))) (U i)) ∧ (∀ i j x, x ∈ U i → x ∈ U j → ∀ v : TangentSpace I x,
        Matrix.of (fun l r : Fin 2 =>
          (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h i j q l r) x v)) =
          h i j x * form j x v - form i x v * h i j x) ∧
    ∃ (Zℝ : VectorBundleCore ℝ X4 F Bool) (Zℂ : VectorBundleCore ℂ X4 F Bool),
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
      ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X4,
        N.Fiber = Zℝ.Fiber ∧
        HEq N.totalTopology Zℝ.toTopologicalSpace ∧
        HEq N.fiberBundle Zℝ.fiberBundle ∧
        HEq N.realVectorBundle Zℝ.vectorBundle ∧
        HEq N.complexVectorBundle Zℂ.vectorBundle ∧
        (∀ x : X4, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
        (∀ x : X4, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
        (∀ x : X4, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
        (∀ x : X4, HEq (N.determinant x) Δ) ∧
        ∃ A : CovariantDerivative I F N.Fiber,
          CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
          (∀ (f : X4 → ℂ) (σ : (x : X4) → N.Fiber x),
            ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
            ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
              (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
            ∀ (x : X4) (v : TangentSpace I x),
              A (fun y => f y • σ y) x v =
                f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
          (letI : Zℝ.IsContMDiff I ∞ := sm;
           letI : ∀ x : X4, NormedAddCommGroup (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedAddCommGroup F);
           letI : ∀ x : X4, NormedSpace ℝ (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedSpace ℝ F);
           ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
             HEq A AZ ∧
             CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
             ∀ (i : Bool) (σ : (x : X4) → Zℝ.Fiber x) (x : X4), x ∈ U i →
               MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                 (fun y : X4 => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
               ∀ v : TangentSpace I x,
                 ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                   (show F from mvfderiv I
                     (fun y : X4 => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                   Matrix.toEuclideanLin (form i x v)
                     (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2))
)


open RoundS4CyclicGeometry
open S4StereographicTransitionPositive (transition jacobian actual_chart_transition
  transition_derivative_positive transition_full_value)
open OriginalInfinityTransitionHasItsActualConformalJacobian
  (the_actual_infinity_transition_has_its_same_conformal_jacobian)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private abbrev I := 𝓘(ℝ, E4)
private abbrev Din (R : ℝ) := Metric.ball (0 : E4) (R * (3 / 32))
private abbrev Dout (R : ℝ) := Metric.ball (0 : E4) (32 / R)
private abbrev Dcut (R : ℝ) : Set E4 := {y | R / 32 < ‖y‖ ∧ ‖y‖ < R * (3 / 32)}
private abbrev Uin (R : ℝ) := chartInfinity '' Din R
private abbrev Uout (R : ℝ) := chartZero '' Dout R
private abbrev U (R : ℝ) (i : Bool) : Set S4 := if i then Uin R else Uout R
private abbrev D (R : ℝ) (i : Bool) : Set E4 := if i then Din R else Dout R
private abbrev coord (i : Bool) (x : S4) : E4 := if i then chartInfinityOPH x else chartZeroOPH x
private abbrev bchart (i : Bool) (y : E4) : S4 := if i then chartInfinity y else chartZero y
private noncomputable def idx (R : ℝ) (x : S4) : Bool := by
  classical
  exact if x ∈ Uout R then false else true

private theorem dcut_open (R : ℝ) : IsOpen (Dcut R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem dcut_ne {R : ℝ} (hR : 0 < R) {y : E4} (hy : y ∈ Dcut R) : y ≠ 0 := by
  intro h
  have hpos : 0 < R / 32 := by positivity
  have := hy.1
  rw [h, norm_zero] at this
  linarith

private theorem out_ball {R : ℝ} (hR : 0 < R) {y : E4} (hy : y ≠ 0) :
    transition y ∈ Dout R ↔ R / 32 < ‖y‖ := by
  have hn := norm_pos_iff.mpr hy
  have ht := (the_actual_infinity_transition_has_its_same_conformal_jacobian.2.2.2.1 y hy).2.1
  rw [Metric.mem_ball, dist_zero_right, ht, inv_eq_one_div, div_lt_div_iff₀ hn hR,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 32)]
  simp [mul_comm]

private theorem dcut_maps_out {R : ℝ} (hR : 0 < R) : MapsTo transition (Dcut R) (Dout R) :=
  fun _ hy => (out_ball hR (dcut_ne hR hy)).2 hy.1

private theorem chartInfinity_of_transition {y : E4} (hy : y ≠ 0) :
    chartInfinity y = chartZero (transition y) := by
  have h := actual_chart_transition.2.2.2 y hy
  have he := chart_overlap (transition y) h.2.2.1
  change chartInfinity (transition (transition y)) = chartZero (transition y) at he
  rwa [h.2.2.2] at he

private theorem chartInfinity_at_zero : (chartInfinity 0 : E5) = -north := by
  ext i
  fin_cases i <;>
    simp [chartInfinity_value, chartInfinityAmbient, north]

private theorem image_in_source {W : Set E4} :
    chartInfinity '' W ⊆ chartInfinityOPH.source := by
  rintro x ⟨y, _, rfl⟩
  rw [← chartInfinityOPH_inverse_literal]
  exact chartInfinityOPH.map_target (by rw [chartInfinity_target]; trivial)

private theorem image_out_source {W : Set E4} :
    chartZero '' W ⊆ chartZeroOPH.source := by
  rintro x ⟨y, _, rfl⟩
  rw [← chartZeroOPH_inverse_literal]
  exact chartZeroOPH.map_target (by rw [chartZero_target]; trivial)

private theorem uin_open (R : ℝ) : IsOpen (Uin R) := by
  have h : chartInfinityOPH.symm '' Din R = Uin R := by
    simp only [chartInfinityOPH_inverse_literal]
  rw [← h]
  exact chartInfinityOPH.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (by change Din R ⊆ chartInfinityOPH.target; rw [chartInfinity_target]; exact subset_univ _)

private theorem uout_open (R : ℝ) : IsOpen (Uout R) := by
  have h : chartZeroOPH.symm '' Dout R = Uout R := by
    simp only [chartZeroOPH_inverse_literal]
  rw [← h]
  exact chartZeroOPH.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (by change Dout R ⊆ chartZeroOPH.target; rw [chartZero_target]; exact subset_univ _)

private theorem u_open (R : ℝ) (i : Bool) : IsOpen (U R i) := by
  cases i
  · exact uout_open R
  · exact uin_open R

private theorem sphere_overlap {R : ℝ} (hR : 0 < R) :
    Uout R ∩ Uin R = chartInfinity '' Dcut R := by
  ext x
  constructor
  · rintro ⟨hxo, y, hy, rfl⟩
    have hn : y ≠ 0 := by
      intro h
      subst y
      exact (chartZero_source _).1 (image_out_source hxo) chartInfinity_at_zero
    have ht := (actual_chart_transition.2.2.2 y hn).2.1
    obtain ⟨z, hz, hzval⟩ := hxo
    have he : z = transition y := (chartZero_inverse z).symm.trans
      ((congrArg chartZeroOPH hzval).trans ht)
    refine ⟨y, ⟨(out_ball hR hn).1 (he ▸ hz), ?_⟩, rfl⟩
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨transition y, dcut_maps_out hR hy, (chartInfinity_of_transition (dcut_ne hR hy)).symm⟩,
      ⟨y, by simpa only [Metric.mem_ball, dist_zero_right] using hy.2, rfl⟩⟩

private theorem coord_mem_cut {R : ℝ} (hR : 0 < R) {x : S4} (hx : x ∈ Uout R ∩ Uin R) :
    coord true x ∈ Dcut R := by
  rw [sphere_overlap hR] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change chartInfinityOPH (chartInfinity y) ∈ Dcut R
  rwa [chartInfinity_inverse]

private theorem coord_transition {R : ℝ} (hR : 0 < R) {x : S4} (hx : x ∈ Uout R ∩ Uin R) :
    coord false x = transition (coord true x) := by
  rw [sphere_overlap hR] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change chartZeroOPH (chartInfinity y) = transition (chartInfinityOPH (chartInfinity y))
  rw [chartInfinity_inverse]
  exact (actual_chart_transition.2.2.2 y (dcut_ne hR hy)).2.1

theorem the_actual_sphere_balls_cover_and_index_the_same_points : ExpectedActualType0 := by
  dsimp only [ExpectedActualType0]
  intro R hR
  change IsOpen (Uin R) ∧ IsOpen (Uout R) ∧ Uout R ∪ Uin R = univ ∧
    (∀ x, x ∈ U R (idx R x)) ∧ Uout R ∩ Uin R = chartInfinity '' Dcut R
  have hcover : ∀ x : S4, x ∈ Uout R ∨ x ∈ Uin R := by
    intro x
    by_cases hs : x ∈ chartZeroOPH.source
    · let y := chartZeroOPH x
      have hx : chartZero y = x := chartZero_leftInverse x ((chartZero_source x).1 hs)
      by_cases hy : y ∈ Dout R
      · exact Or.inl ⟨y, hy, hx⟩
      · have hnorm : 32 / R ≤ ‖y‖ := le_of_not_gt (by
          simpa only [Metric.mem_ball, dist_zero_right] using hy)
        have hpos : 0 < 32 / R := by positivity
        have hny : y ≠ 0 := norm_pos_iff.mp (hpos.trans_le hnorm)
        have ht := (the_actual_infinity_transition_has_its_same_conformal_jacobian.2.2.2.1 y hny).2.1
        refine Or.inr ⟨transition y, ?_, (chart_overlap y hny).trans hx⟩
        rw [Metric.mem_ball, dist_zero_right, ht]
        have hbound : ‖y‖⁻¹ ≤ R / 32 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.mpr hny) (by norm_num : (0 : ℝ) < 32)]
          simpa only [one_mul, mul_comm] using (div_le_iff₀ hR).1 hnorm
        exact hbound.trans_lt (by linarith)
    · have hPole : (x : E5) = -north := by
        by_contra hn
        exact hs ((chartZero_source x).2 hn)
      exact Or.inr ⟨0, by simp only [Metric.mem_ball, dist_self]; positivity,
        Subtype.ext (chartInfinity_at_zero.trans hPole.symm)⟩
  refine ⟨uin_open R, uout_open R, Set.eq_univ_of_forall hcover, ?_, sphere_overlap hR⟩
  intro x
  classical
  by_cases hx : x ∈ Uout R
  · simp [idx, U, hx]
  · simpa [idx, U, hx] using (hcover x).resolve_left hx

private theorem coord_mem {R : ℝ} (i : Bool) {x : S4} (hx : x ∈ U R i) :
    coord i x ∈ D R i ∧ bchart i (coord i x) = x := by
  cases i
  · obtain ⟨y, hy, rfl⟩ := hx
    change chartZeroOPH (chartZero y) ∈ Dout R ∧ chartZero (chartZeroOPH (chartZero y)) = chartZero y
    rw [chartZero_inverse]
    exact ⟨hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    change chartInfinityOPH (chartInfinity y) ∈ Din R ∧
      chartInfinity (chartInfinityOPH (chartInfinity y)) = chartInfinity y
    rw [chartInfinity_inverse]
    exact ⟨hy, rfl⟩

private theorem coord_smooth (R : ℝ) (i : Bool) :
    ContMDiffOn I I ∞ (coord i) (U R i) := by
  cases i
  · exact chartZeroOPH_smooth.mono image_out_source
  · exact chartInfinityOPH_smooth.mono image_in_source

theorem the_actual_two_sphere_charts_have_their_exact_physical_inverse : ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro R hR
  refine ⟨fun i _ hx => coord_mem i hx, ?_, fun _ hx => coord_transition hR hx, coord_smooth R⟩
  intro i y hy
  cases i
  · exact ⟨⟨y, hy, rfl⟩, chartZero_inverse y⟩
  · exact ⟨⟨y, hy, rfl⟩, chartInfinity_inverse y⟩

private abbrev clutchSU (C : E4 → SU2) (i j : Bool) (x : S4) : SU2 :=
  if i = j then 1 else if j then C (coord true x) else (C (coord true x))⁻¹

private abbrev clutch (C : E4 → SU2) (i j : Bool) (x : S4) : Matrix2 :=
  if i = j then ((1 : SU2) : Matrix2)
  else if j then (C (coord true x) : Matrix2) else (C (coord true x) : Matrix2)⁻¹

private theorem inverse_matrix (g : SU2) : (g : Matrix2)⁻¹ = ↑(g⁻¹ : SU2) := by
  apply Matrix.inv_eq_left_inv
  change (((g⁻¹ * g : SU2)) : Matrix2) = 1
  simp

private theorem clutch_coe (C : E4 → SU2) (i j : Bool) (x : S4) :
    clutch C i j x = ↑(clutchSU C i j x) := by
  cases i <;> cases j <;> simp [clutch, clutchSU, inverse_matrix]

private theorem clutch_product (C : E4 → SU2) (i j k : Bool) (x : S4) :
    clutch C i j x * clutch C j k x = clutch C i k x := by
  simp only [clutch_coe]
  change ((clutchSU C i j x * clutchSU C j k x : SU2) : Matrix2) = _
  congr 1
  cases i <;> cases j <;> cases k <;> simp [clutchSU]

private theorem clutch_adj (g : SU2) : ((g⁻¹ : SU2) : Matrix2) = (g : Matrix2)ᴴ := rfl

theorem the_actual_sphere_clutch_supplies_its_same_unitary_cocycle : ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro R hR C hC
  refine ⟨fun i x _ => by simp, fun i j k x _ _ _ => clutch_product C i j k x,
    ?_, ?_⟩
  · intro i j x _ _
    change clutch C i j x ∈ specialUnitaryGroup (Fin 2) ℂ
    rw [clutch_coe]
    exact (clutchSU C i j x).property
  · intro i j a b
    change ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => clutch C i j x a b) (U R i ∩ U R j)
    have hs (a b : Fin 2) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞
        (fun x => (C (coord true x) : Matrix2) a b) (Uout R ∩ Uin R) :=
      (hC a b).contMDiffOn.comp ((coord_smooth R true).mono inter_subset_right)
        (fun _ hx => coord_mem_cut hR hx)
    cases i <;> cases j
    · simpa [clutch, coord, U] using
        (contMDiffOn_const (c := (1 : Matrix2) a b) :
          ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : Matrix2) a b) (Uout R ∩ Uout R))
    · simpa [clutch, coord, U] using hs a b
    · have hc := Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn (hs b a)
      simpa [clutch, inverse_matrix, clutch_adj, Matrix.conjTranspose_apply, Function.comp_def, inter_comm, coord, U] using hc
    · simpa [clutch, coord, U] using
        (contMDiffOn_const (c := (1 : Matrix2) a b) :
          ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun _ : S4 => (1 : Matrix2) a b) (Uin R ∩ Uin R))



open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalInfinityPullbackKeepsItsActualClassicalCurvature
  (the_actual_infinity_pullback_keeps_its_same_classical_curvature)
open NativeSU2ConnectionFromSameFundamentalCocycle
  (same_fundamental_cocycle_builds_native_SU2_connection)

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

private def matrixEntry (a b : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private abbrev A (Ain Aout : Fin 4 → E4 → V) (i : Bool) (k : Fin 4) :=
  if i then Ain k else Aout k

private def linearCoeff (k : Fin 4) : ℂ →L[ℝ] (E4 →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ E4 ℂ (PiLp.proj 2 (fun _ : Fin 4 => ℝ) k)

private def chartForm (Ain Aout : Fin 4 → E4 → V) (i : Bool) (a b : Fin 2)
    (y : E4) : E4 →L[ℝ] ℂ :=
  ∑ k : Fin 4, linearCoeff k (matrixRead (A Ain Aout i k y) a b)

private def nativeForm (Ain Aout : Fin 4 → E4 → V) (i : Bool) (a b : Fin 2)
    (x : S4) : TangentSpace I x →L[ℝ] ℂ :=
  (chartForm Ain Aout i a b (coord i x)).comp (mfderiv I I (coord i) x)

private theorem nativeForm_exact (Ain Aout : Fin 4 → E4 → V) (i : Bool) (a b : Fin 2)
    (x : S4) (v : TangentSpace I x) :
    nativeForm Ain Aout i a b x v =
      ∑ k : Fin 4, (show E4 from mfderiv I I (coord i) x v) k •
        matrixRead (A Ain Aout i k (coord i x)) a b := by
  let w : E4 := mfderiv I I (coord i) x v
  change (∑ k : Fin 4, linearCoeff k (matrixRead (A Ain Aout i k (coord i x)) a b)) w = _
  rw [_root_.sum_apply]
  rfl

private theorem covector_comp_smooth {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold I ∞ X] {S : Set X} (hS : IsOpen S) {f : X → E4}
    {b : E4 → E4 →L[ℝ] ℂ} {W : Set E4}
    (hf : ContMDiffOn I I ∞ f S) (hb : ContDiffOn ℝ ∞ b W) (hm : MapsTo f S W) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
      (fun x : X => (⟨x, (b (f x)).comp (mfderiv I I f x)⟩ :
        Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun x : X => TangentSpace I x →L[ℝ] ℂ))) S := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id, ?_⟩
  have hlocal := hf.contMDiffAt (hS.mem_nhds hx)
  have hmfd := hlocal.mfderiv_const (m := ∞) (by simp)
  have hval := (hb.contMDiffOn.comp hf hm).contMDiffAt (hS.mem_nhds hx)
  have hcomp := hval.clm_comp hmfd
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x)] with y hy
  change ContinuousLinearMap.inCoordinates E4 (TangentSpace I) ℂ (fun _ : X => ℂ)
      x y x y ((b (f y)).comp (mfderiv I I f y)) =
    (b (f y)).comp (inTangentCoordinates I I id f (mfderiv I I f) x y)
  rw [inTangentCoordinates_eq _ _ _ hy (by simp)]
  change y ∈ (tangentBundleCore I X).baseSet (achart E4 x) at hy
  have htr : (trivializationAt ℂ (fun _ : X => ℂ) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ ℂ :=
    Bundle.Trivial.continuousLinearMapAt_trivialization ℝ X ℂ y
  unfold ContinuousLinearMap.inCoordinates
  rw [htr, ContinuousLinearMap.id_comp, (tangentBundleCore I X).trivializationAt_symmL hy,
    tangentBundleCore_coordChange_model_space, ContinuousLinearMap.id_comp]
  rfl

private theorem nativeForm_smooth {R : ℝ} {Ain Aout : Fin 4 → E4 → V}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (A Ain Aout i k) (D R i)) (i : Bool) (a b : Fin 2) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
      (fun x : S4 => (⟨x, nativeForm Ain Aout i a b x⟩ :
        Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun x : S4 => TangentSpace I x →L[ℝ] ℂ))) (U R i) := by
  apply covector_comp_smooth (u_open R i) (coord_smooth R i) ?_ (fun _ hx => (coord_mem i hx).1)
  apply ContDiffOn.sum
  intro k _
  exact (linearCoeff k).contDiff.comp_contDiffOn
    ((matrixEntry a b).contDiff.comp_contDiffOn (colorRead.contDiff.comp_contDiffOn (hA i k)))

theorem the_actual_two_sphere_fields_give_their_same_native_one_forms : ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro R _ Ain Aout hA
  exact ⟨nativeForm Ain Aout, fun i a b x v _ => nativeForm_exact Ain Aout i a b x v,
    nativeForm_smooth hA⟩

private abbrev pullCoeffs (Aout : Fin 4 → E4 → V) (k : Fin 4) (y : E4) : V :=
  ∑ l : Fin 4, jacobian y l k • Aout l (transition y)

private theorem read_pullCoeffs (Aout : Fin 4 → E4 → V) (k : Fin 4) (y : E4) :
    matrixRead (pullCoeffs Aout k y) =
      ∑ l : Fin 4, jacobian y l k • matrixRead (Aout l (transition y)) := by
  change colorRead (∑ l : Fin 4, jacobian y l k • Aout l (transition y)) = _
  simp only [map_sum, map_smul]
  rfl

private theorem coord_mdiff {R : ℝ} {i : Bool} {x : S4} (hx : x ∈ U R i) :
    MDifferentiableAt I I (coord i) x :=
  ((coord_smooth R i).contMDiffAt ((u_open R i).mem_nhds hx)).mdifferentiableAt (by simp)

private theorem coord_mfderiv_transition {R : ℝ} (hR : 0 < R) {x : S4}
    (hx : x ∈ Uout R ∩ Uin R) :
    mfderiv I I (coord false) x =
      (fderiv ℝ transition (coord true x)).comp (mfderiv I I (coord true) x) := by
  have htr := (transition_derivative_positive (coord true x)
    (dcut_ne hR (coord_mem_cut hR hx))).1
  have hd := htr.hasMFDerivAt.comp x (coord_mdiff (i := true) hx.2).hasMFDerivAt
  have he : coord false =ᶠ[𝓝 x] transition ∘ coord true :=
    ((uout_open R).inter (uin_open R)).eventually_mem hx |>.mono
      (fun _ hy => coord_transition hR hy)
  exact (hd.congr_of_eventuallyEq he).mfderiv

private theorem basis_expands (v : E4) : (∑ k : Fin 4, v k • S4StereographicMetric.basis k) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem fderiv_rows (f : E4 → Matrix2) (y w : E4) :
    fderiv ℝ f y w = ∑ k : Fin 4, w k • derivativeRow f k y := by
  conv_lhs => rw [← basis_expands w]
  simp only [map_sum, map_smul]
  rfl

private theorem nativeMatrixForm_exact (Ain Aout : Fin 4 → E4 → V) (i : Bool)
    (x : S4) (v : TangentSpace I x) :
    Matrix.of (fun a b => nativeForm Ain Aout i a b x v) =
      ∑ k : Fin 4, (show E4 from mfderiv I I (coord i) x v) k •
        matrixRead (A Ain Aout i k (coord i x)) := by
  ext a b
  rw [Matrix.of_apply, Matrix.sum_apply, nativeForm_exact]
  rfl

private theorem nativeMatrixForm_out {R : ℝ} (hR : 0 < R) {x : S4}
    (hx : x ∈ Uout R ∩ Uin R) (Ain Aout : Fin 4 → E4 → V) (v : TangentSpace I x) :
    Matrix.of (fun a b => nativeForm Ain Aout false a b x v) =
      ∑ k : Fin 4, (show E4 from mfderiv I I (coord true) x v) k •
        matrixRead (pullCoeffs Aout k (coord true x)) := by
  rw [nativeMatrixForm_exact, coord_mfderiv_transition hR hx, coord_transition hR hx]
  let y := coord true x
  let w : E4 := mfderiv I I (coord true) x v
  change (∑ l : Fin 4, (fderiv ℝ transition y w) l • matrixRead (Aout l (transition y))) = _
  have hD (l : Fin 4) : (fderiv ℝ transition y w) l = ∑ k : Fin 4, w k * jacobian y l k := by
    conv_lhs => rw [← basis_expands w]
    let eval : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) l
    change eval (fderiv ℝ transition y (∑ k : Fin 4, w k • S4StereographicMetric.basis k)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (w k * ·)
      ((transition_derivative_positive y (dcut_ne hR (coord_mem_cut hR hx))).2.2.1 l k).symm
  simp only [hD, read_pullCoeffs, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]


open KnotHolonomy.Dots.Development.GaugeGeometry (matrix_fderiv_mul_apply)

private abbrev gram (C : E4 → SU2) (y : E4) : Matrix2 := C y
private abbrev gramInv (C : E4 → SU2) (y : E4) : Matrix2 := ↑((C y)⁻¹ : SU2)

private def matrixOfEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem gram_smooth {R : ℝ} {C : E4 → SU2}
    (hC : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => gram C y a b) (Dcut R)) :
    ContDiffOn ℝ ∞ (gram C) (Dcut R) :=
  matrixOfEntries.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hC a))

private def matrixAdjoint : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by ext a b; simp [Matrix.conjTranspose_apply] }

private theorem gramInv_smooth {R : ℝ} {C : E4 → SU2}
    (hC : ContDiffOn ℝ ∞ (gram C) (Dcut R)) :
    ContDiffOn ℝ ∞ (gramInv C) (Dcut R) :=
  matrixAdjoint.contDiff.comp_contDiffOn hC

private theorem gram_inv_mul (C : E4 → SU2) (y : E4) : gramInv C y * gram C y = 1 := by
  change (((C y)⁻¹ * C y : SU2) : Matrix2) = 1
  simp

private theorem gram_mul_inv (C : E4 → SU2) (y : E4) : gram C y * gramInv C y = 1 := by
  change ((C y * (C y)⁻¹ : SU2) : Matrix2) = 1
  simp

private theorem gramInv_fderiv {C : E4 → SU2} {y : E4}
    (hG : DifferentiableAt ℝ (gram C) y) (hQ : DifferentiableAt ℝ (gramInv C) y) (w : E4) :
    fderiv ℝ (gramInv C) y w = -(gramInv C y * fderiv ℝ (gram C) y w * gramInv C y) := by
  have hp := matrix_fderiv_mul_apply (u := w) hQ hG
  rw [show (fun z => gramInv C z * gram C z) = fun _ => 1 from funext (gram_inv_mul C),
    fderiv_const_apply, _root_.zero_apply] at hp
  have he : fderiv ℝ (gramInv C) y w * gram C y =
      -(gramInv C y * fderiv ℝ (gram C) y w) := by
    rw [← add_eq_zero_iff_eq_neg]
    exact hp.symm
  have he' := congrArg (fun M : Matrix2 => M * gramInv C y) he
  simpa only [mul_assoc, gram_mul_inv, mul_one, neg_mul] using he'

private theorem matrix_manifold_chain {R : ℝ} {x : S4} (hx : x ∈ Uin R)
    {G : E4 → Matrix2} (hG : DifferentiableAt ℝ G (coord true x)) (v : TangentSpace I x) :
    Matrix.of (fun a b : Fin 2 => (show ℂ from mfderiv I 𝓘(ℝ, ℂ)
      (fun q => G (coord true q) a b) x v)) =
        fderiv ℝ G (coord true x) (mfderiv I I (coord true) x v) := by
  ext a b
  rw [Matrix.of_apply]
  have hd := ((matrixEntry a b).hasFDerivAt.comp (coord true x) hG.hasFDerivAt).hasMFDerivAt.comp
    x (coord_mdiff (i := true) hx).hasMFDerivAt
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) hd.mfderiv

private abbrev physicalForm (Ain Aout : Fin 4 → E4 → V) (i : Bool) (x : S4)
    (v : TangentSpace I x) : Matrix2 := Matrix.of (fun a b => nativeForm Ain Aout i a b x v)

private abbrev rowEquation (R : ℝ) (C : E4 → SU2) (Ain Aout : Fin 4 → E4 → V) : Prop :=
  ∀ k y, y ∈ Dcut R →
    derivativeRow (gram C) k y =
      gram C y * matrixRead (Ain k y) - matrixRead (pullCoeffs Aout k y) * gram C y

private theorem forward_form_row {R : ℝ} (hR : 0 < R) {C : E4 → SU2}
    {Ain Aout : Fin 4 → E4 → V} (hrow : rowEquation R C Ain Aout)
    {x : S4} (hx : x ∈ Uout R ∩ Uin R) (v : TangentSpace I x) :
    fderiv ℝ (gram C) (coord true x) (mfderiv I I (coord true) x v) =
      gram C (coord true x) * physicalForm Ain Aout true x v -
        physicalForm Ain Aout false x v * gram C (coord true x) := by
  let y := coord true x
  let w : E4 := mfderiv I I (coord true) x v
  change fderiv ℝ (gram C) y w = _
  unfold physicalForm
  rw [fderiv_rows, nativeMatrixForm_out hR hx, nativeMatrixForm_exact]
  change (∑ k : Fin 4, w k • derivativeRow (gram C) k y) =
    gram C y * (∑ k : Fin 4, w k • matrixRead (Ain k y)) -
      (∑ k : Fin 4, w k • matrixRead (pullCoeffs Aout k y)) * gram C y
  have hy : y ∈ Dcut R := coord_mem_cut hR hx
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hrow k y hy, smul_sub]

private theorem clutch_same (C : E4 → SU2) (i : Bool) (x : S4) :
    clutch C i i x = (1 : Matrix2) := by
  simp [clutch]

private theorem clutch_back (C : E4 → SU2) (x : S4) :
    clutch C true false x = gramInv C (coord true x) := by
  simp [clutch, inverse_matrix]

private theorem native_gauge_row {R : ℝ} (hR : 0 < R) {C : E4 → SU2}
    (hC : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun y => gram C y a b) (Dcut R))
    {Ain Aout : Fin 4 → E4 → V} (hrow : rowEquation R C Ain Aout)
    (i j : Bool) (x : S4) (hi : x ∈ U R i) (hj : x ∈ U R j) (v : TangentSpace I x) :
    Matrix.of (fun a b : Fin 2 =>
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => clutch C i j q a b) x v)) =
      clutch C i j x * physicalForm Ain Aout j x v -
        physicalForm Ain Aout i x v * clutch C i j x := by
  have hdiag (i : Bool) :
      Matrix.of (fun a b : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => clutch C i i q a b) x v)) =
        clutch C i i x * physicalForm Ain Aout i x v -
          physicalForm Ain Aout i x v * clutch C i i x := by
    have he (a b : Fin 2) : (fun q : S4 => clutch C i i q a b) =
        (fun _ : S4 => (1 : Matrix2) a b) :=
      funext fun q => congrArg (fun M : Matrix2 => M a b) (clutch_same C i q)
    simp only [clutch_same, one_mul, mul_one, sub_self]
    ext a b
    rw [Matrix.of_apply, he a b]
    simp [mfderiv_const]
  cases i <;> cases j
  · exact hdiag false
  · have hx : x ∈ Uout R ∩ Uin R := ⟨hi, hj⟩
    have hG := ((gram_smooth hC).contDiffAt ((dcut_open R).mem_nhds
      (coord_mem_cut hR hx))).differentiableAt (by simp)
    change Matrix.of (fun a b : Fin 2 => (show ℂ from mfderiv I 𝓘(ℝ, ℂ)
      (fun q => gram C (coord true q) a b) x v)) = _
    rw [matrix_manifold_chain hj hG]
    exact forward_form_row hR hrow hx v
  · have hx : x ∈ Uout R ∩ Uin R := ⟨hj, hi⟩
    have hy := (dcut_open R).mem_nhds (coord_mem_cut hR hx)
    have hG := ((gram_smooth hC).contDiffAt hy).differentiableAt (by simp)
    have hQ := ((gramInv_smooth (gram_smooth hC)).contDiffAt hy).differentiableAt (by simp)
    have he (a b : Fin 2) : (fun q : S4 => clutch C true false q a b) =
        (fun q : S4 => gramInv C (coord true q) a b) :=
      funext fun q => congrArg (fun M : Matrix2 => M a b) (clutch_back C q)
    have hd : Matrix.of (fun a b : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => clutch C true false q a b) x v)) =
        fderiv ℝ (gramInv C) (coord true x) (mfderiv I I (coord true) x v) := by
      calc
        _ = Matrix.of (fun a b : Fin 2 =>
            (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => gramInv C (coord true q) a b) x v)) := by
          ext a b
          simp only [Matrix.of_apply]
          exact congrArg (fun f : S4 → ℂ => (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v)) (he a b)
        _ = _ := matrix_manifold_chain hi hQ v
    rw [hd, gramInv_fderiv hG hQ, forward_form_row hR hrow hx, clutch_back]
    let y := coord true x
    change -(gramInv C y * (gram C y * physicalForm Ain Aout true x v -
      physicalForm Ain Aout false x v * gram C y) * gramInv C y) = _
    simp only [mul_sub, sub_mul, ← mul_assoc, gram_inv_mul, one_mul]
    rw [mul_assoc (gramInv C y * physicalForm Ain Aout false x v), gram_mul_inv, mul_one, neg_sub]
  · exact hdiag true

theorem the_actual_sphere_gauge_row_matches_its_same_native_tangent_forms : ExpectedActualType4 := by
  dsimp only [ExpectedActualType4]
  intro R hR C hC Ain Aout hA hrow
  exact ⟨nativeForm Ain Aout, fun i a b x v _ => nativeForm_exact Ain Aout i a b x v,
    nativeForm_smooth hA, native_gauge_row hR hC hrow⟩

private abbrev curvature (F : Fin 4 → E4 → Matrix2) :=
  nativeMatrixCurvature F (fun j k => derivativeRow (F k) j)

private theorem row_derivative_commutes {W : Set E4} {G : E4 → Matrix2}
    (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W) {y : E4} (hy : y ∈ W) (k l : Fin 4) :
    derivativeRow (derivativeRow G l) k y = derivativeRow (derivativeRow G k) l y := by
  have hs := (hG.contDiffAt (hW.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  let b := S4StereographicMetric.basis
  have hfd := hG.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hd := (hfd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  change fderiv ℝ (fun z => fderiv ℝ G z (b l)) y (b k) =
    fderiv ℝ (fun z => fderiv ℝ G z (b k)) y (b l)
  have h (j : Fin 4) :
      fderiv ℝ (fun z => fderiv ℝ G z (b j)) y =
        (ContinuousLinearMap.apply ℝ Matrix2 (b j)).comp (fderiv ℝ (fderiv ℝ G) y) :=
    ((ContinuousLinearMap.apply ℝ Matrix2 (b j)).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [h l, h k]
  exact hs.eq (b k) (b l)

private theorem derivativeRow_sub_mul {G : E4 → Matrix2} {P Q : Fin 4 → E4 → Matrix2}
    {y : E4} (k l : Fin 4) (hG : DifferentiableAt ℝ G y)
    (hP : DifferentiableAt ℝ (P l) y) (hQ : DifferentiableAt ℝ (Q l) y) :
    derivativeRow (fun z => G z * P l z - Q l z * G z) k y =
      derivativeRow G k y * P l y + G y * derivativeRow (P l) k y -
        (derivativeRow (Q l) k y * G y + Q l y * derivativeRow G k y) := by
  change fderiv ℝ (fun z => G z * P l z - Q l z * G z) y (S4StereographicMetric.basis k) = _
  let b := S4StereographicMetric.basis k
  have h := congrArg (fun L : E4 →L[ℝ] Matrix2 => L b)
    (fderiv_fun_sub
      (KnotHolonomy.Dots.Development.GaugeGeometry.matrix_differentiableAt_mul hG hP)
      (KnotHolonomy.Dots.Development.GaugeGeometry.matrix_differentiableAt_mul hQ hG))
  exact h.trans (congrArg₂ (· - ·) (matrix_fderiv_mul_apply hG hP) (matrix_fderiv_mul_apply hQ hG))

private theorem classical_gauge_curvature {W : Set E4} (hW : IsOpen W) {C : E4 → SU2}
    {P Q : Fin 4 → E4 → Matrix2}
    (hG : ContDiffOn ℝ ∞ (gram C) W)
    (hP : ∀ k, ContDiffOn ℝ ∞ (P k) W) (hQ : ∀ k, ContDiffOn ℝ ∞ (Q k) W)
    (hrow : ∀ k y, y ∈ W → derivativeRow (gram C) k y = gram C y * P k y - Q k y * gram C y)
    {y : E4} (hy : y ∈ W) (k l : Fin 4) :
    curvature Q k l y = gram C y * curvature P k l y * gramInv C y := by
  have hN := hW.mem_nhds hy
  have hGd := (hG.contDiffAt hN).differentiableAt (by simp)
  have hPd (i : Fin 4) := ((hP i).contDiffAt hN).differentiableAt (by simp)
  have hQd (i : Fin 4) := ((hQ i).contDiffAt hN).differentiableAt (by simp)
  have hd (i j : Fin 4) :
      derivativeRow (derivativeRow (gram C) j) i y =
        derivativeRow (gram C) i y * P j y + gram C y * derivativeRow (P j) i y -
          (derivativeRow (Q j) i y * gram C y + Q j y * derivativeRow (gram C) i y) := by
    have he : derivativeRow (gram C) j =ᶠ[𝓝 y] (fun z => gram C z * P j z - Q j z * gram C z) :=
      (hW.eventually_mem hy).mono fun z hz => hrow j z hz
    calc
      _ = derivativeRow (fun z => gram C z * P j z - Q j z * gram C z) i y :=
        congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis i)) he.fderiv_eq
      _ = _ := derivativeRow_sub_mul i j hGd (hPd j) (hQd j)
  have hs := row_derivative_commutes hW hG hy k l
  rw [hd k l, hd l k, hrow k y hy, hrow l y hy] at hs
  have he : gram C y * curvature P k l y - curvature Q k l y * gram C y = 0 := by
    calc
      _ = ((gram C y * P k y - Q k y * gram C y) * P l y +
          gram C y * derivativeRow (P l) k y -
          (derivativeRow (Q l) k y * gram C y + Q l y * (gram C y * P k y - Q k y * gram C y))) -
        ((gram C y * P l y - Q l y * gram C y) * P k y +
          gram C y * derivativeRow (P k) l y -
          (derivativeRow (Q k) l y * gram C y + Q k y * (gram C y * P l y - Q l y * gram C y))) := by
        simp only [curvature, nativeMatrixCurvature]
        noncomm_ring
      _ = 0 := sub_eq_zero.mpr hs
  have hc := congrArg (fun M : Matrix2 => M * gramInv C y) (sub_eq_zero.mp he)
  simpa only [mul_assoc, gram_mul_inv, mul_one] using hc.symm


private theorem operator_smooth_iff {f : E4 → Matrix2} {W : Set E4} :
    operatorSmooth f W ↔ ContDiffOn ℝ ∞ f W :=
  ⟨fun h => matrixOfEntries.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (operator_smooth_entry h a)),
    fun h => operator_smooth_of_entries fun a b => (matrixEntry a b).contDiff.comp_contDiffOn h⟩

private theorem operator_row_eq {f : E4 → Matrix2} {W : Set E4} (hf : operatorSmooth f W)
    (hW : IsOpen W) {y : E4} (hy : y ∈ W) (k : Fin 4) :
    operatorRow f k y = derivativeRow f k y := by
  ext a b
  rw [operator_row_entry hf hW hy a b k]
  have hd := ((operator_smooth_iff.mp hf).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have he := ((matrixEntry a b).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  exact congrArg (fun L : E4 →L[ℝ] ℂ => L (S4StereographicMetric.basis k)) he

private theorem operator_curvature_eq {F : Fin 4 → E4 → Matrix2} {W : Set E4}
    (hF : ∀ a, operatorSmooth (F a) W) (hW : IsOpen W) {y : E4} (hy : y ∈ W) (k l : Fin 4) :
    operatorCurvature F k l y = curvature F k l y := by
  simp only [operatorCurvature, curvature, nativeMatrixCurvature,
    operator_row_eq (hF _) hW hy]

private theorem dcut_subset_din (R : ℝ) : Dcut R ⊆ Din R := by
  intro y hy
  simpa only [Metric.mem_ball, dist_zero_right] using hy.2

theorem the_actual_sphere_clutch_keeps_its_literal_curvature_pullback : ExpectedActualType5 := by
  dsimp only [ExpectedActualType5]
  intro R hR C hC Ain Aout hA hrow y hy k l
  let P : Fin 4 → E4 → Matrix2 := fun k x => matrixRead (Ain k x)
  let Q : Fin 4 → E4 → Matrix2 := fun k x => matrixRead (Aout k x)
  let B : Fin 4 → E4 → Matrix2 := fun k x => matrixRead (pullCoeffs Aout k x)
  have hP (k : Fin 4) : ContDiffOn ℝ ∞ (P k) (Dcut R) :=
    (colorRead.contDiff.comp_contDiffOn (hA true k)).mono (dcut_subset_din R)
  have hQ (k : Fin 4) : ContDiffOn ℝ ∞ (Q k) (Dout R) :=
    colorRead.contDiff.comp_contDiffOn (hA false k)
  have ht := the_actual_infinity_transition_has_its_same_conformal_jacobian.2.1
  have hQo (k : Fin 4) : operatorSmooth (Q k) (Dout R) := operator_smooth_iff.mpr (hQ k)
  have hpull := the_actual_infinity_pullback_keeps_its_same_classical_curvature
    (Dout R) (Dcut R) Q Metric.isOpen_ball (dcut_open R) (fun _ hy => dcut_ne hR hy)
    (dcut_maps_out hR) ht hQo
  have hBo (k : Fin 4) : operatorSmooth (B k) (Dcut R) := by
    simpa only [B, read_pullCoeffs, Q, operatorSmooth] using hpull.1 k
  have hB (k : Fin 4) := operator_smooth_iff.mp (hBo k)
  refine ⟨?_, classical_gauge_curvature (dcut_open R) (gram_smooth hC) hP hB hrow hy k l⟩
  change curvature B k l y = ∑ i : Fin 4, ∑ j : Fin 4,
    (jacobian y i k * jacobian y j l) • curvature Q i j (transition y)
  have hval := hpull.2 y hy k l
  let Bo : Fin 4 → E4 → Matrix2 := fun i x => ∑ a : Fin 4, jacobian x a i • Q a (transition x)
  change operatorCurvature Bo k l y = ∑ i : Fin 4, ∑ j : Fin 4,
    (jacobian y i k * jacobian y j l) • operatorCurvature Q i j (transition y) at hval
  have hEq : Bo = B := funext fun i => funext fun y => (read_pullCoeffs Aout i y).symm
  rw [hEq, operator_curvature_eq hBo (dcut_open R) hy] at hval
  simpa only [operator_curvature_eq hQo Metric.isOpen_ball (dcut_maps_out hR hy)] using hval


theorem the_actual_sphere_fields_build_their_same_native_su2_connection : ExpectedActualType6 := by
  dsimp only [ExpectedActualType6]
  intro R hR C hC Ain Aout hA hrow
  have hCover := the_actual_sphere_balls_cover_and_index_the_same_points R hR
  have hCocycle := the_actual_sphere_clutch_supplies_its_same_unitary_cocycle R hR C hC
  refine ⟨nativeForm Ain Aout, fun i a b x v _ => nativeForm_exact Ain Aout i a b x v,
    nativeForm_smooth hA, native_gauge_row hR hC hrow, ?_⟩
  obtain ⟨Zℝ, Zℂ, hBaseR, hBaseC, hIndexR, hIndexC, hCoordC, hCoordR, hCore, hNative⟩ :=
    same_fundamental_cocycle_builds_native_SU2_connection S4 Bool (U R) (idx R) (clutch C)
      (nativeForm Ain Aout) (u_open R) hCover.2.2.2.1 hCocycle.1 hCocycle.2.1
      hCocycle.2.2.2 hCocycle.2.2.1 (nativeForm_smooth hA) (native_gauge_row hR hC hrow)
  refine ⟨Zℝ, Zℂ, hBaseR, hBaseC, hIndexR, hIndexC, ?_, ?_, hCore, hNative⟩
  · intro i j x v
    exact congrArg (fun L : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model => L v) (hCoordC i j x)
  · intro i j x v
    rw [hCoordR]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection






