import KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead bracket curvatureRow)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram nativePairRead)
open OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeSixSignedRowsAndFirstJetsAreExactlyTheQuaternionTestInputs

private theorem row_read
    (L : V →ₗ[ℝ] Quaternion ℝ)
    (hb : ∀ x y, L (bracket x y) = L x * L y - L y * L x)
    (v : Fin 4 → V) (d : Fin 4 → Fin 4 → V)
    (A : Fin 4 → Quaternion ℝ) (hA : ∀ j, A j = L (v j))
    (i j : Fin 4) :
    L (curvatureRow v d i j) =
      L (d i j) - L (d j i) + A i * A j - A j * A i := by
  rw [curvatureRow, map_add, map_sub, hb, hA i, hA j, add_sub_assoc]

private theorem signed_read
    (L : V →ₗ[ℝ] Quaternion ℝ)
    (ε : ℝ) (G : Gram) (K : Fin 6 → V) (R : Fin 6 → Quaternion ℝ)
    (hR : ∀ q, L (K q) = R q)
    (p : Fin 6)
    (hK : K p + ε • (∑ q : Fin 6, physicalHodgeCoefficient G p q • K q) = 0) :
    R p + ε • (∑ q : Fin 6, physicalHodgeCoefficient G p q • R q) = 0 := by
  have he := congrArg L hK
  simpa only [map_add, map_smul, map_sum, map_zero, hR] using he

theorem the_native_six_signed_rows_and_first_jets_are_exactly_the_quaternion_test_inputs :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  let T := fun x : V => ψ (matrixRead x)
  ∀ (ε : ℝ) (H : E4 → Gram) (U : Set E4), IsOpen U → U ⊆ Ball →
  ∀ J : Fin 4 → Jet 2, (∀ j, weakJet (J j)) →
  ∀ F : Fin 4 → E4 → V,
    (∀ j, F j =ᵐ[volume.restrict U] fun z => (J j).1 z) →
  let K := fun z => nativePairRead
    (curvatureRow (fun j => (J j).1 z) (fun i j => (J j).2 i z))
  (∀ᵐ z ∂μ, ∀ p : Fin 6, K z p +
    ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q • K z q) = 0) →
  let A := fun j z => T (F j z)
  let a := fun i j z => T ((J j).2 i z)
  let R := fun z i j => a i j z - a j i z + A i z * A j z - A j z * A i z
  (∀ O : Set E4, IsOpen O → O ⊆ U →
    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
      weakSixLocalDirection O (A j) (a i j) i) ∧
  (∀ᵐ z ∂(volume.restrict U), ∀ p : Fin 6,
    R z (pairFirst p) (pairSecond p) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
        R z (pairFirst q) (pairSecond q)) = 0) := by
  intro ρ ψ hρ hψ T ε H U _hU hUB J hJ F hF K hK A a R
  obtain ⟨_, halg, htest⟩ :=
    the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set
      ρ ψ hρ hψ
  let L : V →ₗ[ℝ] Quaternion ℝ :=
    { toFun := T
      map_add' := fun x y => (halg x y).2.1
      map_smul' := fun c x => (halg x x).2.2.2 c }
  have hb (x y : V) : L (bracket x y) = L x * L y - L y * L x :=
    (halg x y).2.2.1
  constructor
  · intro O hO hOU i j
    have he : ∀ᵐ z ∂(volume.restrict O), F j z = (J j).1 z :=
      ae_mono (Measure.restrict_mono hOU le_rfl) (hF j)
    exact htest (J j) (hJ j) O hO (hOU.trans hUB) (F j) he i
  · have hle : (volume : Measure E4).restrict U ≤ μ :=
      Measure.restrict_mono hUB le_rfl
    have hrep : ∀ᵐ z ∂(volume.restrict U), ∀ j, F j z = (J j).1 z :=
      ae_all_iff.mpr hF
    filter_upwards [ae_mono hle hK, hrep] with z hz hFz
    have hA (j : Fin 4) : A j z = L ((J j).1 z) :=
      congrArg L (hFz j)
    have hR (q : Fin 6) : L (K z q) = R z (pairFirst q) (pairSecond q) :=
      row_read L hb (fun j => (J j).1 z) (fun i j => (J j).2 i z)
        (fun j => A j z) hA (pairFirst q) (pairSecond q)
    intro p
    exact signed_read L ε (H z) (K z)
      (fun q => R z (pairFirst q) (pairSecond q)) hR p (hz p)

private theorem checkedExpected :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  let T := fun x : V => ψ (matrixRead x)
  ∀ (ε : ℝ) (H : E4 → Gram) (U : Set E4), IsOpen U → U ⊆ Ball →
  ∀ J : Fin 4 → Jet 2, (∀ j, weakJet (J j)) →
  ∀ F : Fin 4 → E4 → V,
    (∀ j, F j =ᵐ[volume.restrict U] fun z => (J j).1 z) →
  let K := fun z => nativePairRead
    (curvatureRow (fun j => (J j).1 z) (fun i j => (J j).2 i z))
  (∀ᵐ z ∂μ, ∀ p : Fin 6, K z p +
    ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q • K z q) = 0) →
  let A := fun j z => T (F j z)
  let a := fun i j z => T ((J j).2 i z)
  let R := fun z i j => a i j z - a j i z + A i z * A j z - A j z * A i z
  (∀ O : Set E4, IsOpen O → O ⊆ U →
    ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
      weakSixLocalDirection O (A j) (a i j) i) ∧
  (∀ᵐ z ∂(volume.restrict U), ∀ p : Fin 6,
    R z (pairFirst p) (pairSecond p) +
      ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
        R z (pairFirst q) (pairSecond q)) = 0) := the_native_six_signed_rows_and_first_jets_are_exactly_the_quaternion_test_inputs

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeSixSignedRowsAndFirstJetsAreExactlyTheQuaternionTestInputs
