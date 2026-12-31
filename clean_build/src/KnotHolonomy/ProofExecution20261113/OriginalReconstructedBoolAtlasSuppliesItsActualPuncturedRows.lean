import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive

noncomputable section

open Set Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped Classical _root_.Topology Manifold ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric (S4 basis sphereMap)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection originalCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open ASDGeometry (pairFirst pairSecond complementaryPair)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalReconstructedBoolAtlasSuppliesItsActualPuncturedRows

def ExpectedWholeB2630 : Prop :=
  let I := 𝓘(ℝ, E4)
  ∀ (Rb : ℝ) (Arad Breg : Fin 4 → E4 → V)
    (Frad : E4 → Fin 4 → Fin 4 → V) (b : E4) (fEnergy : E4 → ℝ)
    (Zℝ : VectorBundleCore ℝ S4 ASDSectors.SU2Model Bool)
    (aForm : Bool → Fin 2 → Fin 2 → (p : S4) → TangentSpace I p →L[ℝ] ℂ),
    let Vinner := Metric.ball (0 : E4) (Rb * (3 / 32))
    let Vouter := Metric.ball (0 : E4) (32 / Rb)
    let Out : Set S4 := RoundS4CyclicGeometry.chartZero '' Vouter
    let Inn : Set S4 := RoundS4CyclicGeometry.chartInfinity '' Vinner
    let Ainner := fun (i : Fin 4) (y : E4) => Rb⁻¹ • Breg i (Rb⁻¹ • y)
    let Jinner := fun j i => derivativeRow (Ainner i) j
    let Finner := fun y i j =>
      curvatureRow (fun k => Ainner k y) (fun k l => Jinner k l y) i j
    let chartSet := fun i : Bool => if i then Inn else Out
    let coord := fun (i : Bool) (p : S4) =>
      if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p
    let actualFields := fun (i : Bool) k => if i then Ainner k else Arad k
    0 < Rb →
    (∀ k, ContDiff ℝ ∞ (Arad k)) →
    (∀ i, ContDiffOn ℝ ∞ (Ainner i) Vinner) →
    (∀ y ∈ Vinner, ∀ q : Fin 6,
      Finner y (pairFirst q) (pairSecond q) +
        Finner y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
    (∀ x k l, Frad x k l = originalCurvature Arad k l x) →
    (∀ x (q : Fin 6), Frad x (pairFirst q) (pairSecond q) +
      Frad x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
    (∀ x, coordinateTwoSquare (Frad x) = fEnergy (x - b)) →
    IsOpen Out → IsOpen Inn → Out ∪ Inn = (univ : Set S4) →
    (∀ c (l k : Fin 2) p w, p ∈ chartSet c →
      aForm c l k p w = ∑ j : Fin 4,
        (show E4 from mfderiv I 𝓘(ℝ, E4) (coord c) p w) j •
          (matrixRead (actualFields c j (coord c p))) l k) →
    Zℝ.baseSet = chartSet →
    Zℝ.indexAt = (fun p => if p ∈ Out then false else true) →
    let chartMap := fun c : Bool =>
      if c then RoundS4CyclicGeometry.chartInfinity else RoundS4CyclicGeometry.chartZero
    let Wout := Metric.ball (0 : E4) (32 / Rb)
    let Win := Vinner
    let Out' := sphereMap false '' Wout
    let Inn' := sphereMap true '' Win
    let P := fun c : Bool => if c then Win else Wout
    let C := fun c : Bool => if c then dilatedConnection Rb⁻¹ Breg else Arad
    let coord' := fun (c : Bool) (p : S4) => S4NativeGlobalCurvature.chartOPH c p
    let curvature := fun c (x : E4) j l => curvatureRow (fun k => C c k x)
      (fun k m => fderiv ℝ (C c m) x (basis k)) j l
    (∀ c, chartMap c = sphereMap c) ∧
    (∀ c, coord c = coord' c) ∧
    (∀ c x, coord' c (sphereMap c x) = x) ∧
    (∀ y i j, Finner y i j = originalCurvature (dilatedConnection Rb⁻¹ Breg) i j y) ∧
    IsOpen Out' ∧ IsOpen Inn' ∧ Out' ∪ Inn' = (univ : Set S4) ∧
    (∀ c k, ContDiffOn ℝ ∞ (C c k) (P c)) ∧
    (∀ c x, x ∈ P c → ∀ q : Fin 6,
      curvature c x (pairFirst q) (pairSecond q) +
        curvature c x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
    (∀ c (l k : Fin 2) p w, p ∈ (if c then Inn' else Out') →
      aForm c l k p w = ∑ j : Fin 4,
        (show E4 from mfderiv I 𝓘(ℝ, E4) (coord' c) p w) j •
          (matrixRead (C c j (coord' c p))) l k) ∧
    (∀ x ∈ Wout, coordinateTwoSquare (curvature false x) = fEnergy (x - b)) ∧
    Zℝ.baseSet = (fun c : Bool => if c then Inn' else Out') ∧
    Zℝ.indexAt = (fun p => if p ∈ Out' then false else true)


set_option maxHeartbeats 3500000 in
theorem the_same_reconstructed_bool_atlas_supplies_its_actual_punctured_rows :
    ExpectedWholeB2630 := by
  classical
  intro Rb Arad Breg Frad b fEnergy Zℝ aForm Vinner Vouter Out Inn Ainner Jinner Finner
    chartSet coord actualFields _ hArad hInner hInnerASD hFrad hOuterASD hOuterEnergy
    hOutOpen hInnOpen hCover haForm hBase hIndex
    chartMap Wout Win Out' Inn' P C coord' curvature
  obtain ⟨hZero, hInfinity, _, _⟩ := S4StereographicTransitionPositive.actual_chart_transition
  have hChart (c : Bool) : chartMap c = sphereMap c := by
    cases c
    · exact hZero
    · exact hInfinity
  have hCoord (c : Bool) : coord c = coord' c := by
    cases c <;> rfl
  have hRead (c : Bool) (x : E4) : coord' c (sphereMap c x) = x := by
    cases c
    · rw [← hZero]
      exact RoundS4CyclicGeometry.chartZero_inverse x
    · rw [← hInfinity]
      exact RoundS4CyclicGeometry.chartInfinity_inverse x
  have hOut : Out = Out' := congrArg (fun f : E4 → S4 => f '' Vouter) hZero
  have hInn : Inn = Inn' := congrArg (fun f : E4 → S4 => f '' Vinner) hInfinity
  have hInnerCurv (y : E4) (i j : Fin 4) :
      Finner y i j = originalCurvature (dilatedConnection Rb⁻¹ Breg) i j y := rfl
  have hFalse (x : E4) (i j : Fin 4) : curvature false x i j = Frad x i j :=
    (show curvature false x i j = originalCurvature Arad i j x from rfl).trans (hFrad x i j).symm
  have hTrue (y : E4) (i j : Fin 4) : curvature true y i j = Finner y i j := rfl
  refine ⟨hChart, hCoord, hRead, hInnerCurv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hOut]
    exact hOutOpen
  · rw [← hInn]
    exact hInnOpen
  · rw [← hOut, ← hInn]
    exact hCover
  · intro c k
    cases c
    · exact (hArad k).contDiffOn
    · exact hInner k
  · intro c x hx q
    cases c
    · simpa only [hFalse] using hOuterASD x q
    · simpa only [hTrue] using hInnerASD x hx q
  · intro c l k p w hp
    have hp' : p ∈ chartSet c := by
      rw [← hOut, ← hInn] at hp
      exact hp
    cases c
    · exact haForm false l k p w hp'
    · exact haForm true l k p w hp'
  · intro x _
    have hCurvature : curvature false x = Frad x := funext (fun i => funext (hFalse x i))
    exact (congrArg coordinateTwoSquare hCurvature).trans (hOuterEnergy x)
  · rw [← hOut, ← hInn]
    exact hBase
  · rw [← hOut]
    exact hIndex

end KnotHolonomy.ProofExecution20261113.OriginalReconstructedBoolAtlasSuppliesItsActualPuncturedRows

