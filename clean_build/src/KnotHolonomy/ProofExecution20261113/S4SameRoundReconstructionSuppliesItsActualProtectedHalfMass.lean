import KnotHolonomy.ProofExecution20261113.S4SameInnerFilledConnectionSuppliesItsActualSphereIntegral
import KnotHolonomy.ProofExecution20261113.OriginalRoundEnergyReadsItsActualGlobalFlatDensity
import KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow

noncomputable section

open Module (Basis)
open Filter Set Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric (S4 sphereMap basis conformalDensity physicalFiberSquare roundInner)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open scoped S4RoundVolume ENNReal _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise
  Bundle InnerProductSpace BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.S4SameRoundReconstructionSuppliesItsActualProtectedHalfMass

set_option backward.isDefEq.respectTransparency false
universe v

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalCurvature)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet (MatrixThirdJet)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests (pointwiseJetCurvature)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd actualGaugeRows matrixRead)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option linter.unusedVariables false in
def ExpectedWholeB2600 : Prop :=
  let I := 𝓘(ℝ, E4)
  let F := ASDSectors.SU2Model
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let coord := fun (c : Bool) (p : S4) => S4NativeGlobalCurvature.chartOPH c p
  ∀ (ι : Type v) (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Z : VectorBundleCore ℝ S4 F ι) (sm : Z.IsContMDiff I ∞)
    (trans : ι → ι → S4 → M)
    (a : ι → Fin 2 → Fin 2 → (p : S4) → TangentSpace I p →L[ℝ] ℂ)
    (A : CovariantDerivative I F N.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (σ : (p : S4) → N.Fiber p),
      ContMDiff I 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p)) →
      ∀ (p : S4) (w : TangentSpace I p),
        A (fun q => f q • σ q) p w = f p • A σ p w + (mvfderiv I f p w) • σ p),
    letI : Z.IsContMDiff I ∞ := sm
    letI : ∀ p : S4, NormedAddCommGroup (Z.Fiber p) :=
      fun _ => inferInstanceAs (NormedAddCommGroup F)
    letI : ∀ p : S4, NormedSpace ℝ (Z.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ F)
    let form := fun i (p : S4) (w : TangentSpace I p) => Matrix.of (fun j k => a i j k p w)
    ∀ AZ : CovariantDerivative I F Z.Fiber,
      N.Fiber = Z.Fiber →
      HEq N.totalTopology Z.toTopologicalSpace →
      HEq N.fiberBundle Z.fiberBundle →
      HEq N.realVectorBundle Z.vectorBundle →
      (∀ p : S4, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup F)) →
      (∀ p : S4, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F)) →
      (∀ p : S4, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ F)) →
      HEq A AZ →
      (∀ i j p (w : F), Z.coordChange i j p w = Matrix.toEuclideanLin (trans j i p) w) →
      (∀ (i : ι) (σ : (p : S4) → Z.Fiber p) (p : S4), p ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun q : S4 => (⟨q,σ q⟩ : Z.TotalSpace)) p →
        ∀ w : TangentSpace I p,
          ((Z.localTriv i) (⟨p,AZ σ p w⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ,F)
                (fun q : S4 => ((Z.localTriv i) (⟨q,σ q⟩ : Z.TotalSpace)).2) p w) +
              Matrix.toEuclideanLin (form i p w) (((Z.localTriv i) (⟨p,σ p⟩ : Z.TotalSpace)).2)) →
      ∀ (index : Bool → ι) (anchor : Bool → S4) (b : E4) (fEnergy : E4 → ℝ)
        (Arad : Fin 4 → E4 → ASDAdjoint.AdjointModel),
        ∀ (R CG : ℝ) (scale cut : ℕ → ℝ) (sC : ℕ → ℕ)
          (Ainv : Fin 4 → E4 → V) (Finv : E4 → Fin 4 → Fin 4 → V)
          (U outside : ℕ → E4 → SU2) (outer soft : ℕ → Fin 4 → E4 → V)
          (softF : ℕ → E4 → Fin 4 → Fin 4 → V) (v : ℕ → MatrixThirdJet)
          (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
          (a : ℕ → Fin 4 → X₃) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (energy : ℕ → ℝ) (energyLim : ℝ)
          (w : Fin 4 → X₂) (w₄ : Fin 4 → Lp V 4 μ) (Freg : E4 → Fin 4 → Fin 4 → V)
          (Breg : Fin 4 → E4 → V),
          let Pout := {x : E4 | x ≠ 0}
          let Wreg := Metric.ball (0 : E4) (1 / 8)
          let μreg := (volume : Measure E4).restrict Wreg
          let normA := fun n => dilatedConnection R (soft n)
          0 < R → 0 ≤ CG → StrictMono sC → (∀ n, 0 < scale (sC n)) →
          Tendsto cut atTop (𝓝 0) →
          (∀ i, ContinuousOn (Ainv i) Pout) →
          (∀ i j, ContinuousOn (fun x => Finv x i j) Pout) →
          (∀ i j, ContinuousOn (fun x => Freg x i j) Wreg) →
          (∀ n, ContDiffOn ℝ ∞ (fun x : E4 => (outside (sC n) x : Matrix2)) Pout) →
          (∀ n i x, x ≠ 0 →
            direction (fun y => (outside (sC n) y : Matrix2)) i x =
              overlapRelativeRow (fun y => (outside (sC n) y : Matrix2)) (outer (sC n))
                (fun j y => scale (sC n) • Ainv j (scale (sC n) • y)) i x) →
          (∀ᶠ n in atTop, ∀ x : E4, 3 * cut (sC n) < ‖x‖ →
            (∀ i, soft (sC n) i x = (scale (sC n))⁻¹ • outer (sC n) i ((scale (sC n))⁻¹ • x)) ∧
            ∀ i j, softF (sC n) x i j =
              actualAd (outside (sC n) ((scale (sC n))⁻¹ • x)) (Finv x i j)) →
          (∀ n i j x, originalCurvature (normA (sC n)) i j x = R ^ 2 • softF (sC n) (R • x) i j) →
          (∀ n, weakJet (v (sC n)) ∧ Measurable (U (sC n)) ∧
            ((fun x : E4 => (v (sC n)).1 x) =ᵐ[μ] fun x => (U (sC n) x : Matrix2)) ∧
            (∀ᵐ x ∂μ, actualGaugeRows (U (sC n) x)
              (fun i => normA (sC n) i x) (fun k i => direction (normA (sC n) i) k x)
              (fun i => (v (sC n)).2.1 i x) (fun k i => (v (sC n)).2.2 i k x)
              (fun i => (a (sC n) i).val.1 x) (fun k i => (a (sC n) i).val.2 k x)) ∧
            (∀ᵐ x ∂μ, ∀ i j, pointwiseJetCurvature (fun k => (a (sC n) k).val) i j x =
              actualAd (U (sC n) x) (originalCurvature (normA (sC n)) i j x))) →
          Tendsto energy atTop (𝓝 energyLim) →
          (∀ᶠ n in atTop, ‖(fun i => (P₃₂ (a (sC n) i)).val)‖ + ‖a₄ (sC n)‖ ≤ CG * Real.sqrt (energy (sC n))) →
          (∀ (z : X₃), ((fun x : E4 => (P₃₂ z).val.1 x) =ᵐ[μ] fun x => z.val.1 x) ∧
            ∀ i, (fun x : E4 => (P₃₂ z).val.2 i x) =ᵐ[μ] fun x => z.val.2 i x) →
          (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] fun x => (w i).val.1 x) →
          (∀ i, Tendsto (fun n => eLpNorm
            (fun x => (a (sC n) i).val.1 x - (w i).val.1 x) 3 μ) atTop (𝓝 0)) →
          (∀ l k (L : Lp V 2 μ →L[ℝ] ℝ),
            Tendsto (fun n => L ((P₃₂ (a (sC n) k)).val.2 l)) atTop (𝓝 (L ((w k).val.2 l)))) →
          (∀ᵐ x ∂μreg, ∀ i j, Freg x i j = pointwiseJetCurvature (fun k => (w k).val) i j x) →
          (∀ i, ContDiffOn ℝ ∞ (Breg i) Wreg) →
          (∀ x ∈ Wreg, ∀ i j, Freg x i j = originalCurvature Breg i j x) →
          let fInv := fun y : E4 => ((‖y‖ ^ 2)⁻¹) ^ 4 *
            fEnergy (S4StereographicTransitionPositive.transition y - b)
          (∀ y : E4, y ≠ 0 → coordinateTwoSquare (Finv y) = fInv y) →
          let Vphys := Metric.ball (0 : E4) (R * (1 / 8))
          let Vinner := Metric.ball (0 : E4) (R * (3 / 32))
          let Ainner := dilatedConnection R⁻¹ Breg
          let Finner := fun y i j => originalCurvature Ainner i j y
          let νinner := (volume : Measure E4).restrict Vinner
        let Wout := Metric.ball (0 : E4) (32 / R)
        let Win := Vinner
        let Out := sphereMap false '' Wout
        let Inn := sphereMap true '' Win
        let P := fun c : Bool => if c then Win else Wout
        let C := fun c : Bool => if c then Ainner else Arad
        let curvature := fun c (x : E4) j l => curvatureRow (fun k => C c k x)
          (fun k m => fderiv ℝ (C c m) x (basis k)) j l
        IsOpen Out → Out ∪ Inn = (univ : Set S4) →
        (∀ c, Z.indexAt (anchor c) = index c) →
        (∀ c, MapsTo (sphereMap c) (P c) (Z.baseSet (index c))) →
        (∀ c k, ContDiffOn ℝ ∞ (C c k) (P c)) →
        (∀ c x, x ∈ P c → ∀ q : Fin 6,
          curvature c x (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
          curvature c x (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) →
        (∀ c p w, p ∈ sphereMap c '' P c →
          form (index c) p w = ∑ j : Fin 4,
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord c p)
              (mfderiv I 𝓘(ℝ,E4) (coord c) p w)) j • matrixRead (C c j (coord c p))) →
        Integrable fEnergy (volume : Measure E4) →
        (∀ x ∈ Wout, coordinateTwoSquare (curvature false x) = fEnergy (x - b)) →
        (∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} →
          IntegrableOn fInv Q (volume : Measure E4) ∧
          (∫ x in Q, fInv x ∂(volume : Measure E4)) =
            ∫ y in S4StereographicTransitionPositive.transition '' Q, fEnergy (y - b) ∂(volume : Measure E4)) →
        ∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (TangentSpace I p) ℂ (Fin 4))
          (up : S4 → ℂ),
          (∀ (p₀ p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N p₀).baseSet)
            (e : Fin 4 → TangentSpace I p),
            let K := fun i j : Fin 4 =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC
                p₀ p hp (exteriorPower.ιMulti ℝ 2 ![e i, e j])
            wedgeForm p e = (2 : ℂ) * Matrix.trace
              (K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2)) →
          (∀ (p : S4) (e : Fin 4 → TangentSpace I p),
            wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * up p) →
          Integrable up S4RoundVolume.roundVolume →
          let energyUp := fun p : S4 => (up p).re / 2
          let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (v w : TangentSpace I p) =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a p hp
                (exteriorPower.ιMulti ℝ 2 ![v,w])
          (∀ p, 0 ≤ energyUp p) →
          (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (e : Basis (Fin 4) ℝ (TangentSpace I p)),
            (e.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
              ∀ i j, roundInner p (e i) (e j) = if i = j then 1 else 0) →
            energyUp p = ∑ j : Fin 6, physicalFiberSquare
              (K a p hp (e (ASDGeometry.pairFirst j)) (e (ASDGeometry.pairSecond j)))) →
          ∀ q : ℕ → E4 → ℝ,
            (∀ x, 0 ≤ fEnergy x) →
            (∀ n, Integrable (q n) (volume : Measure E4)) → (∀ n x, 0 ≤ q n x) →
            (∀ W : ℝ, 0 < W →
              Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) W, ‖q n x - fEnergy x‖)
                atTop (𝓝 0)) →
          ((fun y => coordinateTwoSquare (Finner y)) =ᵐ[νinner] fInv) ∧
          (∀ c x, x ∈ P c →
            energyUp (sphereMap c x) * conformalDensity x = coordinateTwoSquare (curvature c x)) ∧
          Integrable energyUp S4RoundVolume.roundVolume ∧
          (∫ p in Out, energyUp p ∂S4RoundVolume.roundVolume) =
            (∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4)) ∧
          (∫ p in Outᶜ, energyUp p ∂S4RoundVolume.roundVolume) =
            (∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4)) ∧
          ((∫ p, energyUp p ∂S4RoundVolume.roundVolume) =
            ∫ x, fEnergy x ∂(volume : Measure E4)) ∧
          ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
            fun x => fEnergy (x - b)) ∧
          (0 < ∫ x, fEnergy x ∂(volume : Measure E4) →
            ∃ Rwin : ℝ, 1 < Rwin ∧
              (∫ p, energyUp p ∂S4RoundVolume.roundVolume) / 2 <
                (∫ x in Metric.closedBall (0 : E4) Rwin, fEnergy x) ∧
              ∀ᶠ n in atTop, (∫ p, energyUp p ∂S4RoundVolume.roundVolume) / 2 ≤
                ∫ x in Metric.closedBall (0 : E4) Rwin, q n x)


theorem the_same_round_reconstruction_supplies_its_actual_protected_halfmass :
    ExpectedWholeB2600.{v} := by
  intro ι N Z sm trans aForm A hA hC
    form AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA hTransition hLocalFrame
    index anchor b fEnergy Arad R CG scale cut sC Ainv Finv U outside outer soft softF vJets
    X₂ X₃ P₃₂ a a₄ energy energyLim w w₄ Freg Breg
    Pout Wreg μreg normA hR hCG hsC hScale hCut hAinv hFinv hFregCont
    hOutside hRow hExterior hCurvRows hGauge hEnergy hBound hRead hW4 hStrong hWeak hFreg
    hBreg hCurvature fInv hInvPoint Vphys Vinner Ainner Finner νinner
    Wout Win Out Inn P C curvature hOpen hCover hIndex hMaps hSmooth hASD hForm hFlat hRad
    hJacobian wedgeForm up hWedge hVolume hUp energyUp K hEnergyNonneg hAllBasis
    q hFlatNonneg hq hqNonneg hqLocal
  obtain ⟨hInner, hChart, hEnergyUp, hOuterIntegral, hInnerIntegral, hTotal⟩ :=
    S4SameInnerFilledConnectionSuppliesItsActualSphereIntegral.the_same_inner_filled_connection_supplies_its_actual_sphere_integral.{v}
      ι N Z sm trans aForm A hA hC AZ
      hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA hTransition hLocalFrame
      index anchor b fEnergy Arad R CG scale cut sC Ainv Finv U outside outer soft softF vJets
      X₂ X₃ P₃₂ a a₄ energy energyLim w w₄ Freg Breg
      hR hCG hsC hScale hCut hAinv hFinv hFregCont
      hOutside hRow hExterior hCurvRows hGauge hEnergy hBound hRead hW4 hStrong hWeak hFreg
      hBreg hCurvature hInvPoint hOpen hCover hIndex hMaps hSmooth hASD hForm hFlat hRad
      hJacobian wedgeForm up hWedge hVolume hUp
  have hInnerCurvature (x : E4) : curvature true x = Finner x := rfl
  have hOuterChart (x : E4) (hx : x ∈ Wout) :
      energyUp (sphereMap false x) * conformalDensity x = coordinateTwoSquare (curvature false x) :=
    hChart false x hx
  have hInnerChart (x : E4) (hx : x ∈ Win) :
      energyUp (sphereMap true x) * conformalDensity x = coordinateTwoSquare (Finner x) :=
    (hChart true x (show x ∈ P true from hx)).trans (congrArg coordinateTwoSquare (hInnerCurvature x))
  obtain ⟨_, _, _, _, _, _, _, hGlobalChart, _, _⟩ :=
    OriginalRoundEnergyReadsItsActualGlobalFlatDensity.the_same_round_energy_reads_its_actual_global_flat_density
      R b fEnergy up (curvature false) Finner hR hOpen hCover hFlat hUp hRad
      hOuterChart hInnerChart hInner hJacobian
  obtain ⟨_, hProtected⟩ :=
    OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow.the_same_shifted_sphere_energy_supplies_its_actual_protected_window.{0}
      N A hA hC energyUp hEnergyUp hEnergyNonneg hAllBasis b fEnergy q
      hGlobalChart hFlat hFlatNonneg hq hqNonneg hqLocal
  exact ⟨hInner, hChart, hEnergyUp, hOuterIntegral, hInnerIntegral, hTotal, hGlobalChart, hProtected⟩

end KnotHolonomy.ProofExecution20261113.S4SameRoundReconstructionSuppliesItsActualProtectedHalfMass
