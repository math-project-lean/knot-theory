import KnotHolonomy.ProofExecution20261113.OriginalRoundReconstructionSuppliesItsActualCanonicalWedgeClutch

noncomputable section

open Module (Basis)
open CategoryTheory DifferentialGeometry.Topology
open scoped Classical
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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalBoolAtlasSuppliesItsActualCanonicalWedgeClutch

set_option backward.isDefEq.respectTransparency false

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
def ExpectedWholeB2618 : Prop :=
  let I := 𝓘(ℝ, E4)
  let F := ASDSectors.SU2Model
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let coord := fun (c : Bool) (p : S4) => S4NativeGlobalCurvature.chartOPH c p
  ∀ (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (A : CovariantDerivative I F N.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (σ : (p : S4) → N.Fiber p),
      ContMDiff I 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p)) →
      ∀ (p : S4) (w : TangentSpace I p),
        A (fun q => f q • σ q) p w = f p • A σ p w + (mvfderiv I f p w) • σ p),
    let S := S4
    let Vec := fun p : S => TangentSpace I p
    ∀ (Zℝ : VectorBundleCore ℝ S ASDSectors.SU2Model Bool)
      (Zℂ : VectorBundleCore ℂ S ASDSectors.SU2Model Bool),
      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore →
      N.Fiber = Zℝ.Fiber →
      HEq N.totalTopology Zℝ.toTopologicalSpace →
      HEq N.fiberBundle Zℝ.fiberBundle →
      HEq N.complexVectorBundle Zℂ.vectorBundle →
      (∀ p : S, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
      (∀ p : S, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
      (∀ i j p (v w : ASDSectors.SU2Model),
        inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = inner ℂ v w) →
      (∀ (s t : (p : S) → N.Fiber p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p)) →
        ∀ (p : S) (v : Vec p), mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
    ∀ (sm : Zℝ.IsContMDiff I ∞) (changeGauge : Bool → Bool → S4 → SU2)
      (aForm : Bool → Fin 2 → Fin 2 → (p : S4) → TangentSpace I p →L[ℝ] ℂ),
    let Z := Zℝ
    letI : Z.IsContMDiff I ∞ := sm
    letI : ∀ p : S4, NormedAddCommGroup (Z.Fiber p) :=
      fun _ => inferInstanceAs (NormedAddCommGroup F)
    letI : ∀ p : S4, NormedSpace ℝ (Z.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ F)
    let form := fun i (p : S4) (w : TangentSpace I p) => Matrix.of (fun j k => aForm i j k p w)
    ∀ AZ : CovariantDerivative I F Z.Fiber,
      HEq N.realVectorBundle Z.vectorBundle →
      (∀ p : S4, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ F)) →
      HEq A AZ →
      (∀ i j p (w : F), Zℂ.coordChange i j p w =
          Matrix.toEuclideanLin (changeGauge i j p : M) w) →
      (∀ i j p (w : F), Zℝ.coordChange i j p w = Zℂ.coordChange i j p w) →
      (∀ (i : Bool) (σ : (p : S4) → Z.Fiber p) (p : S4), p ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun q : S4 => (⟨q,σ q⟩ : Z.TotalSpace)) p →
        ∀ w : TangentSpace I p,
          ((Z.localTriv i) (⟨p,AZ σ p w⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ,F)
                (fun q : S4 => ((Z.localTriv i) (⟨q,σ q⟩ : Z.TotalSpace)).2) p w) +
              Matrix.toEuclideanLin (form i p w) (((Z.localTriv i) (⟨p,σ p⟩ : Z.TotalSpace)).2)) →
      ∀ (b : E4) (fEnergy : E4 → ℝ)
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
        (∀ c k, ContDiffOn ℝ ∞ (C c k) (P c)) →
        (∀ c x, x ∈ P c → ∀ q : Fin 6,
          curvature c x (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
          curvature c x (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) →
        (∀ c (l k : Fin 2) p w, p ∈ (if c then Inn else Out) →
          aForm c l k p w = ∑ j : Fin 4,
            (show E4 from mfderiv I 𝓘(ℝ,E4) (coord c) p w) j •
              (matrixRead (C c j (coord c p))) l k) →
        Integrable fEnergy (volume : Measure E4) →
        (∀ x ∈ Wout, coordinateTwoSquare (curvature false x) = fEnergy (x - b)) →
        (∀ Q : Set E4, MeasurableSet Q → Q ⊆ {x : E4 | x ≠ 0} →
          IntegrableOn fInv Q (volume : Measure E4) ∧
          (∫ x in Q, fInv x ∂(volume : Measure E4)) =
            ∫ y in S4StereographicTransitionPositive.transition '' Q, fEnergy (y - b) ∂(volume : Measure E4)) →
          ∀ q : ℕ → E4 → ℝ,
            (∀ x, 0 ≤ fEnergy x) →
            (∀ n, Integrable (q n) (volume : Measure E4)) → (∀ n x, 0 ≤ q n x) →
            (∀ W : ℝ, 0 < W →
              Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) W, ‖q n x - fEnergy x‖)
                atTop (𝓝 0)) →
          (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
            S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0) →
          Zℝ.baseSet = (fun c : Bool => if c then Inn else Out) →
          Zℝ.indexAt = (fun p => if p ∈ Out then false else true) →
          ∀ α : ℝ, 0 < α → α ≤ (∫ x, fEnergy x ∂(volume : Measure E4)) →
          let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (v w : TangentSpace I p) =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a p hp
                (exteriorPower.ιMulti ℝ 2 ![v,w])
        ∃ (wedgeForm : (p : S4) → AlternatingMap ℝ (TangentSpace I p) ℂ (Fin 4))
          (up : S4 → ℂ),
          (∀ (p₀ p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N p₀).baseSet)
            (e : Fin 4 → TangentSpace I p),
            let K := fun i j : Fin 4 =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC
                p₀ p hp (exteriorPower.ιMulti ℝ 2 ![e i, e j])
            wedgeForm p e = (2 : ℂ) * Matrix.trace
              (K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2)) ∧
          (∀ (p : S4) (e : Fin 4 → TangentSpace I p),
            wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * up p) ∧
          Integrable up S4RoundVolume.roundVolume ∧
          let energyUp := fun p : S4 => (up p).re / 2
        (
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
                ∫ x in Metric.closedBall (0 : E4) Rwin, q n x)) ∧
        (letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
         letI : BorelSpace S := S4RoundVolume.borelSpace
         let μ := S4RoundVolume.roundVolume
         let curv := K
        (∃ anchor : Bool → S, (∀ c, Zℝ.indexAt (anchor c) = c) ∧
          ∀ c, MapsTo (S4StereographicMetric.sphereMap c) (P c) (Zℝ.baseSet c)) ∧
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
        (v w : Vec p), (curv a p hp v w).conjTranspose = -curv a p hp v w) ∧
      ∃ energyUp : S → ℝ,
        Continuous energyUp ∧
        (∀ p, 0 ≤ energyUp p ∧ up p = ((2 * energyUp p : ℝ) : ℂ)) ∧
        (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
          (b : Basis (Fin 4) ℝ (Vec p)),
          (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
          energyUp p = ∑ j : Fin 6, S4StereographicMetric.physicalFiberSquare
            (curv a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) ∧
        (∀ p, energyUp p = 0 ↔
          ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (v w : Vec p), curv a p hp v w = 0) ∧
        (∫ p, energyUp p ∂μ) =
          (4 * Real.pi ^ 2) * ((∫ p, up p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re ∧
        Integrable energyUp μ ∧ Integrable up μ ∧
        (∀ p, energyUp p = (up p).re / 2) ∧
        ((∫ p, energyUp p ∂μ) = 0 ↔
          ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (v w : Vec p), curv a p hp v w = 0)
        ∧ (∫ p, energyUp p ∂μ) = (∫ x, fEnergy x ∂(volume : Measure S4StereographicMetric.E4)) ∧
        let E4 := S4StereographicMetric.E4
        let Link := ↥(Metric.sphere (0 : E4) 1)
        let W := Metric.ball (0 : E4) 2
        let qIn := S4StereographicMetric.sphereMap true
        let qOut := S4StereographicMetric.sphereMap false
        let Frame := Fin 2 → (p : S) → N.Fiber p
        let Good := fun (V : Set S) (s : Frame) =>
          IsOpen V ∧
            (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) V) ∧
            ∀ p ∈ V, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
              N.determinant p (fun j : Fin 2 => s j p) = 1 ∧
              ∀ v : N.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v
        ∃ (sIn sOut : Frame), Good (qIn '' W) sIn ∧ Good (qOut '' W) sOut ∧
          ∃ (f : Link → Link) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
            let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
              inner ℂ (sOut i (qIn x)) (sIn j (qIn x)))
            let clutch := fun x : E4 => (!₂[(g x 0 0).re, (g x 0 0).im, (g x 0 1).re, (g x 0 1).im] : E4)
            (∀ η : Link, clutch η = (f η : E4)) ∧
            let H := integralSingularHomology 3 Link
            let fCont : ContinuousMap Link Link := ⟨f, hf.continuous⟩
            ∃ k : ℤ, 1 ≤ k ∧ integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
              (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S, up p ∂μ) = (k : ℂ) ∧
              (∫ p, energyUp p ∂μ) = 4 * Real.pi ^ 2 * (k : ℝ) ∧
              (∫ x, fEnergy x ∂(volume : Measure E4)) = 4 * Real.pi ^ 2 * (k : ℝ) ∧
              4 * Real.pi ^ 2 ≤ (∫ p, energyUp p ∂μ) ∧
              ∀ (ν : ℕ), 0 < ν → ∀ axis : Bool,
                let physical := if axis then (∫ p, energyUp p ∂μ) / (ν : ℝ) else ∫ p, energyUp p ∂μ
                physical = (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) * (k : ℝ) ∧
                  (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ physical
        )


open private infinity_zero_is_excluded_pole infinity_zero_not_in_zero_image from
  KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors

theorem the_same_physical_bool_atlas_supplies_its_actual_canonical_wedge_clutch :
    ExpectedWholeB2618 := by
  intro N A hA hC S Vec
    Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner hUnitary hHermitian
    sm changeGauge aForm Z form AZ hReal hRealNorm hSameA hCoordMatrix hRealComplex hLocalFrame
    b fEnergy Arad R CG scale cut sC Ainv Finv U outside outer soft softF vJets
    X₂ X₃ P₃₂ a a₄ energy energyLim w w₄ Freg Breg
    Pout Wreg μreg normA hR hCG hsC hScale hCut hAinv hFinv hFregCont
    hOutside hRow hExterior hCurvRows hGauge hEnergy hBound hRead hW4 hStrong hWeak hFreg
    hBreg hCurvature fInv hInvPoint Vphys Vinner Ainner Finner νinner
    Wout Win Out Inn P C curvature hOpen hCover hSmooth hASD hComponents hFlat hRad
    hJacobian q hFlatNonneg hq hqNonneg hqLocal hASDNative hBoolBase hBoolIndex α hα hαFloor K
  let trans : Bool → Bool → S4 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j p => (changeGauge j i p : Matrix (Fin 2) (Fin 2) ℂ)
  have hTransition (i j : Bool) (p : S4) (u : ASDSectors.SU2Model) :
      Zℝ.coordChange i j p u = Matrix.toEuclideanLin (trans j i p) u :=
    (hRealComplex i j p u).trans (hCoordMatrix i j p u)
  let anchor : Bool → S4 := fun c => sphereMap c 0
  have hFalse : anchor false ∈ Out := by
    refine ⟨0, ?_, rfl⟩
    exact Metric.mem_ball.mpr <| by
      rw [dist_self]
      exact div_pos (by norm_num) hR
  have hTrue : anchor true ∉ Out := infinity_zero_not_in_zero_image Wout
  have hAnchor (c : Bool) : Zℝ.indexAt (anchor c) = c := by
    rw [hBoolIndex]
    cases c
    · exact ite_eq_left hFalse
    · exact ite_eq_right hTrue
  have hMaps (c : Bool) : MapsTo (sphereMap c) (P c) (Zℝ.baseSet c) := by
    rw [hBoolBase]
    intro x hx
    cases c
    · exact ⟨x, hx, rfl⟩
    · exact ⟨x, hx, rfl⟩
  have hForm (c : Bool) (p : S4) (v : TangentSpace (𝓘(ℝ,E4)) p)
      (hp : p ∈ sphereMap c '' P c) :
      form c p v = ∑ j : Fin 4,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (S4NativeGlobalCurvature.chartOPH c p)
          (mfderiv (𝓘(ℝ,E4)) (𝓘(ℝ,E4)) (S4NativeGlobalCurvature.chartOPH c) p v)) j •
          matrixRead (C c j (S4NativeGlobalCurvature.chartOPH c p)) := by
    apply Matrix.ext
    intro l k
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact hComponents c l k p v (by cases c <;> exact hp)
  exact
    OriginalRoundReconstructionSuppliesItsActualCanonicalWedgeClutch.the_same_round_reconstruction_supplies_its_actual_canonical_wedge_clutch.{0}
      Bool N Zℝ sm trans aForm A hA hC
      Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner hUnitary hHermitian AZ
      hFiber hTopology hBundle hReal hNorm hInner hRealNorm hSameA hTransition hLocalFrame
      id anchor b fEnergy Arad R CG scale cut sC Ainv Finv U outside outer soft softF vJets
      X₂ X₃ P₃₂ a a₄ energy energyLim w w₄ Freg Breg
      hR hCG hsC hScale hCut hAinv hFinv hFregCont
      hOutside hRow hExterior hCurvRows hGauge hEnergy hBound hRead hW4 hStrong hWeak hFreg
      hBreg hCurvature hInvPoint hOpen hCover hAnchor hMaps hSmooth hASD hForm hFlat hRad
      hJacobian q hFlatNonneg hq hqNonneg hqLocal hASDNative hBoolBase hBoolIndex α hα hαFloor

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalBoolAtlasSuppliesItsActualCanonicalWedgeClutch
