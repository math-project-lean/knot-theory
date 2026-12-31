import KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeReadsItsActualFlatTwoChartDensity
import KnotHolonomy.ProofExecution20261113.OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral

noncomputable section

open Set Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric (S4 E4 sphereMap basis conformalDensity)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open scoped S4RoundVolume _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise
  Bundle InnerProductSpace BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeAndInversionSupplyItsActualTotalEnergy

set_option backward.isDefEq.respectTransparency false
universe v

def ExpectedWholeB2594 : Prop :=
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
      ∀ (index : Bool → ι) (anchor : Bool → S4) (R : ℝ) (b : E4) (fEnergy : E4 → ℝ)
        (Arad Breg : Fin 4 → E4 → ASDAdjoint.AdjointModel),
        let Wout := Metric.ball (0 : E4) (32 / R)
        let Win := Metric.ball (0 : E4) (R * (3 / 32))
        let Out := sphereMap false '' Wout
        let Inn := sphereMap true '' Win
        let P := fun c : Bool => if c then Win else Wout
        let Ainner :=
          OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy.dilatedConnection R⁻¹ Breg
        let C := fun c : Bool => if c then Ainner else Arad
        let curvature := fun c (x : E4) j l => curvatureRow (fun k => C c k x)
          (fun k m => fderiv ℝ (C c m) x (basis k)) j l
        let fInv := fun x : E4 => ((‖x‖ ^ 2)⁻¹) ^ 4 *
          fEnergy (S4StereographicTransitionPositive.transition x - b)
        0 < R → IsOpen Out → Out ∪ Inn = (univ : Set S4) →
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
        ((fun x => coordinateTwoSquare (curvature true x)) =ᵐ[(volume : Measure E4).restrict Win] fInv) →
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
          (∀ c x, x ∈ P c →
            energyUp (sphereMap c x) * conformalDensity x = coordinateTwoSquare (curvature c x)) ∧
          Integrable energyUp S4RoundVolume.roundVolume ∧
          (∫ p in Out, energyUp p ∂S4RoundVolume.roundVolume) =
            (∫ x in Wout, fEnergy (x - b) ∂(volume : Measure E4)) ∧
          (∫ p in Outᶜ, energyUp p ∂S4RoundVolume.roundVolume) =
            (∫ x in Woutᶜ, fEnergy (x - b) ∂(volume : Measure E4)) ∧
          (∫ p, energyUp p ∂S4RoundVolume.roundVolume) =
            ∫ x, fEnergy x ∂(volume : Measure E4)

end KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeAndInversionSupplyItsActualTotalEnergy

namespace KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeAndInversionSupplyItsActualTotalEnergy

universe v

set_option backward.isDefEq.respectTransparency false in
theorem the_same_atlas_wedge_and_inversion_supply_its_actual_total_energy :
    ExpectedWholeB2594.{v} := by
  classical
  intro ι N Z sm trans a A hA hC
    form AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA hTransition hLocal
    index anchor R b fEnergy Arad Breg Wout Win Out Inn P Ainner C curvature fInv
    hR hOpen hCover hIndex hMaps hSmooth hASD hForm hFlat hRad hInv hJacobian
    wedgeForm up hWedge hVolume hUp energyUp
  let domain (c : Bool) (i : ι) : Set E4 := if i = index c then P c else ∅
  let rows (c : Bool) (_ : ι) := C c
  have hPOpen (c : Bool) : IsOpen (P c) := by
    cases c <;> exact Metric.isOpen_ball
  have hDomainOpen (c : Bool) (i : ι) : IsOpen (domain c i) := by
    by_cases hi : i = index c
    · simpa only [domain, ite_eq_left hi] using hPOpen c
    · simp only [domain, ite_eq_right hi, isOpen_empty]
  have hDomainSub (c : Bool) (i : ι) : domain c i ⊆ P c := by
    by_cases hi : i = index c
    · simp only [domain, ite_eq_left hi, Subset.rfl]
    · simp only [domain, ite_eq_right hi, empty_subset]
  have hDomainIndex (c : Bool) (i : ι) {x : E4} (hx : x ∈ domain c i) :
      i = index c := by
    by_contra hi
    simp only [domain, ite_eq_right hi, mem_empty_iff_false] at hx
  have hDensity (c : Bool) (x : E4) (hx : x ∈ P c) :
      energyUp (sphereMap c x) * conformalDensity x = coordinateTwoSquare (curvature c x) := by
    have hxDomain : x ∈ domain c (Z.indexAt (anchor c)) := by
      simpa only [domain, hIndex c, ite_eq_left rfl] using hx
    exact (S4SameAtlasWedgeReadsItsActualFlatTwoChartDensity.the_same_atlas_wedge_reads_its_actual_flat_two_chart_density.{v}
      ι N Z sm trans a A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
      hSameA hTransition hLocal domain rows hDomainOpen
      (fun d i j => (hSmooth d j).mono (hDomainSub d i))
      (by
        intro d i y hy
        rw [hDomainIndex d i hy]
        exact hMaps d (hDomainSub d i hy))
      (fun d i y hy q => hASD d y (hDomainSub d i hy) q)
      (by
        intro d i p w hp
        obtain ⟨y, hy, hyp⟩ := hp
        rw [hDomainIndex d i hy]
        exact hForm d p w ⟨y, hDomainSub d i hy, hyp⟩)
      wedgeForm up hWedge hVolume c (anchor c) x hxDomain).2
  have hTotal :=
    OriginalRoundAtlasEnergyEqualsItsActualFlatIntegral.the_same_round_atlas_energy_equals_its_actual_flat_integral
      R b fEnergy up (curvature false) (curvature true)
      hR hOpen hCover hFlat hUp hRad (hDensity false) (hDensity true) hInv hJacobian
  exact ⟨hDensity, hTotal.2.2.2⟩

end KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeAndInversionSupplyItsActualTotalEnergy

