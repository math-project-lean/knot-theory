import KnotHolonomy.ProofExecution20261113.OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput
import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open Set Filter Function Manifold Bundle MeasureTheory Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
  _root_.Topology Bundle MeasureTheory ENNReal ComplexConjugate

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeHermitianSphereConstructsItsActualWedgeDensity

def ExpectedWholeB2614 : Prop :=
    ∀ (E : ASDSectors.NativeSU2Bundle.{0} S4StereographicMetric.S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4StereographicMetric.S4 → ℂ)
      (s : (p : S4StereographicMetric.S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
      ∀ (p : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • s q) p v = f p • A s p v + mvfderiv (𝓡 4) f p v • s p),
    let S := S4StereographicMetric.S4
    let Vec := fun p : S => TangentSpace (𝓡 4) p
    let curv := fun (a p : S)
      (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (v w : Vec p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v, w])
    ∀ (Zℝ : VectorBundleCore ℝ S ASDSectors.SU2Model Bool)
      (Zℂ : VectorBundleCore ℂ S ASDSectors.SU2Model Bool),
      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore →
      E.Fiber = Zℝ.Fiber →
      HEq E.totalTopology Zℝ.toTopologicalSpace →
      HEq E.fiberBundle Zℝ.fiberBundle →
      HEq E.complexVectorBundle Zℂ.vectorBundle →
      (∀ p : S, HEq (E.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
      (∀ p : S, HEq (E.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
      (∀ i j p (v w : ASDSectors.SU2Model),
        inner ℂ (Zℂ.coordChange i j p v) (Zℂ.coordChange i j p w) = inner ℂ v w) →
      (∀ (s t : (p : S) → E.Fiber p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s p)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p)) →
        ∀ (p : S) (v : Vec p), mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
      letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
      letI : BorelSpace S := S4RoundVolume.borelSpace
      let μ := S4RoundVolume.roundVolume
      ∃ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (e : Fin 4 → Vec p), upWedge p e = (2 : ℂ) * Matrix.trace
          (curv a p hp (e 0) (e 1) * curv a p hp (e 2) (e 3) -
            curv a p hp (e 0) (e 2) * curv a p hp (e 1) (e 3) +
            curv a p hp (e 0) (e 3) * curv a p hp (e 1) (e 2))) ∧
      (∀ (p : S) (e : Fin 4 → Vec p),
        upWedge p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * upDensity p) ∧
      Continuous upDensity ∧ Integrable upDensity μ ∧
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : Vec p), (curv a p hp v w).conjTranspose = -curv a p hp v w) ∧
      ∃ energyUp : S → ℝ,
        Continuous energyUp ∧
        (∀ p, 0 ≤ energyUp p ∧ upDensity p = ((2 * energyUp p : ℝ) : ℂ)) ∧
        (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
          (b : Basis (Fin 4) ℝ (Vec p)),
          (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
          energyUp p = ∑ j : Fin 6, S4StereographicMetric.physicalFiberSquare
            (curv a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) ∧
        (∀ p, energyUp p = 0 ↔
          ∀ (a : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0) ∧
        (∫ p, energyUp p ∂μ) =
          (4 * Real.pi ^ 2) * ((∫ p, upDensity p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re ∧
        Integrable energyUp μ ∧
        ((∫ p, energyUp p ∂μ) = 0 ↔
          ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0)

/-- The intrinsic outward density of the same native curvature supplies the
round energy of the selected Hermitian ASD connection. -/
theorem the_same_native_hermitian_sphere_constructs_its_actual_wedge_density :
    ExpectedWholeB2614 := by
  intro E A hA hC S Vec curv Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner
    hTransition hHerm hASD μ
  obtain ⟨upWedge, upDensity, hWedge, hDensity, _⟩ :=
    S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity.the_original_curvature_has_its_intrinsic_outward_heat_density.{0}
      E A hA hC
  obtain ⟨hSkew, energyUp, hEnergyContinuous, hPoint, hSixPairs, hPointZero, hMass, hEnergyInt,
      hTotalZero⟩ :=
    OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput.the_same_round_hermitian_asd_curvature_supplies_its_actual_quotient_energy_input
      E A hA hC Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner hTransition hHerm
      upWedge upDensity hWedge hDensity hASD
  have hDensityContinuous : Continuous upDensity :=
    (Complex.continuous_ofReal.comp (continuous_const.mul hEnergyContinuous)).congr
      (fun p => (hPoint p).2.symm)
  let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S := S4RoundVolume.borelSpace
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hDensityIntegrable : Integrable upDensity μ :=
    hDensityContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace upDensity)
  exact ⟨upWedge, upDensity, hWedge, hDensity, hDensityContinuous, hDensityIntegrable, hSkew,
    energyUp, hEnergyContinuous, hPoint, hSixPairs, hPointZero, hMass, hEnergyInt, hTotalZero⟩


end KnotHolonomy.ProofExecution20261113.OriginalNativeHermitianSphereConstructsItsActualWedgeDensity
