import KnotHolonomy.ProofExecution20261113.OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput

noncomputable section

open Set Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open Module (Basis)
open scoped Classical
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors

def ExpectedWholeB2601 : Prop :=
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
    ∀ (upWedge : (p : S) → AlternatingMap ℝ (Vec p) ℂ (Fin 4)) (upDensity : S → ℂ),
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (e : Fin 4 → Vec p), upWedge p e = (2 : ℂ) * Matrix.trace
          (curv a p hp (e 0) (e 1) * curv a p hp (e 2) (e 3) -
            curv a p hp (e 0) (e 2) * curv a p hp (e 1) (e 3) +
            curv a p hp (e 0) (e 3) * curv a p hp (e 1) (e 2))) →
      (∀ (p : S) (e : Fin 4 → Vec p),
        upWedge p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * upDensity p) →
      (∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
      letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
      letI : BorelSpace S := S4RoundVolume.borelSpace
      let μ := S4RoundVolume.roundVolume
      ∀ R : ℝ, 0 < R →
        let Wout := Metric.ball (0 : S4StereographicMetric.E4) (32 / R)
        let Win := Metric.ball (0 : S4StereographicMetric.E4) (R * (3 / 32))
        let Out := S4StereographicMetric.sphereMap false '' Wout
        let Inn := S4StereographicMetric.sphereMap true '' Win
        let U := fun i : Bool => if i then Inn else Out
        let P := fun i : Bool => if i then Win else Wout
        Zℝ.baseSet = U → Zℝ.indexAt = (fun p => if p ∈ Out then false else true) →
        (∃ anchor : Bool → S, (∀ c, Zℝ.indexAt (anchor c) = c) ∧
          ∀ c, MapsTo (S4StereographicMetric.sphereMap c) (P c) (Zℝ.baseSet c)) ∧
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
        Integrable energyUp μ ∧ Integrable upDensity μ ∧
        (∀ p, energyUp p = (upDensity p).re / 2) ∧
        ((∫ p, energyUp p ∂μ) = 0 ↔
          ∀ (a p : S) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
            (v w : Vec p), curv a p hp v w = 0)

end KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors

open S4StereographicMetric

private theorem infinity_zero_is_excluded_pole :
    ((sphereMap true (0 : E4) : S4) : E5) = -RoundS4CyclicGeometry.north := by
  change sigmaInfinity 0 = -RoundS4CyclicGeometry.north
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sigmaInfinity, denominator, RoundS4CyclicGeometry.north]
  · simp [sigmaInfinity, denominator, reflection, RoundS4CyclicGeometry.north]

private theorem infinity_zero_not_in_zero_image (U : Set E4) :
    sphereMap true 0 ∉ sphereMap false '' U := by
  rintro ⟨x, _, hx⟩
  have hxSource : sphereMap false x ∈ RoundS4CyclicGeometry.chartZeroOPH.source := by
    rw [← congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x,
      ← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x]
    exact RoundS4CyclicGeometry.chartZeroOPH.map_target
      (by rw [RoundS4CyclicGeometry.chartZero_target]; exact Set.mem_univ x)
  rw [hx] at hxSource
  exact (RoundS4CyclicGeometry.chartZero_source _).mp hxSource infinity_zero_is_excluded_pole

theorem the_same_hermitian_sphere_supplies_its_actual_energy_and_chart_anchors :
    ExpectedWholeB2601 := by
  intro E A hA hC S Vec curv Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner
    hTransition hHerm upWedge upDensity hUpWedge hUpDensity hASD μ R hR Wout Win Out Inn U P hBase hIndex
  obtain ⟨hSkew, energyUp, hContinuous, hPoint, hSix, hZero, hMass, hIntegrable, hTotalZero⟩ :=
    @OriginalRoundHermitianASDCurvatureSuppliesItsActualQuotientEnergyInput.the_same_round_hermitian_asd_curvature_supplies_its_actual_quotient_energy_input
      E A hA hC Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner hTransition hHerm
        upWedge upDensity hUpWedge hUpDensity hASD
  have hDensityValue : upDensity = (fun p : S => ((2 * energyUp p : ℝ) : ℂ)) :=
    funext (fun p => (hPoint p).2)
  have hUpContinuous : Continuous upDensity := by
    rw [hDensityValue]
    exact Complex.continuous_ofReal.comp (continuous_const.mul hContinuous)
  have hUpIntegrable : Integrable upDensity μ := by
    let : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
    let : BorelSpace S := S4RoundVolume.borelSpace
    let : IsFiniteMeasure S4RoundVolume.roundVolume :=
      S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    exact hUpContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace upDensity)
  have hReal (p : S) : energyUp p = (upDensity p).re / 2 := by
    rw [(hPoint p).2, Complex.ofReal_re]
    ring
  let anchor : Bool → S := fun c => sphereMap c 0
  have hFalse : anchor false ∈ Out := by
    refine ⟨0, ?_, rfl⟩
    exact Metric.mem_ball.mpr <| by
      rw [dist_self]
      exact div_pos (by norm_num) hR
  have hTrue : anchor true ∉ Out := infinity_zero_not_in_zero_image Wout
  have hAt (c : Bool) : Zℝ.indexAt (anchor c) = c := by
    rw [hIndex]
    cases c
    · exact ite_eq_left hFalse
    · exact ite_eq_right hTrue
  have hRows (c : Bool) : MapsTo (sphereMap c) (P c) (Zℝ.baseSet c) := by
    rw [hBase]
    intro x hx
    cases c
    · exact ⟨x, hx, rfl⟩
    · exact ⟨x, hx, rfl⟩
  exact ⟨⟨anchor, hAt, hRows⟩, hSkew, energyUp, hContinuous, hPoint, hSix, hZero,
    hMass, hIntegrable, hUpIntegrable, hReal, hTotalZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors
