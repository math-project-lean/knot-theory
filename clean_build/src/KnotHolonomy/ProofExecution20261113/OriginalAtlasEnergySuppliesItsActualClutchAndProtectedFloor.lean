import KnotHolonomy.ProofExecution20261113.OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernNumberIsItsActualIntegralClutchDegree

noncomputable section

open Set Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open CategoryTheory DifferentialGeometry.Topology
open Module (Basis)
open scoped Classical
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalAtlasEnergySuppliesItsActualClutchAndProtectedFloor

def ExpectedWholeB2607 : Prop :=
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
        ∀ (fEnergy : S4StereographicMetric.E4 → ℝ) (α : ℝ),
          0 < α → α ≤ (∫ x, fEnergy x ∂(volume : Measure S4StereographicMetric.E4)) →
          (∫ p, (upDensity p).re / 2 ∂μ) = (∫ x, fEnergy x ∂(volume : Measure S4StereographicMetric.E4)) →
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
        ∧ (∫ p, energyUp p ∂μ) = (∫ x, fEnergy x ∂(volume : Measure S4StereographicMetric.E4)) ∧
        let E4 := S4StereographicMetric.E4
        let Link := ↥(Metric.sphere (0 : E4) 1)
        let W := Metric.ball (0 : E4) 2
        let qIn := S4StereographicMetric.sphereMap true
        let qOut := S4StereographicMetric.sphereMap false
        let Frame := Fin 2 → (p : S) → E.Fiber p
        let Good := fun (V : Set S) (s : Frame) =>
          IsOpen V ∧
            (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) V) ∧
            ∀ p ∈ V, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
              E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
              ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v
        ∃ (sIn sOut : Frame), Good (qIn '' W) sIn ∧ Good (qOut '' W) sOut ∧
          ∃ (f : Link → Link) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
            let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
              inner ℂ (sOut i (qIn x)) (sIn j (qIn x)))
            let clutch := fun x : E4 => (!₂[(g x 0 0).re, (g x 0 0).im, (g x 0 1).re, (g x 0 1).im] : E4)
            (∀ η : Link, clutch η = (f η : E4)) ∧
            let H := integralSingularHomology 3 Link
            let fCont : ContinuousMap Link Link := ⟨f, hf.continuous⟩
            ∃ k : ℤ, 1 ≤ k ∧ integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
              (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S, upDensity p ∂μ) = (k : ℂ) ∧
              (∫ p, energyUp p ∂μ) = 4 * Real.pi ^ 2 * (k : ℝ) ∧
              (∫ x, fEnergy x ∂(volume : Measure E4)) = 4 * Real.pi ^ 2 * (k : ℝ) ∧
              4 * Real.pi ^ 2 ≤ (∫ p, energyUp p ∂μ) ∧
              ∀ (ν : ℕ), 0 < ν → ∀ axis : Bool,
                let physical := if axis then (∫ p, energyUp p ∂μ) / (ν : ℝ) else ∫ p, energyUp p ∂μ
                physical = (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) * (k : ℝ) ∧
                  (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ physical

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem protected_floor_for_actual_degree
    {energy : ℝ} {k : ℤ} (hk : 1 ≤ k)
    (hEnergy : energy = 4 * Real.pi ^ 2 * (k : ℝ)) :
    4 * Real.pi ^ 2 ≤ energy ∧
      ∀ (ν : ℕ), 0 < ν → ∀ axis : Bool,
        let physical := if axis then energy / (ν : ℝ) else energy
        physical = (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) * (k : ℝ) ∧
          (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ physical := by
  have hkℝ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hFloor : 4 * Real.pi ^ 2 ≤ energy := by
    rw [hEnergy]
    exact le_mul_of_one_le_right (by positivity) hkℝ
  refine ⟨hFloor, ?_⟩
  intro ν hν axis
  have hνℝ : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
  cases axis
  · simpa only [Bool.false_eq_true, ↓reduceIte] using And.intro hEnergy hFloor
  · simp only [↓reduceIte]
    have hAxis : energy / (ν : ℝ) = (4 * Real.pi ^ 2 / (ν : ℝ)) * (k : ℝ) := by
      rw [hEnergy]
      ring
    refine ⟨hAxis, ?_⟩
    rw [hAxis]
    exact le_mul_of_one_le_right (by positivity) hkℝ

/-- The same atlas energy supplies its original clutching degree and both protected floors. -/
theorem the_same_atlas_energy_supplies_its_actual_clutch_and_protected_floor : ExpectedWholeB2607 := by
  intro E A hA hC S Vec curv Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner
    hTransition hHerm upWedge upDensity hUpWedge hUpDensity hASD μ R hR Wout Win Out Inn U P
    hBase hIndex fEnergy α hα hLower hEnergyData
  obtain ⟨hAnchors, hSkew, energyUp, hContinuous, hPoint, hSix, hZero, hMass,
    hIntegrable, hUpIntegrable, hReal, hTotalZero⟩ :=
    OriginalHermitianSphereSuppliesItsActualEnergyAndChartAnchors.the_same_hermitian_sphere_supplies_its_actual_energy_and_chart_anchors
      E A hA hC Zℝ Zℂ hCore hFiber hTopology hBundle hComplex hNorm hInner hTransition hHerm
      upWedge upDensity hUpWedge hUpDensity hASD R hR hBase hIndex
  have hEnergyRead : (∫ p, energyUp p ∂μ) =
      (∫ x, fEnergy x ∂(volume : Measure S4StereographicMetric.E4)) := by
    rw [show energyUp = (fun p => (upDensity p).re / 2) from funext hReal]
    exact hEnergyData
  have hEnergyPos : 0 < ∫ p, energyUp p ∂μ := by
    rw [hEnergyRead]
    exact hα.trans_le hLower
  obtain ⟨sIn, sOut, hIn, hOut, hClutch⟩ :=
    OriginalNativeChernNumberIsItsActualIntegralClutchDegree.the_original_native_chern_number_is_its_actual_integral_clutch_degree.{0}
      E A hA hC upWedge upDensity hUpWedge hUpDensity hUpIntegrable
  obtain ⟨f, hf, hRead, hClutchDegree⟩ := hClutch.2.2.2.2.2.2.2.2.2
  obtain ⟨k, ⟨hDegree, hChern⟩, _⟩ := hClutchDegree.2.2.2.2
  have hNormalized : (∫ p, upDensity p ∂μ) / (8 * (Real.pi : ℂ) ^ 2) = (k : ℂ) := by
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using hChern
  have hEnergyDegree : (∫ p, energyUp p ∂μ) = 4 * Real.pi ^ 2 * (k : ℝ) := by
    rw [hMass, hNormalized]
    simp
  have hk : 1 ≤ k := by
    have hBasePos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hkℝ : (0 : ℝ) < (k : ℝ) :=
      (mul_pos_iff_of_pos_left hBasePos).mp (hEnergyDegree ▸ hEnergyPos)
    have hkInt : (0 : ℤ) < k := Int.cast_pos.mp hkℝ
    omega
  obtain ⟨hOrdinary, hPhysical⟩ := protected_floor_for_actual_degree hk hEnergyDegree
  exact ⟨hAnchors, hSkew, energyUp, hContinuous, hPoint, hSix, hZero, hMass, hIntegrable,
    hUpIntegrable, hReal, hTotalZero, hEnergyRead, sIn, sOut, hIn, hOut, f, hf, hRead, k, hk,
    hDegree, hChern, hEnergyDegree, hEnergyRead.symm.trans hEnergyDegree, hOrdinary, hPhysical⟩

end KnotHolonomy.ProofExecution20261113.OriginalAtlasEnergySuppliesItsActualClutchAndProtectedFloor
