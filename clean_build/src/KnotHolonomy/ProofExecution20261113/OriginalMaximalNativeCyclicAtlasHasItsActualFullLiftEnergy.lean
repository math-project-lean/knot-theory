import KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
import KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckWindowsHaveTheirActualBufferedPhysicalCharts
import KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow
import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacket
import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsClassifyTheirActualTotalOneStableChain
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
import KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass

noncomputable section
open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
  (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows originalStrictSector)
open scoped _root_.Topology ENNReal NNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy
universe v
set_option linter.unusedVariables false in
def ExpectedWholeB2793 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
    (J : ℕ → Fin 4 → Fin 4 → E4 → V) (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (z : ℤ) (x : E4) => x₀ + integerDeck ν z (x-x₀)
    let Rot := fun z => (integerRotationEntry ν z : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U →
    x₀ ∈ U → U ⊆ O → O ⊆ K₀ → Continuous θ →
    (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K₀) → (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ z x, x ∈ U ∩ D z ⁻¹' U → ∀ i j : Fin 4,
      g (D z x) i j = ∑ a : Fin 4, ∑ b : Fin 4, (Rot z) i a * g x a b * (Rot z) j b) →
    (∀ n (z : ℤ) i, A n i =ᵐ[(volume : Measure E4).restrict U] fun x =>
      ∑ a : Fin 4, (Rot z) a i • actualAd (integerLift ν ell z)⁻¹ (A n a (D z x))) →
    (∀ n, (∫ x in K₀, raw n x ∂(volume : Measure E4)) ≤ E) →
    let Family := fun (N : ℕ) (σ : ℕ → ℕ)
      (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) =>
      let ψ := fun i n (x : E4) => center i n + radius i n • x
      StrictMono σ ∧
      (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) ∧
      (∀ i n, 0 < radius i n) ∧
      (∀ i j, i ≠ j → Tendsto (fun n =>
        radius i n / radius j n + radius j n / radius i n +
          dist (center i n) (center j n) / radius i n) atTop atTop) ∧
      (∀ i, ∃ (N : ASDSectors.NativeSU2Bundle.{v} S4)
        (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber)
        (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
        (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → N.Fiber q),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
          ∀ (q : S4) (w : TangentSpace (𝓡 4) q),
            A (fun q => f q • t q) q w =
              f q • A t q w + (mvfderiv (𝓡 4) f q w) • t q)
        (energyUp : S4 → ℝ) (b : E4) (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ),
        let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (w z : TangentSpace (𝓡 4) p) =>
          S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a p hp
            (exteriorPower.ιMulti ℝ 2 ![w,z])
        Integrable energyUp S4RoundVolume.roundVolume ∧
        (∀ p, 0 ≤ energyUp p) ∧
        (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
          (frame : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
          (frame.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ j k, roundInner p (frame j) (frame k) = if j = k then 1 else 0) →
          energyUp p = ∑ j : Fin 6, physicalFiberSquare
            (K a p hp (frame (ASDGeometry.pairFirst j)) (frame (ASDGeometry.pairSecond j)))) ∧
        ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
          fun x => fEnergy (x - b)) ∧
        Integrable fEnergy (volume : Measure E4) ∧ (∀ x, 0 ≤ fEnergy x) ∧
        (∀ n, Integrable (q n) (volume : Measure E4)) ∧ (∀ n x, 0 ≤ q n x) ∧
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖)
            atTop (𝓝 0)) ∧
        (∀ n (Q : Set E4), MeasurableSet Q →
          (∫ x in Q, q n x) = ∫ x in ψ i n '' Q, density (sourceIndex (σ n)) x) ∧
        roundEnergy i = (∫ p, energyUp p ∂S4RoundVolume.roundVolume))
    let FixedOrbits := fun (N : ℕ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
      (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
        (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
        (deckIndex : OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → Fin L ≃ Fin L) =>
        (∀ i, physical (rep i) = i) ∧
        (∀ i n, upCenter (rep i) n = center i n ∧ upRadius (rep i) n = radius i n) ∧
        (∀ i : Fin N, ((Finset.univ : Finset (Fin L)).filter fun j => physical j = i).card =
          (if axis i then 1 else ν)) ∧
        (∀ i n, 0 < upRadius i n) ∧
        (∀ i, Tendsto (upCenter i) atTop (𝓝 x₀) ∧ Tendsto (upRadius i) atTop (𝓝 0)) ∧
        (∀ i j : Fin L, i ≠ j → Tendsto (fun n =>
          upRadius i n / upRadius j n + upRadius j n / upRadius i n +
            dist (upCenter i n) (upCenter j n) / upRadius i n) atTop atTop) ∧
        (∀ i, deckIndex 1 i = i) ∧
        (∀ γ δ i, deckIndex (γ * δ) i = deckIndex γ (deckIndex δ i)) ∧
        (∀ i j, physical i = physical j → ∃ γ, deckIndex γ i = j) ∧
        (∀ γ i n, physical (deckIndex γ i) = physical i ∧ upRadius (deckIndex γ i) n = upRadius i n ∧
          upCenter (deckIndex γ i) n =
            ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd γ).val) (upCenter i n)) ∧
        (∀ i, axis i = true → ∀ n, ASDGeometry.normalProjection (upCenter (rep i) n) = 0)
    let ActualOrbits := fun (N : ℕ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) =>
      ∃ (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
        (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
        (deckIndex : DeckGroup ν → Fin L ≃ Fin L),
        FixedOrbits N axis center radius L physical rep upCenter upRadius deckIndex
    let NativeRoundRead := fun (σ : ℕ → ℕ) (center : ℕ → E4) (radius : ℕ → ℝ)
      (M : ℝ) (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ) =>
      ∃ (N : ASDSectors.NativeSU2Bundle.{v} S4)
        (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber)
        (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
        (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → N.Fiber q),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
          ∀ (q : S4) (w : TangentSpace (𝓡 4) q),
            A (fun q => f q • t q) q w =
              f q • A t q w + (mvfderiv (𝓡 4) f q w) • t q)
        (energyUp : S4 → ℝ) (b : E4),
        let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (w z : TangentSpace (𝓡 4) p) =>
          S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a p hp
            (exteriorPower.ιMulti ℝ 2 ![w,z])
        Integrable energyUp S4RoundVolume.roundVolume ∧
        (∀ p, 0 ≤ energyUp p) ∧
        (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
          (frame : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
          (frame.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ j k, roundInner p (frame j) (frame k) = if j = k then 1 else 0) →
          energyUp p = ∑ j : Fin 6, physicalFiberSquare
            (K a p hp (frame (ASDGeometry.pairFirst j)) (frame (ASDGeometry.pairSecond j)))) ∧
        ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
          fun x => fEnergy (x - b)) ∧
        Integrable fEnergy (volume : Measure E4) ∧ (∀ x, 0 ≤ fEnergy x) ∧
        (∀ n, Integrable (q n) (volume : Measure E4)) ∧ (∀ n x, 0 ≤ q n x) ∧
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖)
            atTop (𝓝 0)) ∧
        (∀ n (Q : Set E4), MeasurableSet Q →
          (∫ x in Q, q n x) = ∫ x in (fun x : E4 => center n + radius n • x) '' Q, density (sourceIndex (σ n)) x) ∧
        M = (∫ p, energyUp p ∂S4RoundVolume.roundVolume)
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ),
      Family N σ roundEnergy axis center radius ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (mE : Fin M → ℝ) (mAxis : Fin M → Bool)
        (mCenter : Fin M → ℕ → E4) (mRadius : Fin M → ℕ → ℝ),
        Family M τ mE mAxis mCenter mRadius → ActualOrbits M mAxis mCenter mRadius → M ≤ N) ∧
      ∃ (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
        (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
        (deckIndex : DeckGroup ν → Fin L ≃ Fin L),
        FixedOrbits N axis center radius L physical rep upCenter upRadius deckIndex ∧
        ∃ (G : NativeAction ν) (move : Fin L → DeckGroup ν)
          (fEnergy : Fin N → E4 → ℝ) (qOriginal : Fin N → ℕ → E4 → ℝ)
          (τ : ℕ → ℕ) (collision : Fin L → Fin L → Option E4),
          let originalStage := sourceIndex ∘ σ
          let finalStage := originalStage ∘ τ
          let repChart := fun i n (x : E4) => center i n + radius i n • x
          let sheetChart := fun j n (x : E4) => upCenter j n + upRadius j n • x
          let sheetQ := fun j n x => (upRadius j n)^4 * density (originalStage n) (sheetChart j n x)
          let sheetF := fun j x => fEnergy (physical j) ((G (move j)).symm x)
          let mixed := ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
          originalDeckRows ν G ∧
          ((Nonempty (Fin L)) → ∀ γ, G γ x₀ = x₀) ∧
          (∀ j, deckIndex (move j) (rep (physical j)) = j) ∧
          (∀ i, NativeRoundRead σ (center i) (radius i) (roundEnergy i) (fEnergy i) (qOriginal i)) ∧
          (∀ i, (∫ x, fEnergy i x ∂(volume : Measure E4)) = roundEnergy i) ∧
          (∀ i n, qOriginal i n =ᵐ[(volume : Measure E4)] fun x =>
            (radius i n)^4 * density (originalStage n) (repChart i n x)) ∧
          (∀ j, Integrable (sheetF j) (volume : Measure E4) ∧
            (∫ x, sheetF j x ∂(volume : Measure E4)) = roundEnergy (physical j)) ∧
          (∀ j R, Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R,
            ‖sheetQ j n x - sheetF j x‖) atTop (𝓝 0)) ∧
          StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
          (∀ ε : ℝ, 0 < ε → ∃ (R δ : Fin L → ℝ),
            let P := fun j => (Finset.univ : Finset (Fin L)).image (fun j' => (collision j j').getD 0)
            let W := fun j => Metric.closedBall (0 : E4) (R j) \ ⋃ p ∈ P j, Metric.ball p (δ j)
            (∀ j, 1 < R j ∧ 0 < δ j ∧ IsCompact (W j) ∧ MeasurableSet (W j) ∧
              roundEnergy (physical j) - ε < ∫ x in W j, sheetF j x) ∧
            (∀ j, Tendsto (fun n => ∫ x in W j, sheetQ j (τ n) x) atTop
              (𝓝 (∫ x in W j, sheetF j x))) ∧
            ∀ᶠ n in atTop,
              (∀ j, let M := sheetChart j (τ n) '' W j
                MeasurableSet M ∧ M ⊆ U ∧
                (∫ x in M, raw (finalStage n) x) = (∫ x in M, density (finalStage n) x) ∧
                (∫ x in W j, sheetQ j (τ n) x) = (∫ x in M, density (finalStage n) x) ∧
                roundEnergy (physical j) - ε ≤ (∫ x in M, raw (finalStage n) x)) ∧
              (∀ i j, i ≠ j → Disjoint (sheetChart i (τ n) '' W i) (sheetChart j (τ n) '' W j))) ∧
          (∑ j : Fin L, roundEnergy (physical j)) = (ν : ℝ) * mixed ∧
          (∑ j : Fin L, roundEnergy (physical j)) ≤ E ∧ mixed ≤ E / (ν : ℝ) ∧
          (∀ (d ε : ℝ), 0 < d → Metric.ball x₀ d ⊆ U → 0 < ε →
            ∀ᶠ n in atTop, mixed - ε ≤
              ∫ x in originalStrictSector ν G ∩ Metric.ball x₀ d, raw (finalStage n) x)

open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckWindowsHaveTheirActualBufferedPhysicalCharts
  (the_same_maximal_bubble_deck_windows_have_their_actual_buffered_physical_charts)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow
  (the_same_shifted_sphere_energy_supplies_its_actual_protected_window)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsClassifyTheirActualTotalOneStableChain
  (the_same_separated_windows_classify_their_actual_total_one_stable_chain)
open private spatialRotationIso finiteDeckCircle finiteDeckCircle_intCast from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType
open private protectedObservedWindow_of_local_energy from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacket
open private sector_mass_on_same_saturated_set native_strict_sector_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem the_same_maximal_native_cyclic_atlas_has_its_actual_full_lift_energy :
    ExpectedWholeB2793.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot hν hE hK hO hU hx₀ hUO hOK
    hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
    Family FixedOrbits ActualOrbits NativeRoundRead
  let μ : Measure E4 := volume
  have hUK : U ⊆ K₀ := hUO.trans hOK
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK hUK hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  have he (n : ℕ) : Integrable (density n) μ := (hCut n).2.1
  have hNon (n : ℕ) (x : E4) : 0 ≤ density n x := (hCut n).2.2.1 x
  have hPlateau (n : ℕ) : EqOn (density n) (raw n) U := (hCut n).2.2.2.2.1
  have hCutBudget (n : ℕ) :
      (∫ x, density n x ∂μ) ≤ E := (hCut n).2.2.2.2.2.trans (hBudget n)
  have hMass : ∀ n, (μ.withDensity (fun x => ENNReal.ofReal (density n x))) Set.univ ≤
      ENNReal.ofReal E := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (he n) (Eventually.of_forall (hNon n))]
    exact ENNReal.ofReal_le_ofReal (hCutBudget n)
  have hNative n := the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass
    ν ell x₀ K₀ O U θ g (A n) (J n) hK hO hU hUO hOK hθ hθRange hθOne hMetric hMetricPos
    (hRows n) (hA n) hGMetric (hGA n)
  have hLegacy :=
    the_same_maximal_bubble_deck_windows_have_their_actual_buffered_physical_charts.{v}
      ν E density sourceIndex x₀ hν hE hMass he hNon
  obtain ⟨N, σ, roundEnergy, axis, center, radius, hFamily, hOrbits, _, hMaximal, _⟩ := hLegacy
  obtain ⟨L, physical, rep, upCenter, upRadius, deckIndex, hRep, hRepRead, hFibers, hRadius,
    hBase, hSeparated, hDeckOne, hDeckMul, hTransitive, hDeckRead, hAxis⟩ := hOrbits
  have hProfile0 := hFamily.2.2.2.2
  choose EBundle Conn hConn hLeib energyUp b fEnergy qOriginal hProf using hProfile0
  have hProfRead (i : Fin N) : NativeRoundRead σ (center i) (radius i) (roundEnergy i)
      (fEnergy i) (qOriginal i) :=
    ⟨EBundle i, Conn i, hConn i, hLeib i, energyUp i, b i, hProf i⟩
  have hRepF (i : Fin N) : Integrable (fEnergy i) μ := (hProf i).2.2.2.2.1
  have hRepQ (i : Fin N) (n : ℕ) : Integrable (qOriginal i n) μ := (hProf i).2.2.2.2.2.2.1 n
  have hRound (i : Fin N) : (∫ x, fEnergy i x ∂μ) = roundEnergy i := by
    obtain ⟨hi, hnn, hSix, hChart, hf, hfn, hq, hqn, hloc, _, hRound⟩ := hProf i
    have h :=
      the_same_shifted_sphere_energy_supplies_its_actual_protected_window.{v}
        (EBundle i) (Conn i) (hConn i) (hLeib i) (energyUp i) hi hnn hSix
        (b i) (fEnergy i) (qOriginal i) hChart hf hfn hq hqn hloc
    exact h.1.symm.trans hRound.symm
  let originalStage := sourceIndex ∘ σ
  let repChart := fun i n (x : E4) => center i n + radius i n • x
  let repQ := fun i n x => (radius i n)^4 * density (originalStage n) (repChart i n x)
  have hRepAE (i : Fin N) (n : ℕ) : qOriginal i n =ᵐ[μ] repQ i n := by
    obtain ⟨_, _, _, _, _, _, hq, _, _, hMoment, _⟩ := hProf i
    exact actual_quartic_read_of_every_measurable_moment (density (originalStage n)) (qOriginal i n)
      (center i n) (radius i n) (hFamily.2.2.1 i n) (he _) (hq n) (hMoment n)
  let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
  have hG : originalDeckRows ν G := by
    intro z x
    dsimp only [G]
    rw [finiteDeckCircle_intCast]
    rfl
  let asInt := fun γ : DeckGroup ν => Int.ofNat (Multiplicative.toAdd γ).val
  have hGRead (γ : DeckGroup ν) (x : E4) :
      G γ x = ASDAdjoint.deckCoordinates ν (asInt γ) x := rfl
  have hMove (j : Fin L) : ∃ γ, deckIndex γ (rep (physical j)) = j :=
    hTransitive _ j (hRep (physical j))
  choose move hmoves using hMove
  have hFix (hNonempty : Nonempty (Fin L)) (γ : DeckGroup ν) : G γ x₀ = x₀ := by
    obtain ⟨j⟩ := hNonempty
    exact original_orthogonal_deck_limit_fixes_the_same_basepoint (G γ) x₀
      (upCenter j) (upCenter (deckIndex γ j)) (hBase j).1 (hBase (deckIndex γ j)).1
      (fun n => (hDeckRead γ j n).2.2.trans (hGRead γ _).symm)
  have hD (hNonempty : Nonempty (Fin L)) (γ : DeckGroup ν) : D (asInt γ) = G γ := by
    funext x
    change x₀ + G γ (x-x₀) = G γ x
    rw [map_sub, hFix hNonempty]
    abel
  have hCenter (j : Fin L) (n : ℕ) :
      upCenter j n = G (move j) (center (physical j) n) := by
    have h := (hDeckRead (move j) (rep (physical j)) n).2.2
    rw [hmoves j, (hRepRead (physical j) n).1] at h
    exact h.trans (hGRead (move j) _).symm
  have hRad (j : Fin L) (n : ℕ) : upRadius j n = radius (physical j) n := by
    have hh := (hDeckRead (move j) (rep (physical j)) n).2.1
    rw [hmoves j, (hRepRead (physical j) n).2] at hh
    exact hh
  let sheetChart := fun j n (x : E4) => upCenter j n + upRadius j n • x
  let sheetQ := fun j n x => (upRadius j n)^4 * density (originalStage n) (sheetChart j n x)
  let sheetF := fun j x => fEnergy (physical j) ((G (move j)).symm x)
  obtain ⟨d₀, hd₀, hB₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hSheetIn (j : Fin L) (R : ℝ) :
      ∀ᶠ n in atTop, sheetChart j n '' Metric.closedBall 0 R ⊆ U :=
    (shrinking_affine_image_is_eventually_in_each_original_ball (upCenter j) (upRadius j)
      x₀ R d₀ (hBase j).1 (hBase j).2 hd₀).mono (fun _ hn => hn.trans hB₀)
  have hRepIn (i : Fin N) (R : ℝ) :
      ∀ᶠ n in atTop, repChart i n '' Metric.closedBall 0 R ⊆ U := by
    filter_upwards [hSheetIn (rep i) R] with n hn
    simpa only [sheetChart, repChart, (hRepRead i n).1, (hRepRead i n).2] using hn
  have hFint (j : Fin L) : Integrable (sheetF j) μ :=
    (G (move j)).symm.measurePreserving.integrable_comp_of_integrable (hRepF (physical j))
  have hFeng (j : Fin L) : (∫ x, sheetF j x ∂μ) = roundEnergy (physical j) :=
    (original_rotated_profile_keeps_its_exact_integral_and_ball_difference (G (move j))
      (qOriginal (physical j) 0) (fEnergy (physical j)) 1).1.trans (hRound _)
  have hAllL1 (j : Fin L) (R : ℝ) : Tendsto
      (fun n => ∫ x in Metric.closedBall 0 R, ‖sheetQ j n x - sheetF j x‖) atTop (𝓝 0) := by
    let i := physical j
    let B := Metric.closedBall (0 : E4) R
    let rot := G (move j)
    obtain ⟨_, _, _, _, hf, _, hq, _, hOld, _, _⟩ := hProf i
    have hOldAll : Tendsto (fun n => ∫ x in B, ‖qOriginal i n x - fEnergy i x‖) atTop (𝓝 0) := by
      let R₁ := max R 1
      have h1 : 0 < R₁ := zero_lt_one.trans_le (le_max_right _ _)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hOld R₁ h1)
        (fun n => integral_nonneg (fun _ => norm_nonneg _))
      intro n
      exact setIntegral_mono_set ((hq n).sub hf).norm.integrableOn
        (Eventually.of_forall (fun _ => norm_nonneg _))
        (Eventually.of_forall (fun _ hx => Metric.closedBall_subset_closedBall (le_max_left _ _) hx))
    apply hOldAll.congr'
    filter_upwards [hRepIn i R, hSheetIn j R] with n hnRep hnSheet
    have hSheetGeom : (fun x : E4 => rot (center i n) + radius i n • x) '' B ⊆ U := by
      simpa only [sheetChart, hCenter, hRad, i, rot, B] using hnSheet
    have hSameAE := orthogonal_sheet_quartic_restrictions_are_the_same_native_read
      rot U (density (originalStage n)) (center i n) (radius i n) R (hFamily.2.2.1 i n) (he _) (by
        intro P hP hPU hGP
        have hPR : D (asInt (move j)) '' P ⊆ U := by
          rw [hD ⟨j⟩ (move j)]
          exact hGP
        have h := (hNative (originalStage n)).2.2.2 (asInt (move j)) P hP hPU hPR
        have hInt : (∫ x in D (asInt (move j)) '' P, density (originalStage n) x) =
            ∫ x in P, density (originalStage n) x := h.2.1
        rw [hD ⟨j⟩ (move j)] at hInt
        exact hInt) hnRep hSheetGeom
    have hComp : (fun x => repQ i n (rot.symm x)) =ᵐ[μ] (fun x => qOriginal i n (rot.symm x)) :=
      rot.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hRepAE i n).symm
    have hSameAE' :
        sheetQ j n =ᵐ[μ.restrict B] fun x => qOriginal i n (rot.symm x) := by
      have h'' : sheetQ j n =ᵐ[μ.restrict B] fun x => repQ i n (rot.symm x) := by
        simpa only [sheetQ, sheetChart, repQ, repChart, hCenter, hRad, i, rot, B] using hSameAE
      exact h''.trans (ae_mono Measure.restrict_le_self hComp)
    calc
      (∫ x in B, ‖qOriginal i n x - fEnergy i x‖) =
          ∫ x in B, ‖qOriginal i n (rot.symm x) - fEnergy i (rot.symm x)‖ :=
        (original_rotated_profile_keeps_its_exact_integral_and_ball_difference rot
          (qOriginal i n) (fEnergy i) R).2.symm
      _ = ∫ x in B, ‖sheetQ j n x - sheetF j x‖ := by
        apply integral_congr_ae
        filter_upwards [hSameAE'] with x hx
        exact congrArg (fun t : ℝ => ‖t - sheetF j x‖) hx.symm
  have hAffine (j : Fin L) (n : ℕ) :=
    the_actual_affine_quartic_mass_uses_its_own_image (density (originalStage n))
      (upCenter j n) (upRadius j n) (hRadius j n) (he _)
  have hAffineImage (j : Fin L) (n : ℕ) (Q : Set E4) (hQ : MeasurableSet Q) :
      MeasurableSet (sheetChart j n '' Q) ∧
      (∫ x in Q, sheetQ j n x) = ∫ x in sheetChart j n '' Q, density (originalStage n) x := by
    have hEmb : MeasurableEmbedding (sheetChart j n) :=
      (affineHomeomorph (upCenter j n) (upRadius j n) (hRadius j n).ne').measurableEmbedding
    exact ⟨hEmb.measurableSet_image.2 hQ, (hAffine j n).2 Q hQ⟩
  have hProtected (j : Fin L) :
      protectedObservedWindow U raw density (sheetQ j) (sheetF j) originalStage (sheetChart j) := by
    have hPos : 0 < ∫ x, sheetF j x ∂μ := by
      rw [hFeng]
      have hPi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
      exact hPi.trans_le (hFamily.2.1 (physical j))
    apply protectedObservedWindow_of_local_energy (hFint j) hPos (fun n => (hAffine j n).1)
      (fun n x => mul_nonneg (pow_nonneg (hRadius j n).le _) (hNon _ _)) he hNon
      (hAffineImage j) (fun R _ => hAllL1 j R)
    intro R _
    filter_upwards [hSheetIn j R] with n hn
    refine ⟨hn, ?_⟩
    intro Q hQ hQB
    have hm := (hAffineImage j n Q hQ).1
    have hSub := (Set.image_mono hQB).trans hn
    have hSame : EqOn (raw (originalStage n)) (density (originalStage n)) (sheetChart j n '' Q) :=
      fun _ hx => (hPlateau _ (hSub hx)).symm
    refine ⟨?_, setIntegral_congr_fun hm hSame⟩
    rw [withDensity_apply _ hm, withDensity_apply _ hm]
    exact lintegral_congr_ae ((ae_restrict_iff' hm).2
      (Eventually.of_forall (fun x hx => congrArg ENNReal.ofReal (hSame hx))))

  have hFloor : ∀ j : Fin L, 4 * Real.pi ^ 2 ≤ ∫ x, sheetF j x ∂μ := by
    intro j
    rw [hFeng]
    exact hFamily.2.1 (physical j)
  -- false here is solely the full-cover 4π² floor used by B2719; axis remains the actual orbit flag.
  have hBudget0 := the_same_separated_windows_classify_their_actual_total_one_stable_chain
    (Fin L) ν E K₀ O U θ g A J sheetF (fun _ => false) originalStage upCenter upRadius
    hν hE hK hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hBudget
    (by intro j; exact hFloor j)
    hRadius hSeparated hProtected hFint hAllL1 hSheetIn
  obtain ⟨τ, collision, _, _, hτ, _, _, _, hEps0, hFiniteBudget, _⟩ := hBudget0
  let finalStage := originalStage ∘ τ
  have hWindows (ε : ℝ) (hε : 0 < ε) : ∃ (R δ : Fin L → ℝ),
      let P := fun j => (Finset.univ : Finset (Fin L)).image (fun j' => (collision j j').getD 0)
      let W := fun j => Metric.closedBall (0 : E4) (R j) \ ⋃ p ∈ P j, Metric.ball p (δ j)
      (∀ j, 1 < R j ∧ 0 < δ j ∧ IsCompact (W j) ∧ MeasurableSet (W j) ∧
        roundEnergy (physical j) - ε < ∫ x in W j, sheetF j x) ∧
      (∀ j, Tendsto (fun n => ∫ x in W j, sheetQ j (τ n) x) atTop
        (𝓝 (∫ x in W j, sheetF j x))) ∧
      ∀ᶠ n in atTop,
        (∀ j, let M := sheetChart j (τ n) '' W j
          MeasurableSet M ∧ M ⊆ U ∧
          (∫ x in M, raw (finalStage n) x) = (∫ x in M, density (finalStage n) x) ∧
          (∫ x in W j, sheetQ j (τ n) x) = (∫ x in M, density (finalStage n) x) ∧
          roundEnergy (physical j) - ε ≤ (∫ x in M, raw (finalStage n) x)) ∧
        (∀ i j, i ≠ j → Disjoint (sheetChart i (τ n) '' W i) (sheetChart j (τ n) '' W j)) := by
    obtain ⟨R,δ,hW,hLimit,hEvent⟩ := hEps0 Finset.univ ε hε
    refine ⟨R, δ, (fun j => ?_), (fun j => hLimit j (Finset.mem_univ _)), ?_⟩
    · obtain ⟨hR,hδ,hK,hMeas,hLower⟩ := hW j (Finset.mem_univ _)
      refine ⟨hR,hδ,hK,hMeas,?_⟩
      have hLower' : (∫ x, sheetF j x ∂μ) - ε < _ := hLower
      rw [hFeng] at hLower'
      exact hLower'
    filter_upwards [hEvent] with n hn
    refine ⟨fun j => ?_, fun i j hij => hn.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
    obtain ⟨hm,hMU,_,_,hRaw,hLower,_⟩ := hn.1 j (Finset.mem_univ _)
    have hAffineRead := (hAffineImage j (τ n) _ (hW j (Finset.mem_univ _)).2.2.2.1).2
    refine ⟨hm,hMU,hRaw,hAffineRead,?_⟩
    have hLower' : (∫ x, sheetF j x ∂μ) - ε ≤ _ := hLower
    rw [hFeng] at hLower'
    exact hLower'.trans_eq (hAffineRead.trans hRaw.symm)
  let mixed := ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
  have hGroup : (∑ j : Fin L, roundEnergy (physical j)) = (ν : ℝ) * mixed :=
    exact_full_cover_fibre_budget hν physical axis roundEnergy hFibers
  have hSumE : (∑ j : Fin L, roundEnergy (physical j)) ≤ E := by
    have hE' : (∑ j : Fin L, ∫ x, sheetF j x ∂μ) ≤ E :=
      hFiniteBudget (Finset.univ : Finset (Fin L))
    have hh : (∑ j : Fin L, ∫ x, sheetF j x ∂μ) =
        ∑ j : Fin L, roundEnergy (physical j) :=
      Finset.sum_congr rfl (fun j _ => hFeng j)
    rw [hh] at hE'
    exact hE'
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
  have hNormalized : mixed ≤ E / (ν : ℝ) :=
    (le_div_iff₀ hνR).2 (by rw [mul_comm,← hGroup]; exact hSumE)
  have hSector (d ε : ℝ) (hd : 0 < d) (hBU : Metric.ball x₀ d ⊆ U) (hε : 0 < ε) :
      ∀ᶠ n in atTop, mixed - ε ≤
        ∫ x in originalStrictSector ν G ∩ Metric.ball x₀ d, raw (finalStage n) x := by
    let B := Metric.ball x₀ d
    let C := originalStrictSector ν G ∩ B
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hC : MeasurableSet C := (native_strict_sector_measurable ν G).inter hB
    have hCU : C ⊆ U := Set.inter_subset_right.trans hBU
    have hCraw (n : ℕ) :
        (∫ x in C, raw (finalStage n) x) = ∫ x in C, density (finalStage n) x :=
      setIntegral_congr_fun hC (fun _ hx => (hPlateau _ (hCU hx)).symm)
    by_cases hNL : Nonempty (Fin L)
    · let η := (ν : ℝ) * ε / ((L : ℝ) + 1)
      have hL : 0 < (L : ℝ) + 1 := by positivity
      have hη : 0 < η := div_pos (mul_pos hνR hε) hL
      have hLoss : (L : ℝ) * η ≤ (ν : ℝ) * ε := by
        calc
          _ ≤ ((L : ℝ) + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
          _ = _ := by dsimp [η]; field_simp [hL.ne']
      obtain ⟨R,δ,hW,_hLimit,hEv⟩ := hWindows η hη
      let P := fun j => (Finset.univ : Finset (Fin L)).image (fun j' => (collision j j').getD 0)
      let W := fun j => Metric.closedBall (0 : E4) (R j) \ ⋃ p ∈ P j, Metric.ball p (δ j)
      have hAll : ∀ᶠ n in atTop, ∀ j, sheetChart j (τ n) '' W j ⊆ B := by
        apply Filter.eventually_all.2
        intro j
        have hCov := shrinking_affine_image_is_eventually_in_each_original_ball (upCenter j) (upRadius j)
          x₀ (R j) d (hBase j).1 (hBase j).2 hd
        exact (hτ.tendsto_atTop.eventually hCov).mono
          (fun n hn => (Set.image_mono Set.sdiff_subset).trans hn)
      have hStable (γ : DeckGroup ν) (x : E4) : G γ x ∈ B ↔ x ∈ B := by
        have hDistance := (G γ).isometry.dist_eq x x₀
        rw [hFix hNL γ] at hDistance
        simp only [B, Metric.mem_ball, hDistance]
      have hSame (n : ℕ) (γ : DeckGroup ν) :
          (fun x => density (finalStage n) (G γ x)) =ᵐ[μ.restrict B] density (finalStage n) := by
        have hsub : B ⊆ U ∩ D (asInt γ) ⁻¹' U := by
          intro x hx
          exact ⟨hBU hx, by simpa only [Set.mem_preimage, hD hNL γ] using hBU ((hStable γ x).mpr hx)⟩
        have hAE : (fun x => density (finalStage n) (D (asInt γ) x))
            =ᵐ[μ.restrict (U ∩ D (asInt γ) ⁻¹' U)] density (finalStage n) :=
          (hNative (finalStage n)).2.2.1 (asInt γ)
        have hAE' : (fun x => density (finalStage n) (D (asInt γ) x))
            =ᵐ[μ.restrict B] density (finalStage n) :=
          ae_mono (Measure.restrict_mono_set μ hsub) hAE
        rw [hD hNL γ] at hAE'
        exact hAE'
      filter_upwards [hEv,hAll] with n hn hIn
      let M := fun j => sheetChart j (τ n) '' W j
      have hMeasure := sector_mass_on_same_saturated_set ν G hG (density (finalStage n))
        (he _) B hB hStable (hSame n)
      have hEach (j : Fin L) :
          roundEnergy (physical j) - η ≤ ∫ x in M j, density (finalStage n) x :=
        (hn.1 j).2.2.2.2.trans_eq (hn.1 j).2.2.1
      have hAllMass := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun j _ => hEach j)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hAllMass
      have hBallMass := disjoint_native_window_sum_is_below_its_actual_ball B
        (density (finalStage n)) M (he _) (hNon _)
        (fun j => ⟨(hn.1 j).1,hIn j⟩) (fun _ _ hij => hn.2 _ _ hij)
      have hScale : (ν : ℝ) * (mixed - ε) ≤
          (ν : ℝ) * (∫ x in C, raw (finalStage n) x) := calc
        _ = (∑ j : Fin L, roundEnergy (physical j)) - (ν : ℝ) * ε := by rw [mul_sub, ← hGroup]
        _ ≤ (∑ j : Fin L, roundEnergy (physical j)) - (L : ℝ) * η := sub_le_sub_left hLoss _
        _ ≤ ∑ j : Fin L, ∫ x in M j, density (finalStage n) x := hAllMass
        _ ≤ ∫ x in B, density (finalStage n) x := hBallMass
        _ = _ := by rw [hCraw]; exact hMeasure
      exact le_of_mul_le_mul_left hScale hνR
    · let : IsEmpty (Fin L) := not_nonempty_iff.mp hNL
      have hZ : mixed = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hνR.ne'
        rw [← hGroup]
        simp
      exact Eventually.of_forall (fun n => by
        rw [hZ, hCraw]
        exact (by linarith : (0 : ℝ) - ε ≤ 0).trans (integral_nonneg (hNon _)))
  exact ⟨N, σ, roundEnergy, axis, center, radius, hFamily, hMaximal,
    L, physical, rep, upCenter, upRadius, deckIndex,
    ⟨hRep,hRepRead,hFibers,hRadius,hBase,hSeparated,hDeckOne,hDeckMul,hTransitive,hDeckRead,hAxis⟩,
    G,move,fEnergy,qOriginal,τ,collision,hG,hFix,hmoves,hProfRead,hRound,hRepAE,
    (fun j => ⟨hFint j,hFeng j⟩),hAllL1,hτ,hFamily.1.comp hτ,hWindows,hGroup,hSumE,hNormalized,hSector⟩

end KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy
