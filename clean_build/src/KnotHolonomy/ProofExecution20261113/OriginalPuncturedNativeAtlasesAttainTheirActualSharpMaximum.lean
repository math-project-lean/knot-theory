import KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
import KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy

noncomputable section
open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open scoped _root_.Topology ENNReal NNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum

universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckWindowsHaveTheirActualBufferedPhysicalCharts
  (the_same_maximal_bubble_deck_windows_have_their_actual_buffered_physical_charts)
open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.BudgetSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall (the_actual_affine_quartic_mass_uses_its_own_image)
open private spatialRotationIso finiteDeckCircle finiteDeckCircle_intCast from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

def NativeRoundReadVia (C : (ℕ → E4 → ℝ) → (E4 → ℝ) → Prop)
    (density : ℕ → E4 → ℝ) (sourceIndex σ : ℕ → ℕ)
    (center : ℕ → E4) (radius : ℕ → ℝ) (M : ℝ)
    (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ) : Prop :=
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
        C q fEnergy ∧
        (∀ n (Q : Set E4), MeasurableSet Q →
          (∫ x in Q, q n x) = ∫ x in (fun x : E4 => center n + radius n • x) '' Q, density (sourceIndex (σ n)) x) ∧
        M = (∫ p, energyUp p ∂S4RoundVolume.roundVolume)

def NativeRoundPuncturedRead (density : ℕ → E4 → ℝ) (sourceIndex σ : ℕ → ℕ)
    (center : ℕ → E4) (radius : ℕ → ℝ) (M : ℝ) (bad : Finset E4)
    (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ) : Prop :=
  NativeRoundReadVia.{v} (OffFiniteNativeMassConvergence bad) density sourceIndex σ center radius M fEnergy q

def OldFullNativeAtlasFamily (density : ℕ → E4 → ℝ) (sourceIndex : ℕ → ℕ)
    (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) : Prop :=
  StrictMono σ ∧
  (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) ∧
  (∀ i n, 0 < radius i n) ∧
  (∀ i j, i ≠ j → Tendsto (fun n =>
    radius i n / radius j n + radius j n / radius i n +
      dist (center i n) (center j n) / radius i n) atTop atTop) ∧
  (∀ i, ∃ (f : E4 → ℝ) (q : ℕ → E4 → ℝ),
    NativeRoundReadVia.{v} (fun q f => ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - f x‖) atTop (𝓝 0))
      density sourceIndex σ (center i) (radius i) (roundEnergy i) f q)

def NativePuncturedAtlasFamily (density : ℕ → E4 → ℝ) (sourceIndex : ℕ → ℕ)
    (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4) : Prop :=
  StrictMono σ ∧
  (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) ∧
  (∀ i n, 0 < radius i n) ∧
  (∀ i j, i ≠ j → Tendsto (fun n =>
    radius i n / radius j n + radius j n / radius i n +
      dist (center i n) (center j n) / radius i n) atTop atTop) ∧
  (∀ i, ∃ (f : E4 → ℝ) (q : ℕ → E4 → ℝ),
    NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i) (roundEnergy i) (bad i) f q)

theorem old_full_native_atlas_family_is_admitted_with_empty_punctures
    (density : ℕ → E4 → ℝ) (sourceIndex : ℕ → ℕ)
    (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (hOld : OldFullNativeAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius) :
    NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius (fun _ => ∅) := by
  refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, ?_⟩
  intro i
  obtain ⟨f, q, N₀, A, hA, hC, u, b, hi, hnn, hsix, hpull, hf, hfn, hq, hqn, hLocal, hMom, hM⟩ :=
    hOld.2.2.2.2 i
  exact ⟨f, q, N₀, A, hA, hC, u, b, hi, hnn, hsix, hpull, hf, hfn, hq, hqn,
    old_full_native_ball_rows_give_the_empty_puncture q f hq hf hLocal, hMom, hM⟩

def ActualPuncturedAtlasOrbits (ν : ℕ) (x₀ : E4)
    (N : ℕ) (axis : Fin N → Bool) (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) : Prop :=
  ∃ (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin L ≃ Fin L),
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

def SameNativeFullLiftPuncturedRawWindows
    (ν : ℕ) [NeZero ν] (E : ℝ) (U : Set E4) (x₀ : E4) (raw density : ℕ → E4 → ℝ)
    (sourceIndex σ : ℕ → ℕ)
    (N : ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
    (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ)
    (bad : Fin N → Finset E4) : Prop :=
  ∃ (fEnergy : Fin N → E4 → ℝ) (qOriginal : Fin N → ℕ → E4 → ℝ),
    (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
      (roundEnergy i) (bad i) (fEnergy i) (qOriginal i)) ∧
  ∃ (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
    (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
    (deckIndex : DeckGroup ν → Fin L ≃ Fin L),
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
    (∀ i, axis i = true → ∀ n, ASDGeometry.normalProjection (upCenter (rep i) n) = 0) ∧
    let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
    ∃ (move : Fin L → DeckGroup ν),
      (∀ j, deckIndex (move j) (rep (physical j)) = j) ∧
      let originalStage := sourceIndex ∘ σ
      let sheetChart := fun j n (x : E4) => upCenter j n + upRadius j n • x
      let sheetQ := fun j n x => (upRadius j n)^4 * density (originalStage n) (sheetChart j n x)
      let sheetF := fun j x => fEnergy (physical j) ((G (move j)).symm x)
      let sheetBad := fun j => (bad (physical j)).image (G (move j))
      let mixed := ∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
      (∀ j, OffFiniteNativeMassConvergence (sheetBad j) (sheetQ j) (sheetF j)) ∧
      (∀ j, (∫ x, sheetF j x) = roundEnergy (physical j)) ∧
      (∑ j : Fin L, roundEnergy (physical j)) = (ν : ℝ) * mixed ∧
      (∑ j : Fin L, roundEnergy (physical j)) ≤ E ∧
      mixed ≤ E / (ν : ℝ) ∧
      (N : ℝ) ≤ E / (4 * Real.pi ^ 2) ∧
      ∃ (τ : ℕ → ℕ) (collision : Fin L → Fin L → Option E4),
        StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (R δ : Fin L → ℝ),
          let P := fun j => (Finset.univ : Finset (Fin L)).image
            (fun k => (collision j k).getD 0) ∪ sheetBad j
          let W := fun j => Metric.closedBall (0 : E4) (R j) \ ⋃ z ∈ P j, Metric.ball z (δ j)
          (∀ j, 1 < R j ∧ 0 < δ j ∧ IsCompact (W j) ∧ MeasurableSet (W j) ∧
            Disjoint (W j) (sheetBad j : Set E4) ∧
            roundEnergy (physical j) - ε < ∫ x in W j, sheetF j x) ∧
          (∀ j, Tendsto (fun n => ∫ x in W j, sheetQ j (τ n) x)
            atTop (𝓝 (∫ x in W j, sheetF j x))) ∧
          ∀ᶠ n in atTop,
            (∀ j, let K := sheetChart j (τ n) '' W j
              MeasurableSet K ∧ K ⊆ U ∧
              (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (originalStage (τ n))) K =
                (volume : Measure E4).withDensity (ENNReal.ofReal ∘ density (originalStage (τ n))) K ∧
              (∫ x in K, raw (originalStage (τ n)) x) =
                (∫ x in K, density (originalStage (τ n)) x) ∧
              roundEnergy (physical j) - ε ≤ ∫ x in K, raw (originalStage (τ n)) x) ∧
            (∀ j k, j ≠ k → Disjoint (sheetChart j (τ n) '' W j) (sheetChart k (τ n) '' W k))

set_option linter.unusedVariables false in
def ExpectedWholeB2795 : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x-x₀)
    let Rot := fun k => (integerRotationEntry ν k : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ k x, x ∈ U ∩ D k ⁻¹' U → ∀ i j : Fin 4,
      g (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4, Rot k i p * g x p q * Rot k j q) →
    (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ j : Fin 4, Rot k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
    (∀ n, (∫ x in K₀, raw n x) ≤ E) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4),
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      ActualPuncturedAtlasOrbits ν x₀ N axis center radius ∧
      SameNativeFullLiftPuncturedRawWindows.{v} ν E U x₀ raw density sourceIndex σ N roundEnergy axis center radius bad ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (oldEnergy : Fin M → ℝ) (oldAxis : Fin M → Bool)
        (oldCenter : Fin M → ℕ → E4) (oldRadius : Fin M → ℕ → ℝ),
        OldFullNativeAtlasFamily.{v} density sourceIndex M τ oldEnergy oldAxis oldCenter oldRadius →
        ActualPuncturedAtlasOrbits ν x₀ M oldAxis oldCenter oldRadius →
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ oldEnergy oldAxis oldCenter oldRadius (fun _ => ∅) ∧ M ≤ N)

set_option maxHeartbeats 24000000 in
theorem the_original_punctured_native_atlases_attain_their_actual_sharp_maximum :
    ExpectedWholeB2795.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot hν hE hK hO hU hx₀ hUO hOK
    hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  let μ : Measure E4 := volume
  have hUK : U ⊆ K₀ := hUO.trans hOK
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK hUK hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  have he (n : ℕ) : Integrable (density n) μ := (hCut n).2.1
  have hNon (n : ℕ) (x : E4) : 0 ≤ density n x := (hCut n).2.2.1 x
  have hCutBudget (n : ℕ) : (∫ x, density n x ∂μ) ≤ E :=
    (hCut n).2.2.2.2.2.trans (hBudget n)
  have hMass : ∀ n, (μ.withDensity (fun x => ENNReal.ofReal (density n x))) Set.univ ≤
      ENNReal.ofReal E := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (he n) (Eventually.of_forall (hNon n))]
    exact ENNReal.ofReal_le_ofReal (hCutBudget n)
  have hNative n := the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass
    ν ell x₀ K₀ O U θ g (A n) (J n) hK hO hU hUO hOK hθ hθRange hθOne hMetric hMetricPos
    (hRows n) (hA n) hGMetric (hGA n)
  have extractFor (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
      (hFamily : NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad)
      (hOrbits : ActualPuncturedAtlasOrbits ν x₀ N axis center radius) :
      SameNativeFullLiftPuncturedRawWindows.{v} ν E U x₀ raw density sourceIndex σ N roundEnergy axis center radius bad := by
    obtain ⟨L, physical, rep, upCenter, upRadius, deckIndex, hRep, hRepRead, hFibers, hRadius,
      hBase, hSeparated, hDeckOne, hDeckMul, hTransitive, hDeckRead, hAxis⟩ := hOrbits
    choose fEnergy qOriginal hProf using hFamily.2.2.2.2
    have hRepF (i : Fin N) : Integrable (fEnergy i) μ := by
      obtain ⟨_, _, _, _, _, _, h⟩ := hProf i
      exact h.2.2.2.2.1
    have hRepFN (i : Fin N) (x : E4) : 0 ≤ fEnergy i x := by
      obtain ⟨_, _, _, _, _, _, h⟩ := hProf i
      exact h.2.2.2.2.2.1 x
    have hRound (i : Fin N) : (∫ x, fEnergy i x ∂μ) = roundEnergy i := by
      obtain ⟨Ebundle, Conn, hC, hL, energyUp, b, hi, _, _, hp, _, _, _, _, _, _, hE⟩ := hProf i
      exact (the_same_punctured_profile_retains_its_actual_total_round_energy energyUp hi b (fEnergy i) hp).trans hE.symm
    let originalStage := sourceIndex ∘ σ
    let repChart := fun i n (x : E4) => center i n + radius i n • x
    let repQ := fun i n x => (radius i n)^4 * density (originalStage n) (repChart i n x)
    have hRepAE (i : Fin N) (n : ℕ) : qOriginal i n =ᵐ[μ] repQ i n := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq, _, _, hMoment, _⟩ := hProf i
      exact actual_quartic_read_of_every_measurable_moment (density (originalStage n)) (qOriginal i n)
        (center i n) (radius i n) (hFamily.2.2.1 i n) (he _) (hq n) (hMoment n)
    have hRepLocal (i : Fin N) : OffFiniteNativeMassConvergence (bad i) (qOriginal i) (fEnergy i) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hLocal, _, _⟩ := hProf i
      exact hLocal
    -- B2793's actual spatial action and overlap proof is inserted here without changing originals.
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
    let sheetBad := fun j : Fin L => (bad (physical j)).image (G (move j))
    have hSheetLocal (j : Fin L) : OffFiniteNativeMassConvergence (sheetBad j) (sheetQ j) (sheetF j) := by
      let i := physical j
      let rot := G (move j)
      apply off_finite_mass_reads_survive_the_actual_orthogonal_sheet rot (bad i) (qOriginal i)
        (sheetQ j) (fEnergy i) (hRepLocal i)
      intro R
      let B := Metric.closedBall (0 : E4) R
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
      have hSame : sheetQ j n =ᵐ[μ.restrict B] fun x => repQ i n (rot.symm x) := by
        simpa only [sheetQ, sheetChart, repQ, repChart, hCenter, hRad, i, rot, B] using hSameAE
      exact hSame.trans (ae_mono Measure.restrict_le_self hComp)
    have hFint (j : Fin L) : Integrable (sheetF j) μ :=
      (G (move j)).symm.measurePreserving.integrable_comp_of_integrable (hRepF (physical j))
    have hFeng (j : Fin L) : (∫ x, sheetF j x ∂μ) = roundEnergy (physical j) := by
      exact ((original_rotated_profile_keeps_its_exact_integral_and_ball_difference
        (G (move j)) (fun _ => 0) (fEnergy (physical j)) 1).1.trans (hRound (physical j)))
    have hUpFloor (j : Fin L) :
        (if (false : Bool) then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ ∫ x, sheetF j x ∂μ := by
      rw [hFeng]
      exact hFamily.2.1 (physical j)
    obtain ⟨τ, collision, _scaleLimit, _centerLimit, hMono, _hLimits, _hCollision,
      _hProtected, hWindows, hSum, _hFinite, _hCount⟩ :=
      the_same_native_punctured_windows_have_their_actual_sharp_budget
        (Fin L) ν E K₀ O U θ g A J sheetBad sheetF (fun _ => false) originalStage upCenter upRadius
        hν hE hK hUO hOK hθ hθRange hθOne hMetric hMetricPos
        hRows hA hBudget hUpFloor hRadius hSeparated hFint
        (fun j x => hRepFN (physical j) ((G (move j)).symm x)) hSheetLocal hSheetIn
    have hUpper : (∑ j : Fin L, roundEnergy (physical j)) ≤ E := by
      have hEq : (∑ j : Fin L, ∫ x, sheetF j x ∂μ) = ∑ j : Fin L, roundEnergy (physical j) :=
        Finset.sum_congr rfl (fun j _ => hFeng j)
      rw [← hEq]
      exact hSum Finset.univ
    have hFiberSum := exact_full_cover_fibre_budget hν physical axis roundEnergy hFibers
    have hMixed : (∑ i : Fin N, if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i) ≤ E / (ν : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hν)).mpr
      rw [mul_comm, ← hFiberSum]
      exact hUpper
    have hQuantum : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hLUpper : (L : ℝ) * (4 * Real.pi ^ 2) ≤ E := by
      calc
        _ = ∑ _j : Fin L, 4 * Real.pi ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin L, roundEnergy (physical j) :=
          Finset.sum_le_sum (fun j _ => hFamily.2.1 (physical j))
        _ ≤ E := hUpper
    have hNL : N ≤ L := by
      have hInj : Function.Injective rep := fun i j hij => by
        simpa only [hRep] using congrArg physical hij
      simpa using Fintype.card_le_of_injective rep hInj
    have hNUpper : (N : ℝ) ≤ E / (4 * Real.pi ^ 2) := by
      exact (le_div_iff₀ hQuantum).mpr
        ((mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ L by exact_mod_cast hNL) hQuantum.le).trans hLUpper)
    refine ⟨fEnergy, qOriginal, hProf, L, physical, rep, upCenter, upRadius, deckIndex, hRep,
      hRepRead, hFibers, hRadius, hBase, hSeparated, hDeckOne, hDeckMul, hTransitive, hDeckRead, hAxis,
      move, hmoves, hSheetLocal, hFeng, hFiberSum, hUpper, hMixed, hNUpper, τ, collision, hMono,
      hFamily.1.comp hMono, ?_⟩
    intro ε hε
    obtain ⟨R, δ, hGood, hConv, hEventually⟩ := hWindows Finset.univ ε hε
    refine ⟨R, δ, ?_, (fun j => hConv j (Finset.mem_univ j)), ?_⟩
    · intro j
      rw [← hFeng j]
      exact hGood j (Finset.mem_univ j)
    · filter_upwards [hEventually] with n hn
      refine ⟨?_, fun j k h => hn.2 j (Finset.mem_univ j) k (Finset.mem_univ k) h⟩
      intro j
      let W := Metric.closedBall (0 : E4) (R j) \ ⋃ z ∈
        ((Finset.univ : Finset (Fin L)).image (fun k => (collision j k).getD 0) ∪ sheetBad j), Metric.ball z (δ j)
      have hWM : MeasurableSet W := (hGood j (Finset.mem_univ j)).2.2.2.1
      obtain ⟨hKmeas, hKU, _, hRawMeasure, hRawCut, hLower, _⟩ := hn.1 j (Finset.mem_univ j)
      have hAffine := the_actual_affine_quartic_mass_uses_its_own_image
        (density (originalStage (τ n))) (upCenter j (τ n)) (upRadius j (τ n))
        (hRadius j (τ n)) (he _)
      have hRead : (∫ x in W, sheetQ j (τ n) x) =
          ∫ x in sheetChart j (τ n) '' W, density (originalStage (τ n)) x :=
        hAffine.2 W hWM
      have hLower' : roundEnergy (physical j) - ε ≤ ∫ x in W, sheetQ j (τ n) x := by
        rw [← hFeng j]
        exact hLower
      exact ⟨hKmeas, hKU, hRawMeasure, hRawCut, hLower'.trans (hRead.trans hRawCut.symm).le⟩
  let Attainable (N : ℕ) : Prop :=
    ∃ (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4),
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      ActualPuncturedAtlasOrbits ν x₀ N axis center radius
  let upperBound : ℝ := E / (4 * Real.pi ^ 2)
  have hBoundNonneg : 0 ≤ upperBound := div_nonneg hE (by positivity)
  have hCardinalityBound (N : ℕ) (hN : Attainable N) : (N : ℝ) ≤ upperBound := by
    obtain ⟨σ, energy, axis, center, radius, bad, hFamily, hOrbits⟩ := hN
    obtain ⟨F, q, _, L, phys, rep, upC, upR, deck, _, _, _, _, _, _, _, _, _, _, _,
      move, _, _, _, _, _, _, hCard, _⟩ := extractFor N σ energy axis center radius bad hFamily hOrbits
    exact hCard
  obtain ⟨M, σ₀, energy₀, axis₀, center₀, radius₀, hLegacy, hLegacyOrbit, _, _, _⟩ :=
    the_same_maximal_bubble_deck_windows_have_their_actual_buffered_physical_charts.{v}
      ν E density sourceIndex x₀ hν hE hMass he hNon
  have hOld : OldFullNativeAtlasFamily.{v} density sourceIndex M σ₀ energy₀ axis₀ center₀ radius₀ := by
    refine ⟨hLegacy.1, hLegacy.2.1, hLegacy.2.2.1, hLegacy.2.2.2.1, ?_⟩
    intro i
    obtain ⟨N₀, A₀, hA₀, hC₀, e₀, b₀, f₀, q₀, hn⟩ := hLegacy.2.2.2.2 i
    exact ⟨f₀, q₀, N₀, A₀, hA₀, hC₀, e₀, b₀, hn⟩
  have hSeed : Attainable M :=
    ⟨σ₀, energy₀, axis₀, center₀, radius₀, (fun _ => ∅),
      old_full_native_atlas_family_is_admitted_with_empty_punctures _ _ _ _ _ _ _ _ hOld, hLegacyOrbit⟩
  let upper : ℕ := Nat.floor upperBound
  let N := Nat.findGreatest Attainable upper
  have hN : Attainable N := Nat.findGreatest_spec
    ((Nat.le_floor_iff hBoundNonneg).2 (hCardinalityBound M hSeed)) hSeed
  have hMax (M' : ℕ) (hM' : Attainable M') : M' ≤ N :=
    Nat.le_findGreatest ((Nat.le_floor_iff hBoundNonneg).2 (hCardinalityBound M' hM')) hM'
  obtain ⟨σ, roundEnergy, axis, center, radius, bad, hFamily, hOrbits⟩ := hN
  refine ⟨N, σ, roundEnergy, axis, center, radius, bad, hFamily, hOrbits,
    extractFor N σ roundEnergy axis center radius bad hFamily hOrbits, ?_, ?_⟩
  · intro M τ energy a c r S hF hO'
    exact hMax M ⟨τ, energy, a, c, r, S, hF, hO'⟩
  · intro M τ energy a c r hOld hO'
    have hP := old_full_native_atlas_family_is_admitted_with_empty_punctures _ _ _ _ _ _ _ _ hOld
    exact ⟨hP, hMax M ⟨τ, energy, a, c, r, (fun _ => ∅), hP, hO'⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
