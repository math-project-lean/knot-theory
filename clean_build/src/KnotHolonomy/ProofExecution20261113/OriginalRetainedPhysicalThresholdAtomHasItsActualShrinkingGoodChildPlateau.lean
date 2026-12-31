import KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.B2890NativeAtomBufferedCofinalLower
import KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead
import KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow
import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
import KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative (ActualSameReturnedWeakDefectLogShells)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport (ActualRawPhysicalLogShellDecision)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport (actualClippedUnitLogShell)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogClosedSupport actualLargeWeakLogNormalizedClip actualLargeWeakLogInverseDilation actualLargeWeakLogScaledSignedDensity)
open OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation (originalLogDefectRing)
open OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts (BufferedOriginalResidualCover)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau

open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

def ExpectedB2890ActualChildOnGivenRetainedRows : Prop :=
  ∀ (x₀ p : E4) (Kwin U : Set E4) (δ d E : ℝ)
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
    let aff := fun n (x : E4) => Y n + s n • x
    IsCompact Kwin → 0 < δ → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
    0 ≤ E → StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
    ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
    (∀ n, Integrable (cutoff n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ cutoff n x) → (∀ n, (∫ x, cutoff n x) ≤ E) →
    (∀ n, EqOn (cutoff n) (raw n) U) →
    (∀ n, physical n = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (cutoff (j n) x))) →
    (∀ n, (pad n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
    (∀ᶠ n in atTop, aff n '' Kwin ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad n : Measure E4) B = ENNReal.ofReal (∫ x in aff n '' B, raw (j n) x)) →
           ∃ (κ : ℕ → ℕ) (tObs : ℕ → ℝ) (ι : ℕ → ℕ) (y : ℕ → E4)
             (ρchild : ℕ → ℝ) (α : ℝ),
           let parentObs := κ
           let parentAt := parentObs ∘ ι
           let physicalRow := j ∘ parentAt
           let parentChild := fun n (x : E4) => y n + (8 * ρchild n) • x
           let childCenter := fun n => aff (parentAt n) (y n)
           let childScale := fun n => s (parentAt n) * (8 * ρchild n)
           let childChart := fun n (x : E4) => childCenter n + childScale n • x
           let childDensity := fun n x => (childScale n)^4 * raw (physicalRow n) (childChart n x)
           let Pinner := Metric.closedBall (0 : E4) (1/8)
           StrictMono κ ∧ StrictMono ι ∧ StrictMono physicalRow ∧
           Tendsto tObs atTop (𝓝 0) ∧
           (∀ n,
             let B := Metric.closedBall p (tObs n)
             0 < tObs n ∧ B ⊆ interior Kwin ∧ aff (parentObs n) '' B ⊆ U ∧
             (pad (parentObs n) : Measure E4) B =
               ENNReal.ofReal (∫ x in aff (parentObs n) '' B, raw (j (parentObs n)) x) ∧
             ENNReal.ofReal (δ / 2) ≤ (pad (parentObs n) : Measure E4) B) ∧
           0 < α ∧ Tendsto y atTop (𝓝 p) ∧ Tendsto ρchild atTop (𝓝 0) ∧
           Tendsto childCenter atTop (𝓝 x₀) ∧ Tendsto childScale atTop (𝓝 0) ∧
           (∀ n, 0 < ρchild n ∧ 0 < childScale n ∧
             childScale n / s (parentAt n) = 8 * ρchild n ∧
             childChart n = aff (parentAt n) ∘ parentChild n) ∧
           Tendsto (pad ∘ parentAt) atTop (𝓝 Lpad) ∧
           (∀ n, parentChild n '' Metric.closedBall (0 : E4) 1 ⊆ interior Kwin ∧
             childChart n '' Metric.closedBall (0 : E4) 1 ⊆ U ∧
             childChart n '' Pinner = Metric.closedBall (childCenter n) (s (parentAt n) * ρchild n) ∧
             IntegrableOn (childDensity n) (Metric.closedBall (0 : E4) 1) (volume : Measure E4) ∧
             (∫ x in Pinner, childDensity n x) = α ∧
             (∫ x in childChart n '' Pinner, raw (physicalRow n) x) = α ∧
             (∫ x in Metric.ball (0 : E4) 1, childDensity n x) < δ) ∧
           ∀ (Cpt : Set E4), IsCompact Cpt →
             ∀ᶠ n in atTop, ∀ z ∈ Cpt, ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 →
               let B := Metric.closedBall z t
               parentChild n '' B ⊆ interior Kwin ∧ childChart n '' B ⊆ U ∧
               (∫ x in B, childDensity n x) =
                 (∫ x in childChart n '' B, raw (physicalRow n) x) ∧
               (∫ x in childChart n '' B, raw (physicalRow n) x) ≤ α

set_option maxHeartbeats 4000000 in
theorem the_given_retained_native_atom_has_its_actual_shrinking_physical_child :
    ExpectedB2890ActualChildOnGivenRetainedRows := by
  intro x₀ p Kwin U δ d E j Y s raw cutoff physical pad Lpad aff
    hKwin hδ hd hDisk hE hj hY hs hsPos hAtom hPadWeak hCutI hCutNN hCap hRaw hMeasure hPad hRead
  let Uinner := interior Kwin
  have hUinner : IsOpen Uinner := isOpen_interior
  have hpInner : p ∈ Uinner := hDisk (Metric.mem_closedBall_self hd.le)
  let ePad := fun n : ℕ => Kwin.indicator (fun y => (s n)^4 * cutoff (j n) (aff n y))
  have hNormalized (n : ℕ) :=
    B2890NativePaddedCutoffRead.the_same_native_restricted_cutoff_has_its_exact_padded_density
      (Y n) (s n) Kwin (physical n) (cutoff (j n)) E (hsPos n) hKwin.isClosed.measurableSet
      (hCutI (j n)) (hCutNN (j n)) (hMeasure n) (hCap (j n))
  have hPadMeasure (n : ℕ) :
      (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (ePad n x)) = (pad n : Measure E4) :=
    (hNormalized n).2.2.2.2.2.2.trans (hPad n).symm
  obtain ⟨κ,tObs,hκ,htObs,hEvery⟩ :=
    B2890NativeAtomBufferedCofinalLower.the_same_retained_atom_selects_its_positive_buffered_cofinal_balls
      pad Lpad Kwin p δ d
      (fun n => aff n '' Kwin ⊆ U ∧ ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad n : Measure E4) B = ENNReal.ofReal (∫ x in aff n '' B, raw (j n) x))
      hPadWeak hδ hd hDisk hAtom hRead
  let e := ePad ∘ κ
  have hEI (n : ℕ) : Integrable (e n) (volume : Measure E4) := (hNormalized (κ n)).1
  have hENN (n : ℕ) (x : E4) : 0 ≤ e n x := (hNormalized (κ n)).2.1 x
  have hESupp (n : ℕ) : ∀ᵐ x ∂((volume : Measure E4).restrict Kwinᶜ), e n x = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hKwin.isClosed.measurableSet.compl]
      with x hx
    exact (hNormalized (κ n)).2.2.1 x hx
  have hECap (n : ℕ) : (∫ x, e n x) ≤ E := (hNormalized (κ n)).2.2.2.1
  have hEveryObs (n : ℕ) : ENNReal.ofReal (δ/2) ≤
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))) (Metric.closedBall p (tObs n)) := by
    change ENNReal.ofReal (δ/2) ≤
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (ePad (κ n) x))) _
    rw [hPadMeasure (κ n)]
    exact (hEvery n).2.2.2
  have hFreq : ∃ᶠ n in atTop, ENNReal.ofReal (δ/2) ≤
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))) (Metric.closedBall p (tObs n)) :=
    (Eventually.of_forall hEveryObs).frequently
  obtain ⟨u,ν,hu,_hFinite,_hνSupp,_hνBound,_hSeedAtom,_hMeasuredWeak,_hK,_hO,_hOK,_hP,_hPO,
      centers,α,Rseed,N,y₀,ρ₀,hα,_hαAtom,hSeedR,_hCenters,_hCover,_hThreshold,hy₀,hρ₀,
      hSetup,_hOldI,_hOldR,_hOldPos,_hOldIn,_hOldSmall,_hOldMass,
      χ,θ,W,_hχ,_hχC,_hχS,_hW,_hPW,_hWO,_hχOne,_hθ,_hθC,_hθS,_hθOne,
      hScale₀,hScalePos₀,_hKI,_hOI,_hOKI,_hKQuarter,_hPI,_hPIOI,
      hStageI,hStageRead,hStageP,hUnit,η,_hη,_hηC,_hηS,_hηOne⟩ :=
    OriginalPositivePlateauFitsTheActualInnerGoodBall.the_same_actual_positive_plateau_fits_its_actual_inner_good_ball
      Kwin hKwin e E hE hEI hENN hESupp hECap Uinner p (δ/2) δ
      (fun _ : ℕ => p) tObs hUinner hpInner (half_pos hδ) hδ tendsto_const_nhds htObs hFreq
  let i₀ := fun n : ℕ => u (n + N)
  let t₀ := fun n => 8 * ρ₀ n
  let ψ₀ := fun n (x : E4) => y₀ n + t₀ n • x
  let D₀ := fun n (x : E4) => (t₀ n)^4 * e (i₀ n) (ψ₀ n x)
  have hSmall (n : ℕ) (w : E4) (hw : w ∈ Metric.closedBall p Rseed) (t : ℝ) (ht : t ≤ ρ₀ n) :
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (i₀ n) x)))
        (Metric.closedBall w t) ≤ ENNReal.ofReal α :=
    (hSetup n).2.2.2.2.2 w hw t ht
  obtain ⟨_hUniformI,_hUniformRead,_hUniformImage,hUniform⟩ :=
    OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow.the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass
      p Uinner Rseed α y₀ t₀ ρ₀ e i₀ hUinner hpInner hSeedR hα hy₀ hScale₀
      (fun n => ⟨hScalePos₀ n,le_rfl⟩) hEI hENN hSmall
  have hOne := OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow.the_actual_affine_images_enter_the_same_physical_neighborhood
    p Uinner Rseed y₀ t₀ hUinner hpInner hSeedR hy₀ hScale₀
    (Metric.closedBall (0 : E4) 1) (isCompact_closedBall _ _)
  obtain ⟨Nfin,hFin⟩ := Filter.eventually_atTop.mp (hOne.and hUnit)
  let tail := fun n : ℕ => n + Nfin
  have hTail : StrictMono tail := by
    intro a b hab
    exact Nat.add_lt_add_right hab Nfin
  have hShift : StrictMono (fun n : ℕ => n + N) := by
    intro a b hab
    exact Nat.add_lt_add_right hab N
  let ι := i₀ ∘ tail
  have hι : StrictMono ι := (hu.comp hShift).comp hTail
  let y := y₀ ∘ tail
  let ρchild := ρ₀ ∘ tail
  let baseAt := κ ∘ ι
  have hIndex : StrictMono baseAt := hκ.comp hι
  let childT := fun n => 8 * ρchild n
  let parentChild := fun n (x : E4) => y n + childT n • x
  let childCenter := fun n => aff (baseAt n) (y n)
  let childScale := fun n => s (baseAt n) * childT n
  let childChart := fun n (x : E4) => childCenter n + childScale n • x
  let childDensity := fun n (x : E4) => (childScale n)^4 * raw (j (baseAt n)) (childChart n x)
  let Pinner := Metric.closedBall (0 : E4) (1/8)
  let UnitClosed := Metric.closedBall (0 : E4) 1
  have hTPos (n : ℕ) : 0 < childT n := hScalePos₀ (tail n)
  have hρPos (n : ℕ) : 0 < ρchild n := (hSetup (tail n)).2.1
  have hChartDef (n : ℕ) : childChart n = aff (baseAt n) ∘ parentChild n :=
    B2890NativePaddedCutoffRead.the_same_child_affine_map_is_its_exact_nested_map
      (Y (baseAt n)) (y n) (s (baseAt n)) (childT n)
  have hWholeInner (n : ℕ) : parentChild n '' UnitClosed ⊆ Uinner := by
    have hN : Nfin ≤ tail n := by dsimp only [tail]; omega
    exact ((hFin (tail n) hN).1).trans inter_subset_left
  have hSourceSet (n : ℕ) (B : Set E4) :
      childChart n '' B = aff (baseAt n) '' (parentChild n '' B) := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨parentChild n x, ⟨x, hx, rfl⟩, (congrFun (hChartDef n) x).symm⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, hx, (congrFun (hChartDef n) x).trans hz⟩
  have hPhysU (n : ℕ) (B : Set E4) (hB : parentChild n '' B ⊆ Uinner) :
      childChart n '' B ⊆ U := by
    have hsub : parentChild n '' B ⊆ Kwin := hB.trans interior_subset
    have hh : aff (baseAt n) '' Kwin ⊆ U := ((hEvery (ι n)).1).1
    rw [hSourceSet n B]
    exact (Set.image_mono hsub).trans hh
  have hLocalDensity (n : ℕ) (B : Set E4) (hB : parentChild n '' B ⊆ Uinner) :
      EqOn (childDensity n) (D₀ (tail n)) B := by
    intro x hx
    have hψ : parentChild n x ∈ Kwin :=
      interior_subset (hB ⟨x,hx,rfl⟩)
    have hΦ : childChart n x ∈ U := hPhysU n B hB ⟨x,hx,rfl⟩
    have hΦEq : childChart n x = aff (baseAt n) (parentChild n x) := congrFun (hChartDef n) x
    have hRawEq : cutoff (j (baseAt n)) (childChart n x) =
        raw (j (baseAt n)) (childChart n x) := hRaw (j (baseAt n)) hΦ
    have hNormEq : e (i₀ (tail n)) (ψ₀ (tail n) x) =
        (s (baseAt n))^4 * cutoff (j (baseAt n)) (aff (baseAt n) (parentChild n x)) := by
      change Kwin.indicator
          (fun z => (s (baseAt n))^4 * cutoff (j (baseAt n)) (aff (baseAt n) z)) (parentChild n x) = _
      exact Set.indicator_of_mem hψ _
    calc
      childDensity n x = ((s (baseAt n)) * (childT n))^4 *
          cutoff (j (baseAt n)) (childChart n x) :=
        congrArg (fun a : ℝ => (childScale n)^4 * a) hRawEq.symm
      _ = (childT n)^4 *
          ((s (baseAt n))^4 * cutoff (j (baseAt n)) (aff (baseAt n) (parentChild n x))) := by
        rw [hΦEq]
        ring
      _ = D₀ (tail n) x := by
        change _ = (childT n)^4 * e (i₀ (tail n)) (ψ₀ (tail n) x)
        rw [hNormEq]
  have hPhysicalEq (n : ℕ) (B : Set E4) (hB : MeasurableSet B)
      (hsB : parentChild n '' B ⊆ Uinner) :
      (∫ x in B, childDensity n x) = ∫ x in childChart n '' B, raw (j (baseAt n)) x := by
    have hBinner : parentChild n '' B ⊆ Kwin := hsB.trans interior_subset
    have hMeasChild : MeasurableSet (parentChild n '' B) :=
      B2890NativePaddedCutoffRead.the_native_positive_affine_image_is_measurable
        (y n) (childT n) B (hTPos n) hB
    have hMeasPhys : MeasurableSet (childChart n '' B) := by
      rw [hSourceSet n B]
      exact (hNormalized (baseAt n)).2.2.2.2.1 _ hMeasChild
    have hReadD : (∫ x in B, D₀ (tail n) x) =
        ∫ x in parentChild n '' B, ePad (baseAt n) x :=
      hStageRead (tail n) B hB
    have hReadP : (∫ x in parentChild n '' B, ePad (baseAt n) x) =
        ∫ x in aff (baseAt n) '' (parentChild n '' B), cutoff (j (baseAt n)) x :=
      (hNormalized (baseAt n)).2.2.2.2.2.1 _ hMeasChild hBinner
    calc
      _ = ∫ x in B, D₀ (tail n) x := setIntegral_congr_fun hB (hLocalDensity n B hsB)
      _ = ∫ x in parentChild n '' B, ePad (baseAt n) x := hReadD
      _ = ∫ x in aff (baseAt n) '' (parentChild n '' B), cutoff (j (baseAt n)) x := hReadP
      _ = ∫ x in childChart n '' B, cutoff (j (baseAt n)) x := by rw [hSourceSet n B]
      _ = _ := setIntegral_congr_fun hMeasPhys (fun x hx => hRaw _ (hPhysU n B hsB hx))
  have hy : Tendsto y atTop (𝓝 p) := hy₀.comp hTail.tendsto_atTop
  have hρChild : Tendsto ρchild atTop (𝓝 0) := hρ₀.comp hTail.tendsto_atTop
  have hTChild : Tendsto childT atTop (𝓝 0) := hScale₀.comp hTail.tendsto_atTop
  have hBaseScale : Tendsto (s ∘ baseAt) atTop (𝓝 0) := hs.comp hIndex.tendsto_atTop
  have hChildrenScale : Tendsto childScale atTop (𝓝 0) := by
    simpa only [childScale, Function.comp_apply, mul_zero] using hBaseScale.mul hTChild
  have hChildrenCenter : Tendsto childCenter atTop (𝓝 x₀) := by
    have hBaseCenter := hY.comp hIndex.tendsto_atTop
    have hShiftVector := hBaseScale.smul hy
    simpa only [childCenter, aff, Function.comp_apply, zero_smul, add_zero] using hBaseCenter.add hShiftVector
  have hPosScale (n : ℕ) : 0 < childScale n := mul_pos (hsPos (baseAt n)) (hTPos n)
  have hSubCore : Pinner ⊆ UnitClosed := Metric.closedBall_subset_closedBall (by norm_num)
  have hSubOpen : Metric.ball (0 : E4) 1 ⊆ UnitClosed := Metric.ball_subset_closedBall
  have hClosedCore (n : ℕ) :
      childChart n '' Pinner = Metric.closedBall (childCenter n) (s (baseAt n) * ρchild n) := by
    have hSeedImage : parentChild n '' Pinner = Metric.closedBall (y n) (ρchild n) :=
      (hStageP (tail n)).1
    rw [hSourceSet n Pinner, hSeedImage]
    exact affine_image_closedBall (Y (baseAt n)) (y n) (s (baseAt n)) (ρchild n) (hsPos (baseAt n))
  have hFixedChild (n : ℕ) :
      parentChild n '' UnitClosed ⊆ Uinner ∧ childChart n '' UnitClosed ⊆ U ∧
      childChart n '' Pinner = Metric.closedBall (childCenter n) (s (baseAt n) * ρchild n) ∧
      IntegrableOn (childDensity n) UnitClosed (volume : Measure E4) ∧
      (∫ x in Pinner, childDensity n x) = α ∧
      (∫ x in childChart n '' Pinner, raw (j (baseAt n)) x) = α ∧
      (∫ x in Metric.ball (0 : E4) 1, childDensity n x) < δ := by
    have hCoreWin := (Set.image_mono hSubCore).trans (hWholeInner n)
    have hOpenWin := (Set.image_mono hSubOpen).trans (hWholeInner n)
    have hαCore : (∫ x in Pinner, childDensity n x) = α :=
      (setIntegral_congr_fun measurableSet_closedBall (hLocalDensity n Pinner hCoreWin)).trans
        (hStageP (tail n)).2
    have hAeq : D₀ (tail n) =ᵐ[(volume : Measure E4).restrict UnitClosed] childDensity n := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) measurableSet_closedBall] with x hx
      exact (hLocalDensity n UnitClosed (hWholeInner n) hx).symm
    have hInt : IntegrableOn (D₀ (tail n)) UnitClosed (volume : Measure E4) :=
      (hStageI (tail n)).integrableOn
    have hh : Nfin ≤ tail n := by dsimp only [tail]; omega
    refine ⟨hWholeInner n, hPhysU n UnitClosed (hWholeInner n), hClosedCore n, hInt.congr hAeq, hαCore,
      (hPhysicalEq n Pinner measurableSet_closedBall hCoreWin).symm.trans hαCore, ?_⟩
    exact (setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      (hLocalDensity n (Metric.ball (0 : E4) 1) hOpenWin)).trans_lt (hFin (tail n) hh).2
  refine ⟨κ,tObs,ι,y,ρchild,α,hκ,hι,hj.comp hIndex,htObs,?_,hα,hy,hρChild,hChildrenCenter,hChildrenScale,
    ?_,hPadWeak.comp hIndex.tendsto_atTop,hFixedChild,?_⟩
  · intro n
    let B := Metric.closedBall p (tObs n)
    obtain ⟨hReadN,ht,hB,hM⟩ := hEvery n
    have hBK : B ⊆ Kwin := hB.trans interior_subset
    exact ⟨ht,hB,(Set.image_mono hBK).trans hReadN.1,hReadN.2 _ measurableSet_closedBall hBK,hM⟩
  · intro n
    refine ⟨hρPos n,hPosScale n,?_,hChartDef n⟩
    change (s (baseAt n) * childT n) / s (baseAt n) = childT n
    exact (div_eq_iff (ne_of_gt (hsPos (baseAt n)))).2 (mul_comm _ _)
  · intro Cpt hCpt
    filter_upwards [hTail.tendsto_atTop.eventually (hUniform Cpt hCpt)] with n hn
    intro z hz r hr hR
    let B := Metric.closedBall z r
    obtain ⟨hWin,_,_,hBest⟩ := hn z hz r hr hR
    have hInside : parentChild n '' B ⊆ Uinner := hWin.trans inter_subset_left
    have hEq := hPhysicalEq n B measurableSet_closedBall hInside
    refine ⟨hInside,hPhysU n B hInside,hEq,?_⟩
    exact hEq.symm.trans_le ((setIntegral_congr_fun measurableSet_closedBall
      (hLocalDensity n B hInside)).trans_le hBest)


#print axioms the_given_retained_native_atom_has_its_actual_shrinking_physical_child


def ExpectedB2890OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau : Prop :=
  ∀ (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce E : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (center : ℕ → E4) (r ρ : ℕ → ℝ),
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    IsCompact K₀ → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ Mforce → ActualB2150NativeProjectedEnvelope g U A J Mforce →
    0 ≤ E → (∀ j, (∫ x in K₀, raw j x) ≤ E) →
    Tendsto center atTop (𝓝 x₀) →
    ActualSameReturnedWeakDefectLogShells x₀ U raw cutoff m μ η center r ρ →
    0 < ((η : Measure E4) {x₀}).toReal →
    ∀ εg : ℝ, 0 < εg →
    ∃ (offset : ℕ) (σ K sel k τ nextStage : ℕ → ℕ) (ε : ℝ)
      (clip pad : ℕ → FiniteMeasure E4) (Lclip Lpad : FiniteMeasure E4),
      let R := fun j => ρ (j+offset)
      let c := center ∘ σ
      let a := fun j => Real.log (r (σ j))
      let s := fun n => Real.exp (a (sel n) + (k n : ℝ))
      let Q := fun n => actualLargeWeakLogNormalizedClip (R (sel n)) (s n)
      let Y := fun n => actualClippedUnitLogShell (c (sel n)) (a (sel n)) (R (sel n)) (k n)
      let f := fun n => actualLargeWeakLogInverseDilation (c (sel n)) (s n)
      let aff := fun n (y : E4) => c (sel n) + s n • y
      let j := σ ∘ sel
      let stage := τ ∘ nextStage
      let D := actualLargeWeakLogClosedSupport
      let H : Set E4 := Metric.closedBall 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹
      let Kwin : Set E4 := Metric.closedBall 0 (2 * Real.exp 1) \ Metric.ball 0 ((Real.exp 1)⁻¹ / 2)
      let signed := fun n => actualLargeWeakLogScaledSignedDensity
        (A (source (j n))) (J (source (j n))) (c (sel n)) (s n)
      StrictMono σ ∧ StrictMono sel ∧ StrictMono τ ∧ StrictMono nextStage ∧
      StrictAnti R ∧ Tendsto R atTop (𝓝 0) ∧ (∀ n, 0 < r (σ n) ∧ r (σ n) < R n) ∧
      ActualRawPhysicalLogShellDecision U (raw ∘ σ) (cutoff ∘ σ) (m ∘ σ) c (r ∘ σ) R ∧
      (∀ n, 0 < K n ∧ Real.exp (a n + ((K n - 1 : ℕ) : ℝ)) < R n ∧
        R n ≤ Real.exp (a n + (K n : ℝ))) ∧
      Tendsto (fun n => ((m (σ n) : Measure E4) (originalLogDefectRing (c n) (r (σ n)) (R n))).toReal)
        atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
      0 < ε ∧ (∀ n, k n < K (sel n)) ∧
      (∀ n, r (j n) ≤ s n ∧ s n < R (sel n)) ∧ Tendsto s atTop (𝓝 0) ∧
      ((∃ L₀ : ℕ, ∀ n, s n / r (j n) ≤ Real.exp (L₀ : ℝ)) ∨
        Tendsto (fun n => s n / r (j n)) atTop atTop) ∧
      (∀ n, MeasurableSet (Q n) ∧ aff n '' Q n = Y n ∧
        ENNReal.ofReal ε < (m (j n) : Measure E4) (Y n)) ∧
      D ⊆ H ∧ IsCompact Kwin ∧ H ⊆ interior Kwin ∧
      (∀ n, (clip n : Measure E4) = Measure.map (f n) ((m (j n) : Measure E4).restrict (Y n))) ∧
      (∀ n, (pad n : Measure E4) = (Measure.map (f n) (m (j n) : Measure E4)).restrict Kwin) ∧
      (∀ n, (clip n : Measure E4) = (pad n : Measure E4).restrict (Q n)) ∧
      Tendsto (clip ∘ stage) atTop (𝓝 Lclip) ∧ Tendsto (pad ∘ stage) atTop (𝓝 Lpad) ∧
      (Lclip : Measure E4) Dᶜ = 0 ∧ ENNReal.ofReal ε ≤ (Lclip : Measure E4) D ∧
      (Lclip : Measure E4) ≤ (Lpad : Measure E4) ∧
      (Lpad : Measure E4) Kwinᶜ = 0 ∧ (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
      (∀ φ : BoundedContinuousFunction E4 ℝ,
        Tendsto (fun n => ∫ y in Q (stage n), φ y * signed (stage n) y)
          atTop (𝓝 (∫ y, φ y ∂(Lclip : Measure E4)))) ∧
      (∀ᶠ n in atTop, aff (stage n) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad (stage n) : Measure E4) B =
            ENNReal.ofReal (∫ x in aff (stage n) '' B, raw (j (stage n)) x)) ∧
      (∀ δ eGeom : ℝ, 0 < δ → 0 < eGeom →
        ∃ (T old : Finset E4) (rAtom oldRadius : E4 → ℝ),
          let Cpt := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
          (∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (Lpad : Measure E4) {x}) ∧
          (∀ x ∈ T, 0 < rAtom x ∧ rAtom x < eGeom ∧
            Metric.closedBall x (rAtom x) ⊆ interior Kwin) ∧
          (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
            Disjoint (Metric.closedBall x (rAtom x)) (Metric.closedBall y (rAtom y))) ∧
          (∀ x ∈ T, (Lpad : Measure E4) (H ∩ Metric.ball x (rAtom x)) ≤
            (Lpad : Measure E4) {x} + ENNReal.ofReal eGeom) ∧
          IsCompact Cpt ∧
          (∀ x ∈ H, x ∉ T → ∃ t > 0,
            Metric.closedBall x t ⊆ interior Kwin ∧
            (Lpad : Measure E4) (Metric.closedBall x t) < ENNReal.ofReal δ ∧
            ∀ᶠ n in atTop, (pad (stage n) : Measure E4) (Metric.closedBall x t) < ENNReal.ofReal δ) ∧
          BufferedOriginalResidualCover Cpt Kwin old oldRadius (Lpad : Measure E4)
            (fun n => (pad (stage n) : Measure E4)) (fun n => (m (j (stage n)) : Measure E4))
            (c ∘ sel ∘ stage) (s ∘ stage) δ eGeom) ∧
       let δ : ℝ := εg ^ 2 / 2
       ∃ (T : Finset E4) (rAtom : E4 → ℝ),
         (∀ p, p ∈ T ↔ p ∈ H ∧ ENNReal.ofReal δ ≤ (Lpad : Measure E4) {p}) ∧
         (∀ p ∈ T, 0 < rAtom p ∧ rAtom p < (1/8 : ℝ) ∧
           Metric.closedBall p (rAtom p) ⊆ interior Kwin) ∧
         ∀ p ∈ T,
           ∃ (κ : ℕ → ℕ) (tObs : ℕ → ℝ) (ι : ℕ → ℕ) (y : ℕ → E4)
             (ρchild : ℕ → ℝ) (α : ℝ),
           let parentObs := stage ∘ κ
           let parentAt := parentObs ∘ ι
           let physicalRow := j ∘ parentAt
           let parentChild := fun n (x : E4) => y n + (8 * ρchild n) • x
           let childCenter := fun n => aff (parentAt n) (y n)
           let childScale := fun n => s (parentAt n) * (8 * ρchild n)
           let childChart := fun n (x : E4) => childCenter n + childScale n • x
           let childDensity := fun n x => (childScale n)^4 * raw (physicalRow n) (childChart n x)
           let Pinner := Metric.closedBall (0 : E4) (1/8)
           StrictMono κ ∧ StrictMono ι ∧ StrictMono physicalRow ∧
           Tendsto tObs atTop (𝓝 0) ∧
           (∀ n,
             let B := Metric.closedBall p (tObs n)
             0 < tObs n ∧ B ⊆ interior Kwin ∧ aff (parentObs n) '' B ⊆ U ∧
             (pad (parentObs n) : Measure E4) B =
               ENNReal.ofReal (∫ x in aff (parentObs n) '' B, raw (j (parentObs n)) x) ∧
             ENNReal.ofReal (δ / 2) ≤ (pad (parentObs n) : Measure E4) B) ∧
           0 < α ∧ Tendsto y atTop (𝓝 p) ∧ Tendsto ρchild atTop (𝓝 0) ∧
           Tendsto childCenter atTop (𝓝 x₀) ∧ Tendsto childScale atTop (𝓝 0) ∧
           (∀ n, 0 < ρchild n ∧ 0 < childScale n ∧
             childScale n / s (parentAt n) = 8 * ρchild n ∧
             childChart n = aff (parentAt n) ∘ parentChild n) ∧
           Tendsto (pad ∘ parentAt) atTop (𝓝 Lpad) ∧
           (∀ n, parentChild n '' Metric.closedBall (0 : E4) 1 ⊆ interior Kwin ∧
             childChart n '' Metric.closedBall (0 : E4) 1 ⊆ U ∧
             childChart n '' Pinner = Metric.closedBall (childCenter n) (s (parentAt n) * ρchild n) ∧
             IntegrableOn (childDensity n) (Metric.closedBall (0 : E4) 1) (volume : Measure E4) ∧
             (∫ x in Pinner, childDensity n x) = α ∧
             (∫ x in childChart n '' Pinner, raw (physicalRow n) x) = α ∧
             (∫ x in Metric.ball (0 : E4) 1, childDensity n x) < δ) ∧
           ∀ (Cpt : Set E4), IsCompact Cpt →
             ∀ᶠ n in atTop, ∀ z ∈ Cpt, ∀ t : ℝ, 0 ≤ t → t ≤ 1/8 →
               let B := Metric.closedBall z t
               parentChild n '' B ⊆ interior Kwin ∧ childChart n '' B ⊆ U ∧
               (∫ x in B, childDensity n x) =
                 (∫ x in childChart n '' B, raw (physicalRow n) x) ∧
               (∫ x in childChart n '' B, raw (physicalRow n) x) ≤ α

set_option maxHeartbeats 6000000 in
theorem the_same_original_retained_physical_threshold_atom_has_its_actual_shrinking_good_child_plateau :
    ExpectedB2890OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau := by
  intro x₀ K₀ O U θ g A J Mforce E source m μ η center r ρ raw cutoff
    hK hU hx₀ hUO hOK hθ hθK hθU hgM hg hG hWeak hA hM hForce hE hBudget hCenter hAnn hAtom εg hεg
  obtain ⟨offset,σ,K,sel,k,τ,nextStage,ε,clip,pad,Lclip,Lpad,
    hσ,hSel,hτ,hNext,hAnti,hR,hRad,hGrid,hKBound,hMoved,hε,hIdx,hSR,hSZero,hRegime,
    hEach,hDH,hKwin,hHKwin,hClipMap,hPadMap,hClipPad,hClipWeak,hPadWeak,hClipSupp,hClipMass,
    hDom,hPadSupp,hPadMass,hSigned,hRead,hCover⟩ :=
    OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus.the_same_original_positive_weak_defect_has_its_full_physical_log_annulus
      x₀ K₀ O U θ g A J Mforce E source m μ η center r ρ
      hK hU hx₀ hUO hOK hθ hθK hθU hgM hg hG hWeak hA hM hForce hE hBudget hCenter hAnn hAtom
  refine ⟨offset,σ,K,sel,k,τ,nextStage,ε,clip,pad,Lclip,Lpad,
    hσ,hSel,hτ,hNext,hAnti,hR,hRad,hGrid,hKBound,hMoved,hε,hIdx,hSR,hSZero,hRegime,
    hEach,hDH,hKwin,hHKwin,hClipMap,hPadMap,hClipPad,hClipWeak,hPadWeak,hClipSupp,hClipMass,
    hDom,hPadSupp,hPadMass,hSigned,hRead,hCover,?_⟩
  let δ : ℝ := εg^2 / 2
  have hδ : 0 < δ := half_pos (pow_pos hεg 2)
  obtain ⟨T,old,rAtom,oldRadius,hT,hAtomRadius,_hDifferent,_hNear,_hCompact,_hOuter,_hBuffered⟩ :=
    hCover δ (1/8 : ℝ) hδ (by norm_num)
  refine ⟨T,rAtom,hT,hAtomRadius,?_⟩
  intro p hp
  let stage := τ ∘ nextStage
  let row := σ ∘ sel
  let j := row ∘ stage
  let Y := center ∘ j
  let S := fun n => Real.exp (Real.log (r (row (stage n))) + (k (stage n) : ℝ))
  let Kwin : Set E4 := Metric.closedBall 0 (2 * Real.exp 1) \ Metric.ball 0 ((Real.exp 1)⁻¹ / 2)
  let physical := fun n => (m (j n) : Measure E4)
  have hj : StrictMono j := (hσ.comp hSel).comp (hτ.comp hNext)
  have hY : Tendsto Y atTop (𝓝 x₀) := hCenter.comp hj.tendsto_atTop
  have hS : Tendsto S atTop (𝓝 0) := hSZero.comp (hτ.comp hNext).tendsto_atTop
  have hSPos (n : ℕ) : 0 < S n := Real.exp_pos _
  have hCut (n : ℕ) :=
    OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ U θ g (A (source n)) (J (source n)) hK (hUO.trans hOK) hθ hθK hθU hg hG
      (hA (source n)) (hWeak (source n)).2.1
  have hCI (n : ℕ) : Integrable (cutoff n) (volume : Measure E4) := (hCut n).2.1
  have hCNN (n : ℕ) (x : E4) : 0 ≤ cutoff n x := (hCut n).2.2.1 x
  have hCRaw (n : ℕ) : EqOn (cutoff n) (raw n) U := (hCut n).2.2.2.2.1
  have hCap (n : ℕ) : (∫ x, cutoff n x) ≤ E := (hCut n).2.2.2.2.2.trans (hBudget n)
  have hOwnPhysical (n : ℕ) : physical n =
      (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (cutoff (j n) x)) := by
    obtain ⟨_gridK,den,hDensity,_hTail⟩ := hGrid
    obtain ⟨_, hAE, hM⟩ := hDensity (sel (stage n))
    exact hM.trans (withDensity_congr_ae hAE)
  exact the_given_retained_native_atom_has_its_actual_shrinking_physical_child
    x₀ p Kwin U δ (rAtom p) E j Y S raw cutoff physical (pad ∘ stage) Lpad
    hKwin hδ (hAtomRadius p hp).1 (hAtomRadius p hp).2.2 hE hj hY hS hSPos
    ((hT p).mp hp).2 hPadWeak hCI hCNN hCap hCRaw hOwnPhysical
    (fun n => hPadMap (stage n)) hRead


#print axioms the_same_original_retained_physical_threshold_atom_has_its_actual_shrinking_good_child_plateau

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau.the_same_original_retained_physical_threshold_atom_has_its_actual_shrinking_good_child_plateau
  let helper := `KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau.the_given_retained_native_atom_has_its_actual_shrinking_physical_child
  let duties : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus,
      "the_same_original_positive_weak_defect_has_its_full_physical_log_annulus", 37),
    (`KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau,
      "the_actual_native_curvature_cutoff_keeps_its_own_energy", 15),
    (`KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau, "the_given_retained_native_atom_has_its_actual_shrinking_physical_child", 33),
    (`KnotHolonomy.ProofExecution20261113.B2890NativeAtomBufferedCofinalLower,
      "the_same_retained_atom_selects_its_positive_buffered_cofinal_balls", 13),
    (`KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead,
      "the_same_native_restricted_cutoff_has_its_exact_padded_density", 12),
    (`KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall,
      "the_same_actual_positive_plateau_fits_its_actual_inner_good_ball", 22),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow,
      "the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass", 19),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow,
      "the_actual_affine_images_enter_the_same_physical_neighborhood", 12),
    (`KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead,
      "the_same_child_affine_map_is_its_exact_nested_map", 4),
    (`KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead,
      "the_native_positive_affine_image_is_measurable", 5),
    (`KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau,
      "affine_image_closedBall", 5)]
  let seen ← IO.mkRef (#[root] : Array Name)
  let work ← IO.mkRef (#[root] : Array Name)
  let hits ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 2000 do
    let todo ← work.get
    if todo.isEmpty then break
    let n := todo.back!
    work.set todo.pop
    let some d := env.find? n | throwError "B2890_WHOLE_ROOT_MISSING {n}"
    let some v := d.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := v.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          work.modify (·.push f)
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            hits.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← work.get).isEmpty do throwError "B2890_WHOLE_REACH_MAX"
  for (home,leaf,argc) in duties do
    let rows := (← hits.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let n := rows.foldl (fun m z => max m z.2.2) 0
    let full := rows.filter (fun z => z.2.2 == n)
    unless n == argc && full.all (fun z =>
      if z.1 == helper then z.2.1 == root
      else (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2890_WHOLE_ACTUAL_CALL {leaf} expected={argc} actual={n} {full.toList}"
    logInfo m!"B2890_WHOLE_ACTUAL {leaf} argv={n} home={home} proof={full.toList}"
  for n in #[root,helper] do
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "B2890_WHOLE_NONSTANDARD_AXIOMS {n} {ax}"
  logInfo m!"B2890_WHOLE_STD3 {root} {helper}"

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalThresholdAtomHasItsActualShrinkingGoodChildPlateau
