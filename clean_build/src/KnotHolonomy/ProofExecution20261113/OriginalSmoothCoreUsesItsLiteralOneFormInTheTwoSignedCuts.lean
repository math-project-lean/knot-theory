import KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
open KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts

universe u

theorem every_actual_core_reads_its_own_literal_one_form_in_the_two_signed_end_cuts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ (a : ActualCore S) (H : ASDClosedGraph.TwoForm S.bundle),
        sameNativeWeakCurvature S (actualCoreOf S a) H →
        let u := a.val.val
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalWeakNativeMetricTripleRead S u 0 H 0 (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q
        let R := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
        originalPairOneRealization S (actualCoreOf S a) u ∧
        Integrable κ S.measure ∧
        ∀ᵐ t : ℝ, 2 < t → Q t = R t := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hν hG hM hN hFlat hFrames h c hc
  obtain ⟨c₀,hc₀,htime,_,_,hflux,_⟩ :=
    one_actual_pair_of_end_coordinates_reads_the_relative_flux_and_both_small_energy_slices
      S hν hG
  obtain ⟨x₀,F₀,_,hreal₀,href,hw₀,hFin,hInt₀,hzero,htail,hreal⟩ :=
    the_original_reference_is_the_actual_zero_read_and_has_zero_charge_on_every_end_tail
      S hν hG hN hFlat hFrames
  have heqC : c₀ = c := by
    funext e
    apply Homeomorph.ext
    intro z
    exact Subtype.ext (Subtype.ext (((hc₀ e).1 z).trans ((hc e).1 z).symm))
  subst c₀
  intro pt slice a H hH u κ Q J R
  have hu : originalPairOneRealization S (actualCoreOf S a) u :=
    same_original_core_has_its_literal_unweighted_physical_realization S 1 (S.order-1)
      a (actualCoreOf S a) rfl
  have hInt : Integrable κ S.measure :=
    (hreal (actualCoreOf S a) H hH).elim fun _ hpair => hpair.2
  let κ₀ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F₀
  let D := fun q => κ q - κ₀ q
  let U := fun q : NativeP S => originalWeakSameNativeTubeDensity S u 0 H F₀ h q - h q * D q
  have hrel : ∀ᵐ t : ℝ, 2 < t →
      (∫ q in {q | t ≤ h q}, D q ∂S.measure) = -(slice U false t + slice U true t) :=
    (hflux (actualCoreOf S a) x₀ F₀ H F₀ (fun p => (hM.1 p).2.2.2) href hFin hH hw₀
      u 0 hu hreal₀ hInt hInt₀).2
  have hUJ (q : NativeP S) (hq : 1 < h q) : U q = J q := by
    have hf := (hzero q hq).1
    have htr (i j k : Fin 4) :
        originalWeakNativeMetricTripleRead S u 0 H F₀ i j k q =
          originalWeakNativeMetricTripleRead S u 0 H 0 i j k q := by
      simp only [originalWeakNativeMetricTripleRead, originalWeakNativeRankTransgression,
        hf, Pi.zero_apply]
    simp only [U, D, κ, κ₀, originalWeakSameNativeTubeDensity, add_sub_cancel_left, htr, J]
  have hQR : ∀ᵐ t : ℝ, 2 < t → Q t = R t := by
    filter_upwards [hrel] with t ht
    intro ht₂
    have ht₁ : 1 < t := lt_trans (by norm_num) ht₂
    have hslice (e : Bool) : slice U e t = slice J e t := by
      have he : (fun y => U (pt e t y)) = fun y => J (pt e t y) := by
        funext y
        apply hUJ
        exact lt_of_lt_of_eq ht₁ (htime e t y ht₁).symm
      change (∫ y, U (pt e t y) ∂endBaseVolume Knot ν e) =
        ∫ y, J (pt e t y) ∂endBaseVolume Knot ν e
      rw [he]
    have heq : (∫ q in {q | t ≤ h q}, κ q ∂S.measure) = -(slice J false t + slice J true t) := by
      have hd := ht ht₂
      unfold D at hd
      rw [integral_sub hInt.integrableOn hInt₀.integrableOn, htail t ht₁, sub_zero,
        hslice false, hslice true] at hd
      exact hd
    change 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure) =
      -(4 * Real.pi^2) * (slice J false t + slice J true t)
    rw [heq,mul_neg,neg_mul]
  exact ⟨hu,hInt,hQR⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts
