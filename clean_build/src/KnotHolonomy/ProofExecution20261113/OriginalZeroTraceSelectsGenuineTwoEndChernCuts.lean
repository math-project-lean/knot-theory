import KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts
import KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail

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
open KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
open KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts
open KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroTraceSelectsGenuineTwoEndChernCuts

universe u

theorem the_same_actual_closed_zero_trace_reads_both_true_small_slices_and_their_signed_current :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∃ c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      (∀ e t y, 1 < t → h (pt e t y) = t) ∧
      (∀ A : NativeP S → Prop, (∀ᵐ p ∂S.measure, A p) →
        ∀ᵐ t : ℝ, 1 < t → ∀ e, ∀ᵐ y ∂endBaseVolume Knot ν e, A (pt e t y)) ∧
      ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
        ∃ u : ASDAdjoint.CovariantTensor S.bundle 1, originalPairOneRealization S x u ∧
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let A := fun q => ‖readOriginalFullCurvature S H q‖^2 / (2 : ℝ)
        let T := fun t : ℝ => ∫ q in {q | t ≤ h q}, A q ∂S.measure
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalWeakNativeMetricTripleRead S u 0 H 0 (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q
        let R := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
        let E := slice A
        Integrable A S.measure ∧ Integrable κ S.measure ∧ Antitone T ∧
        (∀ᵐ t : ℝ, 2 < t → Q t = R t) ∧
        (∀ f : PhysicalBodyRead S,
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) →
          ∀ t : ℝ, 1 < t →
            0 ≤ T t ∧ (1 - γ^2) * T t ≤ Q t ∧ Q t ≤ T t ∧ T t ≤ ‖f‖^2 / 2) ∧
        ∀ (G : ℝ → Prop), (∀ᵐ t : ℝ, 2 < t → G t) →
          ∀ r θ : ℝ, 2 ≤ r → 0 < θ → T r - T (r+1) ≤ θ →
          ∃ t ∈ Ioo r (r+1), G t ∧ Q t = R t ∧
            (∀ e, 0 ≤ E e t ∧ E e t ≤ 2 * θ) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hν hG hM hN hFlat hFrames h
  obtain ⟨c,hc,htime,hae,_,hflux,hsmall⟩ :=
    one_actual_pair_of_end_coordinates_reads_the_relative_flux_and_both_small_energy_slices
      S hν hG
  obtain ⟨x₀,F₀,_,hreal₀,href,hw₀,hFin,hInt₀,hzero,htail,hreal⟩ :=
    the_original_reference_is_the_actual_zero_read_and_has_zero_charge_on_every_end_tail
      S hν hG hN hFlat hFrames
  refine ⟨c,hc,?_⟩
  intro pt slice
  refine ⟨htime,hae,?_⟩
  intro Z value further D₀ Ω htable «Π₀» V path γ ε C M L B hsel
    b x a y F W htrace H hH
  obtain ⟨u,hu,hInt⟩ := hreal x H hH
  refine ⟨u,hu,?_⟩
  intro κ A T Q J R E
  obtain ⟨hA,_,hbound⟩ :=
    the_actual_closed_zero_trace_loses_no_interior_error_on_any_true_end_tail
      S hν hG hN hFlat hFrames Z value further D₀ Ω htable «Π₀» V path γ ε C M L B hsel
      b x a y F W htrace H hH
  have hA0 (q : NativeP S) : 0 ≤ A q := by
    exact div_nonneg (sq_nonneg _) (by norm_num)
  obtain ⟨hanti,hselect⟩ := hsmall A hA hA0
  let κ₀ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F₀
  let D := fun q => κ q - κ₀ q
  let U := fun q : NativeP S => originalWeakSameNativeTubeDensity S u 0 H F₀ h q - h q * D q
  have hrel : ∀ᵐ t : ℝ, 2 < t →
      (∫ q in {q | t ≤ h q}, D q ∂S.measure) = -(slice U false t + slice U true t) :=
    (hflux x x₀ F₀ H F₀ (fun p => (hM.1 p).2.2.2) href hFin hH hw₀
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
  refine ⟨hA,hInt,hanti,hQR,hbound,?_⟩
  intro G hGood r θ hr hθ hdrop
  have hboth : ∀ᵐ t : ℝ, 2 < t → G t ∧ Q t = R t := by
    filter_upwards [hGood,hQR] with t hg he
    exact fun ht => ⟨hg ht,he ht⟩
  obtain ⟨t,ht,⟨hg,he⟩,_,hbothE,_⟩ :=
    (hselect r hr).2.2 (fun s => G s ∧ Q s = R s) θ hθ hboth hdrop
  refine ⟨t,ht,hg,he,fun e => ⟨?_,hbothE e⟩⟩
  exact integral_nonneg fun y => hA0 (pt e t y)

end KnotHolonomy.ProofExecution20261113.OriginalZeroTraceSelectsGenuineTwoEndChernCuts
