import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedChargeIsOnTheClassifiedTwoEndLattice
import KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualCorrectedChargeIsOnTheClassifiedTwoEndLattice
open OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
open OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualTraceSampleSuppliesEverySignedBandTest

universe u

/-- A physical tail test and its time counterpart use the same closed ray.
In particular this step requires no assertion about physical level sets
having zero mass. -/
private theorem read_closed_tail {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (h A : P → ℝ) (D : Bool → ℝ → ℝ)
    (hh : Measurable h) (hA : Integrable A μ)
    (hpush : ∀ g : ℝ → ℝ, (∀ t ≤ 1, g t = 0) →
      Integrable (fun p => g (h p) * A p) μ →
      (∀ e, Integrable (fun t => g t * D e t) volume) ∧
      (∫ p, g (h p) * A p ∂μ) = ∫ t, g t * (D false t + D true t))
    (a : ℝ) (ha : 1 < a) :
    IntegrableOn (fun t => D false t + D true t) (Ici a) volume ∧
    (∫ p in {p | a ≤ h p}, A p ∂μ) =
      ∫ t in Ici a, D false t + D true t := by
  let g := (Ici a).indicator (fun _ => (1 : ℝ))
  have hg (t : ℝ) (ht : t ≤ 1) : g t = 0 :=
    indicator_of_notMem (show t ∉ Ici a from not_le.mpr (ht.trans_lt ha)) _
  have hpre : (fun p => g (h p) * A p) = (h ⁻¹' Ici a).indicator A := by
    funext p
    by_cases hp : h p ∈ Ici a
    · rw [indicator_of_mem (show p ∈ h ⁻¹' Ici a from hp)]
      unfold g
      rw [indicator_of_mem hp, one_mul]
    · rw [indicator_of_notMem (show p ∉ h ⁻¹' Ici a from hp)]
      unfold g
      rw [indicator_of_notMem hp, zero_mul]
  have htest : Integrable (fun p => g (h p) * A p) μ := by
    rw [hpre]
    exact hA.indicator (measurableSet_Ici.preimage hh)
  obtain ⟨hi, he⟩ := hpush g hg htest
  have hind (b : ℝ → ℝ) : (fun t => g t * b t) = (Ici a).indicator b := by
    funext t
    by_cases ht : t ∈ Ici a
    · simp [g, ht]
    · simp [g, ht]
  have hside (e : Bool) : IntegrableOn (D e) (Ici a) volume := by
    apply (integrable_indicator_iff measurableSet_Ici).mp
    rw [← hind (D e)]
    exact hi e
  refine ⟨(hside false).add (hside true), ?_⟩
  rw [hpre, integral_indicator (measurableSet_Ici.preimage hh),
    hind (fun t => D false t + D true t), integral_indicator measurableSet_Ici] at he
  exact he

/-- The endpoint switch only takes place on the real time line. -/
private theorem subtract_closed_tails (D T : ℝ → ℝ)
    (hT : ∀ a : ℝ, 1 < a →
      IntegrableOn D (Ici a) volume ∧ T a = ∫ s in Ici a, D s)
    (r : ℝ) (hr : 3 ≤ r) :
    (∫ s in Ioc r (r + 1), D s) = T r - T (r + 1) := by
  have h1 : 1 < r := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hr
  have hr' : r < r + 1 := lt_add_one r
  obtain ⟨hi, he⟩ := hT r h1
  have hnext := (hT (r + 1) (h1.trans hr')).2
  have hsub : Ici (r + 1) ⊆ Ici r := fun _ ht => hr'.le.trans ht
  have hdiff : Ici r \ Ici (r + 1) = Ico r (r + 1) := by
    ext t
    change (r ≤ t ∧ ¬ r + 1 ≤ t) ↔ (r ≤ t ∧ t < r + 1)
    rw [not_le]
  calc
    _ = ∫ s in Ico r (r + 1), D s := (setIntegral_congr_set Ico_ae_eq_Ioc).symm
    _ = _ := by rw [← hdiff, setIntegral_sdiff measurableSet_Ici hi hsub, he, hnext]

/-- Transport integrability first to the geometric cylinder, then to the
real time product. The inverse law is only used on the cylinder. -/
private theorem integrable_in_given_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (A : NativeP S → ℝ) :
    letI : MeasurableSpace (NativeP S) := borel _
    Integrable A S.measure →
    Integrable (fun p => A (c (endTimeCylinder K e p)).val)
      (uncutRealTimeProduct K ν e) := by
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hi
  obtain ⟨_, ht, hj, htime, hphys⟩ := hc
  let j := fun x : NativeEndCylinder K e => (c x).val
  let g := fun p => A (c (endTimeCylinder K e p)).val
  have hgeom : Integrable (A ∘ j) (nativeEndCylinderVolume K ν e) := by
    apply hj.integrable_map_iff.mp
    rw [hphys]
    exact hi.integrableOn
  have heq (x : NativeEndCylinder K e) :
      (A ∘ j) x = (g ∘ endTimeProduct K e) x := by
    change A (c x).val = A (c (endTimeCylinder K e (endTimeProduct K e x))).val
    rw [endTimeCylinder_endTimeProduct]
  rw [← htime]
  exact ht.integrable_map_iff.mpr (hgeom.congr (Eventually.of_forall heq))

/-- Identify both end charts before applying the physical height formula.
The two subtype projections are fixed by the actual end point. -/
private theorem bands_in_given_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ∀ e, ActualUncutEndRead S e (c e)) (A : NativeP S → ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    Integrable A S.measure →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    let T := fun r : ℝ => ∫ p in {p | r ≤ h p}, A p ∂S.measure
    let D := fun e (s : ℝ) =>
      ∫ y, A (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
    ∀ r : ℝ, 3 ≤ r →
      (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hi h T D
  obtain ⟨c₀, hc₀, _, _, hpush⟩ :=
    the_original_physical_height_tests_disintegrate_on_the_two_actual_uncut_ends S hG
  have heq : c₀ = c := by
    funext e
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact ((hc₀ e).1 x).trans ((hc e).1 x).symm
  subst c₀
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  have hcont : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  exact subtract_closed_tails (fun s => D false s + D true s) T
    (read_closed_tail S.measure h A D hcont.measurable hi (hpush A))

/-- Retain the joint charge assertion with each of the two local slice
witnesses. They can subsequently be selected separately at any common
time without losing the quantifier over the pair of spatial rows. -/
theorem one_actual_trace_sample_supplies_every_signed_band_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := K) e
            let μ := endBaseVolume K ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
        ∀ (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∀ n : ℕ,
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let T := fun t : ℝ => ∫ q in {q | t ≤ h q},
              ‖readOriginalFullCurvature S (F n) q‖^2 / (2 : ℝ) ∂S.measure
            let Q := fun t : ℝ => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (F n) q ∂S.measure)
            let f := fun e (p : ℝ × EndBase K e) =>
              ‖readOriginalFullCurvature S (F n) (c e (endTimeCylinder K e p)).val‖^2 / (2 : ℝ)
            let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂endBaseVolume K ν e
            ∃ R : ∀ e, ℝ → Lp Triples 2 (endBaseVolume K ν e) → Prop,
              (∀ e, Integrable (f e) (uncutRealTimeProduct K ν e)) ∧
              (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
                ∃ U : Lp Triples 2 (endBaseVolume K ν e), R e t U ∧
                  ∀ᵐ y ∂endBaseVolume K ν e, ‖U y‖^2 ≤ f e (t,y)) ∧
              (∀ r : ℝ, 3 ≤ r →
                (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1)) ∧
              ∀ t : ℝ, 2 < t →
                ∀ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                  (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
                  ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
                    ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                      ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc «Π₀» V path γ ε C M L B
    hC hM phase hLattice Ω b x a y F W htrace n h T Q f D
  obtain ⟨A, R₁, _, _, hProto, _, hSlices, _, _, _, _⟩ := htrace.2 n
  let energy := fun q => ‖readOriginalFullCurvature S (F n) q‖^2 / (2 : ℝ)
  have hEnergy : Integrable energy S.measure :=
    (the_same_original_weak_curvature_has_its_signed_energy_on_every_region
      S hν hG hNormal hFlat hFrames (actualCoreOf S (a n)) (F n) hProto.2.2).1
  have hi (e : Bool) : Integrable (f e) (uncutRealTimeProduct K ν e) :=
    integrable_in_given_coordinates S e (c e) (hc e) energy hEnergy
  have hBands : ∀ r : ℝ, 3 ≤ r →
      (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) :=
    bands_in_given_coordinates S hG c hc energy hEnergy
  let Row := fun (e : Bool) (t : ℝ) (ht : 1 < t)
      (U : Lp Triples 2 (endBaseVolume K ν e)) =>
    ∃ G, sliceAnalyticInputs (V e) (path e t)
      (R₁.connection e ⟨t, zero_lt_one.trans ht⟩ ht)
      (ε e) (C e) (M e) (L e) (B e) U G
  let Joint := fun t : ℝ =>
    ∀ ht : 2 < t, ∀ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
      (∀ e, Row e t (lt_trans (by norm_num : (1 : ℝ) < 2) ht) (U e)) →
      (∀ e, ‖U e‖ < ε e) →
      ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
        ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
          ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))
  have hJoint : ∀ᵐ t : ℝ, Joint t :=
    the_actual_corrected_charge_is_on_the_classified_two_end_lattice
      S hν hG hMeasured hNormal hFlat hFrames c hc (a n) A (F n) hProto R₁
      «Π₀» V path ε C M L B hC hM phase hLattice
  have hGood : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), Joint t :=
    ae_restrict_of_ae hJoint
  let R := fun (e : Bool) (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
    Joint t ∧ ∃ ht : 1 < t, Row e t ht U
  refine ⟨R, hi, ?_, hBands, ?_⟩
  · intro e
    filter_upwards [hGood, hSlices e (c e) (hc e)] with t hJ hSlice
    intro ht
    obtain ⟨U, G, hUG, hRead⟩ := hSlice ht
    refine ⟨U, ⟨hJ, ht, G, hUG⟩, ?_⟩
    filter_upwards [hRead] with y₀ hy
    obtain ⟨v, hv⟩ := hy.2
    exact (le_add_of_nonneg_right (sq_nonneg ‖v‖)).trans_eq hv.symm
  · intro t ht U hR hSmall
    refine (hR false).1 ht U ?_ hSmall
    intro e
    obtain ⟨_, hRow⟩ := (hR e).2
    exact hRow

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
        (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
        ∀ phase : ℝ,
        (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
          (Γ : Bool → ℝ),
          (∀ e : Bool,
            let k := ASDGeometry.endKnot (K := K) e
            let μ := endBaseVolume K ν e
            let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
            let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
            MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
            Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
            ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
        ∀ (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∀ n : ℕ,
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let T := fun t : ℝ => ∫ q in {q | t ≤ h q},
              ‖readOriginalFullCurvature S (F n) q‖^2 / (2 : ℝ) ∂S.measure
            let Q := fun t : ℝ => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (F n) q ∂S.measure)
            let f := fun e (p : ℝ × EndBase K e) =>
              ‖readOriginalFullCurvature S (F n) (c e (endTimeCylinder K e p)).val‖^2 / (2 : ℝ)
            let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂endBaseVolume K ν e
            ∃ R : ∀ e, ℝ → Lp Triples 2 (endBaseVolume K ν e) → Prop,
              (∀ e, Integrable (f e) (uncutRealTimeProduct K ν e)) ∧
              (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
                ∃ U : Lp Triples 2 (endBaseVolume K ν e), R e t U ∧
                  ∀ᵐ y ∂endBaseVolume K ν e, ‖U y‖^2 ≤ f e (t,y)) ∧
              (∀ r : ℝ, 3 ≤ r →
                (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1)) ∧
              ∀ t : ℝ, 2 < t →
                ∀ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                  (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
                  ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8/3 * C e * ‖U e‖^2) ∧
                    ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false = 2 * Real.pi ^ 2 *
                      ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) := one_actual_trace_sample_supplies_every_signed_band_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualTraceSampleSuppliesEverySignedBandTest
