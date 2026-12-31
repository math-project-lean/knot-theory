import KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
import KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand

noncomputable section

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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

open OriginalVanishingEndPathKillsTheActualLiftAboveThree

open OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
open OriginalTheSameHeightTailBoundsEveryUncutTimeBand

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualUnperturbedSolutionIsAntiSelfDualOnBothUncutTails

universe u

section Transport
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The point witnessing membership also supplies the puncture exclusion
required by the perturbation contract. -/
private theorem region_active
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (q : NativeP S) (hq : q ∈ nativeEndRegion S.completion e) :
    ActiveEnd S q := by
  obtain ⟨z, ht, hp⟩ := hq
  have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) :=
    fun h => q.property (hp ▸ h)
  exact ⟨e, z, ht, hz, Subtype.ext hp.symm⟩

/-- Both embeddings are essential here. The predicate need not itself
describe a Borel set, since a weak representative may change on a null set. -/
private theorem transfer
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (p : NativeP S → Prop) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂uncutRealTimeProduct K ν e, p (c (endTimeCylinder K e z)).val := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro hp
  obtain ⟨_, ht, hj, hT, hJ⟩ := hc
  have hregion : ∀ᵐ q ∂S.measure.restrict (nativeEndRegion S.completion e), p q :=
    ae_restrict_of_ae hp
  rw [← hJ] at hregion
  have hjp := hj.ae_map_iff.mp hregion
  rw [← hT]
  apply ht.ae_map_iff.mpr
  filter_upwards [hjp] with z hz
  rw [endTimeCylinder_endTimeProduct]
  exact hz

/-- The same time comparison applies to the equation row of every sample
and to the equation satisfied by the weak curvature. -/
private theorem transfer_above_three
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (height : ∀ t : ℝ, 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c (endTimeCylinder K e (t,y))).val.val = t)
    (p : NativeP S → Prop) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val → p q) →
    ∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 → p (c (endTimeCylinder K e z)).val := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro hp
  have h := transfer S e c hc
    (fun q => ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val → p q) hp
  filter_upwards [h] with z hz h3
  apply hz (region_active S e _ (c (endTimeCylinder K e z)).property)
  have ht : 1 < z.1 := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) h3
  have heq : actualCompletedHeight disk (c (endTimeCylinder K e z)).val.val = z.1 :=
    height z.1 ht z.2
  exact h3.trans heq.ge

/-- On the entire cylinder the pulled-back nonnegative mass has exactly
the value on the original end. This holds even for nonintegrable data. -/
private theorem mass_on_end
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (d : NativeP S → ℝ≥0∞) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∫⁻ z, d (c (endTimeCylinder K e z)).val ∂uncutRealTimeProduct K ν e) =
      ∫⁻ q in nativeEndRegion S.completion e, d q ∂S.measure := by
  letI : MeasurableSpace (NativeP S) := borel _
  obtain ⟨_, ht, hj, hT, hJ⟩ := hc
  let g := fun z => d (c (endTimeCylinder K e z)).val
  change (∫⁻ z, g z ∂uncutRealTimeProduct K ν e) =
    ∫⁻ q, d q ∂(S.measure.restrict (nativeEndRegion S.completion e))
  rw [← hT, ← hJ, ht.lintegral_map g, hj.lintegral_map d]
  apply lintegral_congr
  intro z
  dsimp only [g]
  rw [endTimeCylinder_endTimeProduct]

end Transport

section Slices
variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]

/-- Restricting a product to the time band leaves the spatial factor intact. -/
private theorem band_measure
    (r l : ℝ) (hr : 3 ≤ r) :
    let m := ((volume : Measure ℝ).restrict (Ioi 1)).prod μ
    let b := ((volume : Measure ℝ).restrict (Ioc r (r+l))).prod μ
    b = m.restrict (Ioc r (r+l) ×ˢ univ) ∧ b ≤ m ∧
      ∀ᵐ z ∂b, 3 ≤ z.1 := by
  intro m b
  have hsub : Ioc r (r+l) ⊆ Ioi (1 : ℝ) := by
    intro t ht
    exact lt_trans (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hr) ht.1
  have hmeasure : b = m.restrict (Ioc r (r+l) ×ˢ univ) := by
    dsimp only [b, m]
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset hsub]
  refine ⟨hmeasure, hmeasure.le.trans Measure.restrict_le_self, ?_⟩
  rw [hmeasure]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  exact hr.trans hz.1.1.le

private theorem zero_moments
    {A : Type*} [MeasurableSpace A] (m : Measure A)
    (f : A → ActualReadVector) (hf : ∀ᵐ z ∂m, f z = 0) :
    Integrable f m ∧ (∫ z, f z ∂m) = 0 ∧
    Integrable (fun z => ‖f z‖ ^ 2) m ∧
    (∫ z, ‖f z‖ ^ 2 ∂m) = 0 ∧
    (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ 2 ∂m) = 0 := by
  have hv : f =ᵐ[m] fun _ => 0 := hf
  have hr : (fun z => ‖f z‖ ^ 2) =ᵐ[m] fun _ => (0 : ℝ) := by
    filter_upwards [hf] with z hz
    simp [hz]
  have he : (fun z => (ENNReal.ofReal ‖f z‖) ^ 2) =ᵐ[m] fun _ => 0 := by
    filter_upwards [hf] with z hz
    simp [hz]
  refine ⟨(integrable_zero _ _ m).congr hv.symm, ?_,
    (integrable_zero _ _ m).congr hr.symm, ?_, ?_⟩
  · rw [integral_congr_ae hv, integral_zero]
  · rw [integral_congr_ae hr, integral_zero]
  · rw [lintegral_congr_ae he, lintegral_zero]

/-- Establish vanishing in product measure before taking sections. This
avoids any need to assume the chosen representative Borel measurable. -/
private theorem band_zero
    (f : ℝ × Y → ActualReadVector)
    (hf : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioi 1)).prod μ), 3 ≤ z.1 → f z = 0)
    (r l : ℝ) (hr : 3 ≤ r) :
    let m := ((volume : Measure ℝ).restrict (Ioc r (r+l))).prod μ
    (∀ᵐ z ∂m, f z = 0) ∧
    Integrable f m ∧ (∫ z, f z ∂m) = 0 ∧
    Integrable (fun z => ‖f z‖ ^ 2) m ∧
    (∫ z, ‖f z‖ ^ 2 ∂m) = 0 ∧
    (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ 2 ∂m) = 0 ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc r (r+l)),
      (∀ᵐ w ∂μ, f (t,w) = 0) ∧
      Integrable (fun w => f (t,w)) μ ∧ (∫ w, f (t,w) ∂μ) = 0 ∧
      Integrable (fun w => ‖f (t,w)‖ ^ 2) μ ∧
      (∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
      (∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0) ∧
    (∫ t in Ioc r (r+l), ∫ w, f (t,w) ∂μ) = 0 ∧
    (∫ t in Ioc r (r+l), ∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
    (∫⁻ t in Ioc r (r+l), ∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0 := by
  intro m
  obtain ⟨_, hle, h3⟩ := band_measure μ r l hr
  have hz : ∀ᵐ z ∂m, f z = 0 := by
    filter_upwards [ae_mono hle hf, h3] with z h hz
    exact h hz
  obtain ⟨hi, hv, hi₂, hv₂, he⟩ := zero_moments m f hz
  have hs : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc r (r+l)),
      ∀ᵐ w ∂μ, f (t,w) = 0 :=
    Measure.ae_ae_of_ae_prod (p := fun z => f z = 0) hz
  have hrow := hs.mono fun t ht => zero_moments μ (fun w => f (t,w)) ht
  refine ⟨hz, hi, hv, hi₂, hv₂, he, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs, hrow] with t ht hrowt
    exact ⟨ht, hrowt⟩
  · have h := integral_congr_ae
      (show (fun t => ∫ w, f (t,w) ∂μ) =ᵐ[(volume : Measure ℝ).restrict (Ioc r (r+l))]
        fun _ => 0 from hrow.mono fun _ h => h.2.1)
    rw [h, integral_zero]
  · have h := integral_congr_ae
      (show (fun t => ∫ w, ‖f (t,w)‖ ^ 2 ∂μ) =ᵐ[(volume : Measure ℝ).restrict (Ioc r (r+l))]
        fun _ => 0 from hrow.mono fun _ h => h.2.2.2.1)
    rw [h, integral_zero]
  · have h := lintegral_congr_ae
      (show (fun t => ∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ)
        =ᵐ[(volume : Measure ℝ).restrict (Ioc r (r+l))]
          fun _ => 0 from hrow.mono fun _ h => h.2.2.2.2)
    rw [h, lintegral_zero]

end Slices

/-- The physical weak read vanishes on both ends. For each approximant
we retain the actual equation row and its quantitative mass bound. -/
theorem the_actual_unperturbed_solution_is_anti_self_dual_on_both_uncut_tails :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
          let pt := fun e (z : ℝ × EndBase K e) => (c e (endTimeCylinder K e z)).val
          let weak := fun e z => readOriginalFullCurvature S (plus H) (pt e z)
          let sample := fun n e z => readOriginalFullCurvature S (plus (F n)) (pt e z)
          (∀ n, ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
            (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q) ∧
          ∀ e : Bool,
          (∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 → weak e z = 0) ∧
          (∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 →
            ∀ n, (y n).val.ofLp 0 (pt e z) = sample n e z) ∧
          ∀ r l : ℝ, 3 ≤ r → 0 ≤ l →
          let μ := endBaseVolume K ν e
          let m := ((volume : Measure ℝ).restrict (Ioc r (r+l))).prod μ
          (∀ n, (∫⁻ z, (ENNReal.ofReal ‖sample n e z‖) ^ 2 ∂m) ≤
            ∫⁻ q, (ENNReal.ofReal ‖(y n).val.ofLp 0 q‖) ^ 2 ∂S.measure) ∧
          let f := weak e
          (∀ᵐ z ∂m, f z = 0) ∧
          Integrable f m ∧ (∫ z, f z ∂m) = 0 ∧
          Integrable (fun z => ‖f z‖ ^ 2) m ∧
          (∫ z, ‖f z‖ ^ 2 ∂m) = 0 ∧
          (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ 2 ∂m) = 0 ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc r (r+l)),
            (∀ᵐ w ∂μ, f (t,w) = 0) ∧
            Integrable (fun w => f (t,w)) μ ∧ (∫ w, f (t,w) ∂μ) = 0 ∧
            Integrable (fun w => ‖f (t,w)‖ ^ 2) μ ∧
            (∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
            (∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0) ∧
          (∫ t in Ioc r (r+l), ∫ w, f (t,w) ∂μ) = 0 ∧
          (∫ t in Ioc r (r+l), ∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
          (∫⁻ t in Ioc r (r+l), ∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0 := by
  intro K disk ν omega S c hc
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames X value further D Ω htable
    P V hcut hf γ ε C M L B b x a y F W path plus htrace H hH pt weak sample
  obtain ⟨hrow, hweak⟩ := zero_fixed_ends_kill_the_actual_weak_projection_above_three
    S hν hG hNormal hFlat hFrames X value further D Ω htable P V hcut hf
    γ ε C M L B b x a y F W htrace
  have height := (the_same_height_tail_bounds_every_uncut_time_band S c hc).2.2.1
  refine ⟨hrow, ?_⟩
  intro e
  letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  have hz : ∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 → weak e z = 0 :=
    transfer_above_three S e (c e) (hc e) (height e)
      (fun q => readOriginalFullCurvature S (plus H) q = 0) (hweak H hH)
  have hsample (n : ℕ) : ∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 →
      (y n).val.ofLp 0 (pt e z) = sample n e z :=
    transfer_above_three S e (c e) (hc e) (height e)
      (fun q => (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q) (hrow n)
  -- The exceptional set can be fixed before choosing the approximation
  -- index and before restricting to a moving time band.
  have hcommon : ∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 →
      ∀ n, (y n).val.ofLp 0 (pt e z) = sample n e z := by
    filter_upwards [ae_all_iff.mpr hsample] with z h ht n
    exact h n ht
  refine ⟨hz, hcommon, ?_⟩
  intro r l hr _hl μ m
  refine ⟨?_, band_zero (endBaseVolume K ν e) (weak e) hz r l hr⟩
  intro n
  let d := fun q => (ENNReal.ofReal ‖(y n).val.ofLp 0 q‖) ^ 2
  have hm : m ≤ uncutRealTimeProduct K ν e :=
    (band_measure (endBaseVolume K ν e) r l hr).2.1
  have h3 : ∀ᵐ z ∂m, 3 ≤ z.1 :=
    (band_measure (endBaseVolume K ν e) r l hr).2.2
  have heq : (fun z => (ENNReal.ofReal ‖sample n e z‖) ^ 2) =ᵐ[m]
      fun z => d (pt e z) := by
    filter_upwards [ae_mono hm hcommon, h3] with z he ht
    dsimp only [d]
    rw [he ht n]
  calc
    _ = ∫⁻ z, d (pt e z) ∂m := lintegral_congr_ae heq
    _ ≤ ∫⁻ z, d (pt e z) ∂uncutRealTimeProduct K ν e := lintegral_mono' hm le_rfl
    _ = ∫⁻ q in nativeEndRegion S.completion e, d q ∂S.measure :=
      mass_on_end S e (c e) (hc e) d
    _ ≤ ∫⁻ q, d q ∂S.measure := lintegral_mono' Measure.restrict_le_self le_rfl

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
          let pt := fun e (z : ℝ × EndBase K e) => (c e (endTimeCylinder K e z)).val
          let weak := fun e z => readOriginalFullCurvature S (plus H) (pt e z)
          let sample := fun n e z => readOriginalFullCurvature S (plus (F n)) (pt e z)
          (∀ n, ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
            (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q) ∧
          ∀ e : Bool,
          (∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 → weak e z = 0) ∧
          (∀ᵐ z ∂uncutRealTimeProduct K ν e, 3 ≤ z.1 →
            ∀ n, (y n).val.ofLp 0 (pt e z) = sample n e z) ∧
          ∀ r l : ℝ, 3 ≤ r → 0 ≤ l →
          let μ := endBaseVolume K ν e
          let m := ((volume : Measure ℝ).restrict (Ioc r (r+l))).prod μ
          (∀ n, (∫⁻ z, (ENNReal.ofReal ‖sample n e z‖) ^ 2 ∂m) ≤
            ∫⁻ q, (ENNReal.ofReal ‖(y n).val.ofLp 0 q‖) ^ 2 ∂S.measure) ∧
          let f := weak e
          (∀ᵐ z ∂m, f z = 0) ∧
          Integrable f m ∧ (∫ z, f z ∂m) = 0 ∧
          Integrable (fun z => ‖f z‖ ^ 2) m ∧
          (∫ z, ‖f z‖ ^ 2 ∂m) = 0 ∧
          (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ 2 ∂m) = 0 ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc r (r+l)),
            (∀ᵐ w ∂μ, f (t,w) = 0) ∧
            Integrable (fun w => f (t,w)) μ ∧ (∫ w, f (t,w) ∂μ) = 0 ∧
            Integrable (fun w => ‖f (t,w)‖ ^ 2) μ ∧
            (∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
            (∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0) ∧
          (∫ t in Ioc r (r+l), ∫ w, f (t,w) ∂μ) = 0 ∧
          (∫ t in Ioc r (r+l), ∫ w, ‖f (t,w)‖ ^ 2 ∂μ) = 0 ∧
          (∫⁻ t in Ioc r (r+l), ∫⁻ w, (ENNReal.ofReal ‖f (t,w)‖) ^ 2 ∂μ) = 0 := the_actual_unperturbed_solution_is_anti_self_dual_on_both_uncut_tails.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualUnperturbedSolutionIsAntiSelfDualOnBothUncutTails
