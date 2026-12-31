import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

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
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

open private uncut_signed_curvature_transport mem_nativeEndRegion
  original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingEndPathKillsTheActualLiftAboveThree

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- The unconditional part of the slice estimate suffices. In particular the
small-curvature comparison and the sign of the slice constant are not used. -/
private theorem slice_rows_zero {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y} (f : Y → E)
    (G : Lp Triples 2 μ) (B : ℝ) (π₀ : Perturbation)
    (hπ : π₀ = 0) (hG : ‖G‖ ≤ B * ‖π₀‖)
    (hrow : ∀ᵐ y ∂μ, ‖f y‖^2 = (2 * Real.pi^2)^2 * ‖G y‖^2) :
    ∀ᵐ y ∂μ, f y = 0 := by
  have hzero : G = 0 := by
    rw [hπ, norm_zero, mul_zero] at hG
    exact norm_le_zero_iff.mp hG
  have hrep : (fun y => G y) =ᵐ[μ] 0 := by
    rw [hzero]
    exact Lp.coeFn_zero Triples 2 μ
  filter_upwards [hrow, hrep] with y hy hy₀
  change G y = 0 at hy₀
  rw [hy₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- This is the original outward height on either cylinder. The inverse
outside the support of the time measure plays no role. -/
private theorem uncut_height
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (t : ℝ) (ht : 1 < t) (y : EndBase K e) :
    actualCompletedHeight disk (c (endTimeCylinder K e (t, y))).val.val = t := by
  let x := endTimeCylinder K e (t, y)
  have hpt : (c x).val.val = canonicalEndPoint (disk := disk) e x := hc.1 x
  have htime : x.2.val = t := by
    simp only [x, endTimeCylinder, dite_eq_left ht]
  calc
    actualCompletedHeight disk (c x).val.val =
        actualCompletedHeight disk (canonicalEndPoint (disk := disk) e x) :=
      congrArg (actualCompletedHeight disk) hpt
    _ = x.2.val := actualCompletedHeight_openEnd disk e
      (x.1.val, ⟨x.2.val, show (0 : ℝ) < x.2.val from lt_trans (show (0 : ℝ) < 1 from zero_lt_one) x.2.property⟩)
    _ = t := htime

set_option maxHeartbeats 650000 in
/-- The same slice as in the full graph, read on its original real-time
product. The exceptional null set in space may depend on time. -/
private theorem lift_on_slices
    (S : ASDSetup.Raw.{u} disk ν omega)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
    (F W : ASDClosedGraph.TwoForm S.bundle)
    (hpath : ∀ e t, 3 ≤ t → path e t = 0)
    (hs : sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) :
    let f := readOriginalFullCurvature S
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))),
      3 ≤ t → ∀ᵐ y ∂endBaseVolume K ν e,
        f (c (endTimeCylinder K e (t, y))).val = 0 := by
  intro f
  filter_upwards [hs e c hc] with t ht ht₃
  have ht₁ : 1 < t := lt_of_lt_of_le (by norm_num) ht₃
  obtain ⟨U, G, hInputs, hrows⟩ := ht ht₁
  exact slice_rows_zero
    (fun y => f (c (endTimeCylinder K e (t, y))).val)
    G (B e) (path e t) (hpath e t ht₃) hInputs.2.2.1
    (hrows.mono fun _ h => h.1)

set_option maxHeartbeats 650000 in
/-- Vanishing of the iterated integral includes the part below height three:
there the indicator vanishes even when the actual lift does not. -/
private theorem integral_of_tail_on_cylinder
    (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (f : NativeP S → ActualReadVector)
    (hs : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))),
      3 ≤ t → ∀ᵐ y ∂endBaseVolume K ν e,
        f (c (endTimeCylinder K e (t, y))).val = 0) :
    let A := {q : NativeP S | 3 ≤ actualCompletedHeight disk q.val}
    let J := A.indicator (fun q => ‖f q‖^2)
    Integrable (fun x => J (c (endTimeCylinder K e x)).val) (uncutRealTimeProduct K ν e) →
      (∫ x, J (c (endTimeCylinder K e x)).val ∂uncutRealTimeProduct K ν e) = 0 := by
  intro A J hJ
  letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  unfold uncutRealTimeProduct at hJ ⊢
  rw [integral_prod _ hJ, ← integral_zero ℝ ℝ
    (μ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ)))]
  apply integral_congr_ae
  filter_upwards [hs, ae_restrict_mem (isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).measurableSet]
    with t hslice ht
  change (∫ y, J (c (endTimeCylinder K e (t, y))).val ∂endBaseVolume K ν e) = 0
  rw [← integral_zero (EndBase K e) ℝ (μ := endBaseVolume K ν e)]
  apply integral_congr_ae
  by_cases ht₃ : 3 ≤ t
  · filter_upwards [hslice ht₃] with y hy
    have hmem : (c (endTimeCylinder K e (t, y))).val ∈ A := by
      change 3 ≤ actualCompletedHeight disk (c (endTimeCylinder K e (t, y))).val.val
      rwa [uncut_height S e c hc t ht y]
    simp only [J, Set.indicator_of_mem hmem, hy, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · refine Eventually.of_forall fun y => ?_
    have hmem : (c (endTimeCylinder K e (t, y))).val ∉ A := by
      change ¬3 ≤ actualCompletedHeight disk (c (endTimeCylinder K e (t, y))).val.val
      rwa [uncut_height S e c hc t ht y]
    exact Set.indicator_of_notMem hmem _

set_option maxHeartbeats 650000 in
/-- The L² hypothesis supplies all integrability needed for the indicator.
It is imposed only on the physical read, with the actual measure. -/
private theorem lift_on_one_end
    (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (f : NativeP S → ActualReadVector)
    (hs : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))),
      3 ≤ t → ∀ᵐ y ∂endBaseVolume K ν e,
        f (c (endTimeCylinder K e (t, y))).val = 0) :
    letI : MeasurableSpace (NativeP S) := borel _
    MemLp f 2 S.measure →
      ∀ᵐ q ∂S.measure.restrict (nativeEndRegion S.completion e),
        3 ≤ actualCompletedHeight disk q.val → f q = 0 := by
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hf
  let A := {q : NativeP S | 3 ≤ actualCompletedHeight disk q.val}
  have hm : MeasurableSet A := by
    have hh : Continuous (fun q : NativeP S => actualCompletedHeight disk q.val) :=
      (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    exact (isClosed_le continuous_const hh).measurableSet
  let J := A.indicator (fun q => ‖f q‖^2)
  have hJ : Integrable J S.measure :=
    (hf.integrable_norm_pow (p := 2) (by decide)).indicator hm
  obtain ⟨hJc, hmap⟩ := uncut_signed_curvature_transport S e c hc J hJ
  have hzero : (∫ q in nativeEndRegion S.completion e, J q ∂S.measure) = 0 :=
    hmap.trans (integral_of_tail_on_cylinder S e c hc f hs hJc)
  have hnonneg : 0 ≤ J := by
    intro q
    by_cases hq : q ∈ A
    · change 0 ≤ A.indicator (fun q => ‖f q‖^2) q
      rw [Set.indicator_of_mem hq]
      exact sq_nonneg _
    · change 0 ≤ A.indicator (fun q => ‖f q‖^2) q
      rw [Set.indicator_of_notMem hq]
  have hvan : J =ᵐ[S.measure.restrict (nativeEndRegion S.completion e)] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hJ.integrableOn).mp hzero
  filter_upwards [hvan] with q hq ht
  have hmem : q ∈ A := ht
  change A.indicator (fun q => ‖f q‖^2) q = 0 at hq
  rw [Set.indicator_of_mem hmem] at hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)

set_option maxHeartbeats 650000 in
/-- With the actual uncut slices, any L² representative of the projected
lift vanishes on the two physical tails once the end path has stopped. -/
theorem vanishing_end_path_kills_the_actual_lift_above_three :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
      (F W : ASDClosedGraph.TwoForm S.bundle),
      (∀ e t, 3 ≤ t → path e t = 0) →
      sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
      ∀ z : PhysicalBodyRead S,
        ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)) →
        ∀ᵐ q ∂S.measure, ActiveEnd S q →
          3 ≤ actualCompletedHeight disk q.val → z q = 0 := by
  intro K disk ν omega S hG
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  intro «Π₀» V path γ ε C M L B a R F W hpath hs z hz
  let f := readOriginalFullCurvature S
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)
  have hf : MemLp f 2 S.measure := MemLp.ae_eq hz (Lp.memLp z)
  obtain ⟨hOpen, _, c, hc⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG
  have hside (e : Bool) :
      ∀ᵐ q ∂S.measure, q ∈ nativeEndRegion S.completion e →
        3 ≤ actualCompletedHeight disk q.val → f q = 0 := by
    have hslice := lift_on_slices S «Π₀» V path γ ε C M L B a R F W hpath hs e (c e) (hc e)
    exact (ae_restrict_iff' (hOpen e).measurableSet).mp
      (lift_on_one_end S e (c e) (hc e) f hslice hf)
  filter_upwards [hz, ae_all_iff.mpr hside] with q hq hboth hactive ht
  obtain ⟨e, p, hp, hm, he⟩ := hactive
  have hmem : q ∈ nativeEndRegion S.completion e :=
    (mem_nativeEndRegion S.completion e q).mpr ⟨p, hm, hp, he.symm⟩
  exact hq.trans (hboth e hmem ht)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
      (F W : ASDClosedGraph.TwoForm S.bundle),
      (∀ e t, 3 ≤ t → path e t = 0) →
      sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
      ∀ z : PhysicalBodyRead S,
        ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)) →
        ∀ᵐ q ∂S.measure, ActiveEnd S q →
          3 ≤ actualCompletedHeight disk q.val → z q = 0 := vanishing_end_path_kills_the_actual_lift_above_three.{u}

end KnotHolonomy.ProofExecution20261113.OriginalVanishingEndPathKillsTheActualLiftAboveThree
