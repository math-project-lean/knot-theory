import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip

universe u

abbrev NativeP {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :=
  ASDGeometry.Complement S.completion

abbrev EndBase (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

abbrev NativeEndTime := ↥(Set.Ioi (1 : ℝ))

abbrev NativeEndCylinder (K : Representative) (e : Bool) :=
  EndBase K e × NativeEndTime

def endBaseVolume (K : Representative) (ν : ℕ) (e : Bool) : Measure (EndBase K e) :=
  KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
    (ASDGeometry.endKnot (K := K) e) (ν : ℝ)

def nativeEndCylinderVolume (K : Representative) (ν : ℕ) (e : Bool) :
    Measure (NativeEndCylinder K e) :=
  (endBaseVolume K ν e).prod ((volume : Measure ℝ).comap
    (Subtype.val : NativeEndTime → ℝ))

def endTimeProduct (K : Representative) (e : Bool)
    (x : NativeEndCylinder K e) : ℝ × EndBase K e := (x.2.val, x.1)

def closedStripProduct (K : Representative) (ν : ℕ) (e : Bool) (a b : ℝ) :
    Measure (ℝ × EndBase K e) :=
  ((volume : Measure ℝ).restrict (Set.Icc a b)).prod (endBaseVolume K ν e)

def endTimeCylinder (K : Representative) (e : Bool) (y : ℝ × EndBase K e) :
    NativeEndCylinder K e :=
  (y.2, if h : 1 < y.1 then ⟨y.1, h⟩ else ⟨2, by norm_num⟩)

theorem endTimeCylinder_endTimeProduct {K : Representative} {e : Bool}
    (x : NativeEndCylinder K e) : endTimeCylinder K e (endTimeProduct K e x) = x := by
  rcases x with ⟨z, t⟩
  have ht : 1 < t.val := t.property
  simp only [endTimeCylinder, endTimeProduct, dite_eq_left ht]

def canonicalEndPoint {K : Representative} {disk : ImmersedDisk K} (e : Bool)
    (x : NativeEndCylinder K e) : Completion.Ambient disk :=
  ASDGeometry.openEndMap (d := disk) e
    (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)

def canonicalStripPoint {K : Representative} {disk : ImmersedDisk K} (e : Bool)
    (y : ℝ × EndBase K e) : Completion.Ambient disk :=
  canonicalEndPoint (disk := disk) e (endTimeCylinder K e y)

def stripCylinderCut {K : Representative} {e : Bool} (a b : ℝ) :
    Set (NativeEndCylinder K e) :=
  (fun x => x.2.val) ⁻¹' (Set.Icc a b)

structure OriginalEndRegionAndTime {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) where
  region : Bool → Set (NativeP S)
  readTime : Bool → NativeP S → ℝ
  openRegion : ∀ e, IsOpen (region e)
  originalRegion : ∀ e q, q ∈ region e ↔
    ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q
  originalTime : ∀ e z
    (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
    1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val

def nativeStripCut {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} {S : ASDSetup.Raw.{u} disk ν omega}
    (R : OriginalEndRegionAndTime S) (e : Bool) (a b : ℝ) : Set (NativeP S) :=
  {q | q ∈ R.region e ∧ R.readTime e q ∈ Set.Icc a b}

def densityOfOriginalWeakCurvature {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (F : ASDClosedGraph.TwoForm S.bundle) : NativeP S → ℝ :=
  ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F

def castNativeCompletion {K : Representative} {disk : ImmersedDisk K}
    {G H : Completion.Geometry disk}
    (h : G = H) (q : ASDGeometry.Complement G) : ASDGeometry.Complement H :=
  cast (congrArg (fun E : Completion.Geometry disk => ASDGeometry.Complement E) h) q

theorem castNativeCompletion_val {K : Representative} {disk : ImmersedDisk K}
    {G H : Completion.Geometry disk} (h : G = H) (q : ASDGeometry.Complement G) :
    (castNativeCompletion h q).val = q.val := by
  cases h
  rfl

def ExactActualEndStripRead {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (R : OriginalEndRegionAndTime S) (e : Bool) (a b : ℝ)
    (c : NativeEndCylinder K e ≃ₜ ↥(R.region e)) : Prop :=
  letI : MeasurableSpace (NativeP S) := borel _
  let jmap := fun x : NativeEndCylinder K e => (c x).val
  let cm := (nativeEndCylinderVolume K ν e).restrict (stripCylinderCut a b)
  (∀ x, (jmap x).val = canonicalEndPoint (disk := disk) e x) ∧
  (∀ x, R.readTime e (jmap x) = x.2.val) ∧
  MeasurableEmbedding (endTimeProduct K e) ∧ MeasurableEmbedding jmap ∧
  MeasurableSet (nativeStripCut R e a b) ∧
  Measure.map (endTimeProduct K e) cm = closedStripProduct K ν e a b ∧
  Measure.map jmap cm = S.measure.restrict (nativeStripCut R e a b)

private theorem actual_end_chart_reads_this_closed_native_strip
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (R : OriginalEndRegionAndTime S) (e : Bool) (a b : ℝ) (ha : 1 < a) :
    ∃ c : NativeEndCylinder K e ≃ₜ ↥(R.region e), ExactActualEndStripRead S R e a b c := by
  have hA : Set.Icc a b ⊆ Set.Ioi (1 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  obtain ⟨c, hPoint, hTime, _, hRows, _, _⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u, 0}
      S hS R.region R.readTime R.openRegion R.originalRegion R.originalTime
  obtain ⟨hT, hj, hCut, hProd, hNative, _⟩ := hRows e (Set.Icc a b) measurableSet_Icc hA
  exact ⟨c e, hPoint e, hTime e, hT, hj, hCut, hProd, hNative⟩

def OriginalMixedCompactStripWeights {K : Representative} {disk : ImmersedDisk K}
    (A Ω : Set (Completion.Ambient disk)) {N : ℕ}
    (W : Fin N → Set (Completion.Ambient disk))
    (ρ : Fin N → Completion.Ambient disk → ℝ) : Prop :=
  (∀ i, IsOpen (W i) ∧ closure (W i) ⊆ Ω) ∧ A ⊆ ⋃ i, W i ∧
  (∀ i, Continuous (ρ i) ∧ HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ W i ∧
    (∀ x, 0 ≤ ρ i x ∧ ρ i x ≤ 1)) ∧
  (∀ x ∈ A, ∑ i, ρ i x = 1)

private theorem actual_original_mixed_cover_partitions_the_fixed_ambient_strip
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
    (A Ω : Set (Completion.Ambient disk)) (hA : IsCompact A) (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω) :
    ∃ (N : ℕ) (W : Fin N → Set (Completion.Ambient disk))
      (ρ : Fin N → Completion.Ambient disk → ℝ),
        OriginalMixedCompactStripWeights A Ω W ρ := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨m, W, hW, hCov, ρ, hρ, hSum, _⟩ :=
    OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles
      S hν hS A Ω hA hΩ hAΩ
      (fun _ => ContinuousLinearEquiv.refl ℝ (Model 4)) (fun _ => 1) (fun _ => 1)
      (by intro _ _; norm_num) (by intro _ _; norm_num)
  exact ⟨m, W, ρ, (fun i => ⟨(hW i).1, (hW i).2.1⟩), hCov,
    (fun i => ⟨(hρ i).1.continuous, (hρ i).2.1, (hρ i).2.2.1, (hρ i).2.2.2.1⟩), hSum⟩

private theorem finite_signed_weight_integral {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {T : Set P} {N : ℕ} (f : P → ℝ) (ρ : Fin N → P → ℝ)
    (hT : MeasurableSet T) (hf : Integrable f μ) (hρ : ∀ i, Measurable (ρ i))
    (h01 : ∀ i x, 0 ≤ ρ i x ∧ ρ i x ≤ 1)
    (hSum : ∀ x ∈ T, ∑ i, ρ i x = 1) :
    (∫ x in T, f x ∂μ) = ∑ i, ∫ x in T, ρ i x * f x ∂μ := by
  have hfT : Integrable f (μ.restrict T) := hf.integrableOn
  have hInt (i : Fin N) : Integrable (fun x => ρ i x * f x) (μ.restrict T) := by
    refine hfT.abs.mono' ((hρ i).aestronglyMeasurable.mul hfT.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h01 i x).1]
      exact mul_le_of_le_one_left (abs_nonneg (f x)) (h01 i x).2)
  calc
    (∫ x in T, f x ∂μ) = ∫ x in T, ∑ i, ρ i x * f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hT] with x hx
      rw [← Finset.sum_mul, hSum x hx, one_mul]
    _ = ∑ i, ∫ x in T, ρ i x * f x ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => hInt i)

private theorem transport_weighted_actual_strip_integral
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (R : OriginalEndRegionAndTime S)
    (e : Bool) (a b : ℝ) (c : NativeEndCylinder K e ≃ₜ ↥(R.region e))
    (hc : ExactActualEndStripRead S R e a b c)
    (f : NativeP S → ℝ) (ρ : Completion.Ambient disk → ℝ) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∫ q in nativeStripCut R e a b, ρ q.val * f q ∂S.measure) =
      ∫ y, ρ (canonicalStripPoint (disk := disk) e y) *
        f (c (endTimeCylinder K e y)).val ∂closedStripProduct K ν e a b := by
  letI : MeasurableSpace (NativeP S) := borel _
  rcases hc with ⟨hPoint, _, hProd, hNative, _, hMapProd, hMapNative⟩
  let J := fun x : NativeEndCylinder K e => (c x).val
  let P := endTimeProduct K e
  let μ := (nativeEndCylinderVolume K ν e).restrict (stripCylinderCut a b)
  let fNat := fun q : NativeP S => ρ q.val * f q
  let fProd := fun y : ℝ × EndBase K e => ρ (canonicalStripPoint (disk := disk) e y) *
    f (c (endTimeCylinder K e y)).val
  change (∫ q, fNat q ∂(S.measure.restrict (nativeStripCut R e a b))) =
    ∫ y, fProd y ∂closedStripProduct K ν e a b
  rw [← hMapNative, ← hMapProd, hNative.integral_map fNat, hProd.integral_map fProd]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change ρ ((c x).val.val) * f (c x).val =
      ρ (canonicalEndPoint (disk := disk) e (endTimeCylinder K e (endTimeProduct K e x))) *
        f (c (endTimeCylinder K e (endTimeProduct K e x))).val
    rw [endTimeCylinder_endTimeProduct, hPoint x])

def ExactOriginalWeakRows {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : Fin 3 → ASDSetup.Raw.{u} disk ν omega)
    (cfg : ∀ j, (S j).Configuration) (Factual : ∀ j, ASDClosedGraph.TwoForm (S j).bundle) : Prop :=
  ∀ j,
    letI : MeasurableSpace (NativeP (S j)) := borel _
    ASDClosedGraph.OriginalCurvatureRepresents (S j).bundle (S j).adjoint (S j).atlas
      (S j).metricData.metric (S j).measure (S j).reference (S j).nativeAdjoint (S j).order
      (cfg j) (Factual j) ∧ Integrable (densityOfOriginalWeakCurvature (S j) (Factual j)) (S j).measure

def ExpectedWholeB2752 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : Fin 3 → ASDSetup.Raw.{u} disk ν omega) (G : Completion.Geometry disk)
    (sameCompletion : ∀ j, (S j).completion = G)
    (cfg : ∀ j, (S j).Configuration) (Factual : ∀ j, ASDClosedGraph.TwoForm (S j).bundle)
    (R : ∀ j, OriginalEndRegionAndTime (S j)),
    0 < ν → (∀ j, (S j).GeometryConditions) → ExactOriginalWeakRows S cfg Factual →
    ∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
    ∀ (A Ω : Set (Completion.Ambient disk)), IsCompact A → IsOpen Ω → A ⊆ Ω →
    (∀ x : NativeEndCylinder K e, x.2.val ∈ Set.Icc a b → canonicalEndPoint (disk := disk) e x ∈ A) →
      ∃ (N : ℕ) (W : Fin N → Set (Completion.Ambient disk))
        (ρ : Fin N → Completion.Ambient disk → ℝ)
        (c : ∀ j, NativeEndCylinder K e ≃ₜ ↥((R j).region e)),
      OriginalMixedCompactStripWeights A Ω W ρ ∧
      (∀ j, ExactActualEndStripRead (S j) (R j) e a b (c j)) ∧
      (∀ j q, q ∈ nativeStripCut (R j) e a b →
        (castNativeCompletion (sameCompletion j) q).val ∈ A) ∧
      ExactOriginalWeakRows S cfg Factual ∧
      ∀ j,
        letI : MeasurableSpace (NativeP (S j)) := borel _
        let f := densityOfOriginalWeakCurvature (S j) (Factual j)
        let T := nativeStripCut (R j) e a b
        let g := fun y : ℝ × EndBase K e => f (c j (endTimeCylinder K e y)).val
        (∀ i, (∫ q in T, ρ i q.val * f q ∂(S j).measure) =
          ∫ y, ρ i (canonicalStripPoint (disk := disk) e y) * g y ∂closedStripProduct K ν e a b) ∧
        ((∫ q in T, f q ∂(S j).measure) =
          ∑ i, ∫ y, ρ i (canonicalStripPoint (disk := disk) e y) * g y ∂closedStripProduct K ν e a b)

theorem the_same_three_native_weak_curvatures_read_one_actual_finite_end_strip :
    ExpectedWholeB2752.{u} := by
  intro K disk ν omega S G sameCompletion cfg Factual R hν hS hF e a b ha _hOrder A Ω hA hΩ hAΩ hStrip
  obtain ⟨N, W, ρ, hρ⟩ :=
    actual_original_mixed_cover_partitions_the_fixed_ambient_strip (S 0) hν (hS 0) A Ω hA hΩ hAΩ
  have hc' (j : Fin 3) := actual_end_chart_reads_this_closed_native_strip (S j) (hS j) (R j) e a b ha
  choose c hc using hc'
  have hPhys : ∀ j q, q ∈ nativeStripCut (R j) e a b → q.val ∈ A := by
    intro j q hq
    let Pj := NativeP (S j)
    letI : MeasurableSpace Pj := borel _
    have hReg : q ∈ (R j).region e := hq.1
    let x := (c j).symm ⟨q,hReg⟩
    have hX : ((c j) x).val = q :=
      congrArg Subtype.val ((c j).apply_symm_apply ⟨q,hReg⟩)
    have hRead : (R j).readTime e ((c j x).val) = x.2.val := (hc j).2.1 x
    have hReadQ : (R j).readTime e q = x.2.val :=
      (congrArg ((R j).readTime e) hX).symm.trans hRead
    have hT : x.2.val ∈ Set.Icc a b := hReadQ ▸ hq.2
    have hPoint : ((c j x).val).val = canonicalEndPoint (disk := disk) e x := (hc j).1 x
    have hPointQ : q.val = canonicalEndPoint (disk := disk) e x :=
      (congrArg (fun z : NativeP (S j) => z.val) hX).symm.trans hPoint
    exact hPointQ.symm ▸ hStrip x hT
  refine ⟨N, W, ρ, c, hρ, hc, ?_, hF, ?_⟩
  · intro j q hq
    rw [castNativeCompletion_val]
    exact hPhys j q hq
  · intro j
    let Pj := NativeP (S j)
    letI : MeasurableSpace Pj := borel _
    letI : BorelSpace Pj := ⟨rfl⟩
    letI : MeasurableSpace (Completion.Ambient disk) := borel _
    letI : BorelSpace (Completion.Ambient disk) := ⟨rfl⟩
    let f := densityOfOriginalWeakCurvature (S j) (Factual j)
    let T := nativeStripCut (R j) e a b
    let g := fun y : ℝ × EndBase K e => f (c j (endTimeCylinder K e y)).val
    have hLocal (i : Fin N) :
        (∫ q in T, ρ i q.val * f q ∂(S j).measure) =
          ∫ y, ρ i (canonicalStripPoint (disk := disk) e y) * g y ∂closedStripProduct K ν e a b :=
      transport_weighted_actual_strip_integral (S j) (R j) e a b (c j) (hc j) f (ρ i)
    have hM : MeasurableSet T := (hc j).2.2.2.2.1
    have hMeasWeight (i : Fin N) :
        @Measurable (NativeP (S j)) ℝ (borel (NativeP (S j))) _
          (fun q => ρ i q.val) := by
      have hSub : Continuous (fun q : NativeP (S j) => q.val) := continuous_subtype_val
      have hContinuous : Continuous (fun q : NativeP (S j) => ρ i q.val) :=
        (hρ.2.2.1 i).1.comp hSub
      exact hContinuous.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
    have hSum :=
      finite_signed_weight_integral (μ := (S j).measure) (T := T) f
        (fun i (q : Pj) => ρ i q.val) hM (hF j).2
        hMeasWeight
        (fun i q => (hρ.2.2.1 i).2.2.2 q.val)
        (fun q hq => hρ.2.2.2 q.val (hPhys j q hq))
    exact ⟨hLocal, hSum.trans (Finset.sum_congr rfl (fun i _ => hLocal i))⟩

end KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
