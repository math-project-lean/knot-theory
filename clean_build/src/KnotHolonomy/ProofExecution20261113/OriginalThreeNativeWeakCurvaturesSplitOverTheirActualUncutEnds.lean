import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
universe u

/-- Exactly the original physical open-end image past unit time, pulled back to the
complement, not a chosen replacement end. -/
def nativeEndRegion {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) : Set (ASDGeometry.Complement G) :=
  Subtype.val ⁻¹' (ASDGeometry.openEndMap (d := disk) e ''
    {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})

/-- The actual retained punctured body at unit cut. No assertion of compactness is
made in the punctured carrier. -/
def nativeCore {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    Set (ASDGeometry.Complement G) :=
  (nativeEndRegion G false ∪ nativeEndRegion G true)ᶜ

theorem nativeCore_cast_preimage {K : Representative} {disk : ImmersedDisk K}
    {G H : Completion.Geometry disk} (h : G = H) :
    castNativeCompletion h ⁻¹' nativeCore H = nativeCore G := by
  cases h
  rfl

private theorem mem_nativeEndRegion {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (q : ASDGeometry.Complement G) :
    q ∈ nativeEndRegion G e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
  constructor
  · rintro ⟨z, ht, hp⟩
    have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) :=
      fun h => q.property (hp ▸ h)
    exact ⟨z, hz, ht, Subtype.ext hp⟩
  · rintro ⟨z, hz, ht, rfl⟩
    exact ⟨z, ht, rfl⟩

def uncutRealTimeProduct (K : Representative) (ν : ℕ) (e : Bool) :
    Measure (ℝ × EndBase K e) :=
  ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))).prod (endBaseVolume K ν e)

def ActualUncutEndRead {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)) : Prop :=
  letI : MeasurableSpace (NativeP S) := borel _
  let j := fun x : NativeEndCylinder K e => (c x).val
  (∀ x, (j x).val = canonicalEndPoint (disk := disk) e x) ∧
  MeasurableEmbedding (endTimeProduct K e) ∧ MeasurableEmbedding j ∧
  Measure.map (endTimeProduct K e) (nativeEndCylinderVolume K ν e) =
    uncutRealTimeProduct K ν e ∧
  Measure.map j (nativeEndCylinderVolume K ν e) =
    S.measure.restrict (nativeEndRegion S.completion e)

private theorem original_b2238_regions_supply_their_actual_uncut_b2481_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    (∀ e, IsOpen (nativeEndRegion S.completion e)) ∧
    Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true) ∧
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ∀ e, ActualUncutEndRead S e (c e) := by
  obtain ⟨_, R, r, _, _, _, hOpen, hsep, hMem, hRead, _⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hCan : R = nativeEndRegion S.completion := by
    funext e
    ext q
    exact (hMem e q).trans (mem_nativeEndRegion S.completion e q).symm
  subst R
  obtain ⟨c, hPoint, _, hMapNative, hRows, _, _⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u, 0}
      S hS (nativeEndRegion S.completion) r hOpen hMem hRead
  refine ⟨hOpen, hsep, c, ?_⟩
  intro e
  obtain ⟨hT, hj, _, hProduct, _, _⟩ :=
    hRows e (Set.Ioi (1 : ℝ)) isOpen_Ioi.measurableSet Set.Subset.rfl
  have hFiber : ((fun x : NativeEndCylinder K e => x.2.val) ⁻¹' Set.Ioi (1 : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2.property
  refine ⟨hPoint e, hT, hj, ?_, hMapNative e⟩
  change Measure.map (fun x : NativeEndCylinder K e => (x.2.val, x.1))
      (nativeEndCylinderVolume K ν e) = uncutRealTimeProduct K ν e
  rw [hFiber, Measure.restrict_univ] at hProduct
  exact hProduct

private theorem uncut_signed_curvature_transport
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) (f : NativeP S → ℝ) :
    letI : MeasurableSpace (NativeP S) := borel _
    Integrable f S.measure →
    Integrable (fun x => f (c (endTimeCylinder K e x)).val) (uncutRealTimeProduct K ν e) ∧
    (∫ q in nativeEndRegion S.completion e, f q ∂S.measure) =
      ∫ x, f (c (endTimeCylinder K e x)).val ∂uncutRealTimeProduct K ν e := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro hf
  obtain ⟨_, ht, hj, hMapT, hMapJ⟩ := hc
  let μ := nativeEndCylinderVolume K ν e
  let J := fun x : NativeEndCylinder K e => (c x).val
  let T := endTimeProduct K e
  let g := fun x => f (c (endTimeCylinder K e x)).val
  have hJ : Integrable (f ∘ J) μ := by
    apply hj.integrable_map_iff.mp
    rw [hMapJ]
    exact hf.integrableOn
  have hRead (x : NativeEndCylinder K e) : g (T x) = f (J x) := by
    change f (c (endTimeCylinder K e (endTimeProduct K e x))).val = f (c x).val
    rw [endTimeCylinder_endTimeProduct]
  have hg : Integrable (g ∘ T) μ := hJ.congr (Filter.Eventually.of_forall fun x => (hRead x).symm)
  refine ⟨?_, ?_⟩
  · rw [← hMapT]
    exact ht.integrable_map_iff.mpr hg
  · change (∫ q, f q ∂(S.measure.restrict (nativeEndRegion S.completion e))) =
      ∫ x, g x ∂uncutRealTimeProduct K ν e
    rw [← hMapJ, ← hMapT, hj.integral_map f, ht.integral_map g]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hRead x).symm)

private theorem split_actual_body_and_end_measures
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hOpen : ∀ e, IsOpen (nativeEndRegion S.completion e))
    (hsep : Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true)) :
    letI : MeasurableSpace (NativeP S) := borel _
    S.measure = S.measure.restrict (nativeCore S.completion) +
      (S.measure.restrict (nativeEndRegion S.completion false) +
        S.measure.restrict (nativeEndRegion S.completion true)) := by
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  let L := nativeEndRegion S.completion false
  let U := nativeEndRegion S.completion true
  let C := nativeCore S.completion
  have hU : MeasurableSet U := (hOpen true).measurableSet
  have hEnds : MeasurableSet (L ∪ U) := (hOpen false).measurableSet.union hU
  have hAll : C ∪ (L ∪ U) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      by_cases h : q ∈ L ∪ U
      · exact Or.inr h
      · exact Or.inl h
  have hC : Disjoint C (L ∪ U) := Set.disjoint_left.mpr (fun _ h hn => h hn)
  calc
    S.measure = S.measure.restrict (C ∪ (L ∪ U)) := by rw [hAll, Measure.restrict_univ]
    _ = S.measure.restrict C + S.measure.restrict (L ∪ U) := Measure.restrict_union hC hEnds
    _ = _ := by rw [Measure.restrict_union hsep hU]

def ExpectedWholeB2762 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : Fin 3 → ASDSetup.Raw.{u} disk ν omega) (G : Completion.Geometry disk)
    (sameCompletion : ∀ j, (S j).completion = G)
    (cfg : ∀ j, (S j).Configuration) (Factual : ∀ j, ASDClosedGraph.TwoForm (S j).bundle)
    (κ : Fin 3 → ℝ),
    (∀ j, (S j).GeometryConditions) →
    ExactOriginalWeakRows S cfg Factual →
    (∀ j, letI : MeasurableSpace (NativeP (S j)) := borel _
      κ j = ∫ q, densityOfOriginalWeakCurvature (S j) (Factual j) q ∂(S j).measure) →
    ∀ j, letI : MeasurableSpace (NativeP (S j)) := borel _
      let P := NativeP (S j)
      let f := densityOfOriginalWeakCurvature (S j) (Factual j)
      let R := nativeEndRegion (S j).completion
      let C := castNativeCompletion (sameCompletion j) ⁻¹' nativeCore G
      (∀ e, IsOpen (R e) ∧ MeasurableSet (R e)) ∧
      Disjoint (R false) (R true) ∧ MeasurableSet C ∧
      C = (R false ∪ R true)ᶜ ∧
      (S j).measure = (S j).measure.restrict C +
        ((S j).measure.restrict (R false) + (S j).measure.restrict (R true)) ∧
      ∃ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(R e)),
        (∀ e, ActualUncutEndRead (S j) e (c e)) ∧
        let read := fun (e : Bool) (x : ℝ × EndBase K e) =>
          f (c e (endTimeCylinder K e x)).val
        (∀ e, Integrable (read e) (uncutRealTimeProduct K ν e) ∧
          (∫ q in R e, f q ∂(S j).measure) =
              ∫ x, read e x ∂uncutRealTimeProduct K ν e) ∧
        κ j = (∫ q in C, f q ∂(S j).measure) +
          ((∫ x, read false x ∂uncutRealTimeProduct K ν false) +
            ∫ x, read true x ∂uncutRealTimeProduct K ν true)

/-- The three original signed integrals split on their own native measures.
The entire two product ends and the retained body come from one complement,
not from an identification of the three native measures. -/
theorem the_three_original_signed_curvatures_split_over_the_same_core_and_two_uncut_ends :
    ExpectedWholeB2762.{u} := by
  unfold ExpectedWholeB2762
  intro K disk ν omega S G hSame cfg Factual κ hS hWeak hK j P f R C
  letI : MeasurableSpace (NativeP (S j)) := borel _
  letI : BorelSpace (NativeP (S j)) := ⟨rfl⟩
  obtain ⟨hOpen, hSep, c, hc⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads (S j) (hS j)
  have hC : C = nativeCore (S j).completion := nativeCore_cast_preimage (hSame j)
  have hm : (S j).measure = (S j).measure.restrict C +
      ((S j).measure.restrict (R false) + (S j).measure.restrict (R true)) := by
    rw [hC]
    exact split_actual_body_and_end_measures (S j) hOpen hSep
  have hMeasC : MeasurableSet C := by
    rw [hC]
    exact ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  refine ⟨(fun e => ⟨hOpen e, (hOpen e).measurableSet⟩), hSep, hMeasC, hC, hm, c, hc, ?_⟩
  have hf : Integrable f (S j).measure := (hWeak j).2
  have hSide (e : Bool) := uncut_signed_curvature_transport (S j) e (c e) (hc e) f hf
  refine ⟨hSide, ?_⟩
  let η := (S j).measure
  calc
    κ j = ∫ x, f x ∂η := hK j
    _ = ∫ x, f x ∂(η.restrict C + (η.restrict (R false) + η.restrict (R true))) :=
      congrArg (fun m : Measure P => ∫ x, f x ∂m) hm
    _ = (∫ x in C, f x ∂η) + ((∫ x in R false, f x ∂η) + ∫ x in R true, f x ∂η) := by
      have hfC : Integrable f (η.restrict C) := hf.integrableOn
      have hfL : Integrable f (η.restrict (R false)) := hf.integrableOn
      have hfU : Integrable f (η.restrict (R true)) := hf.integrableOn
      rw [integral_add_measure hfC (hfL.add_measure hfU), integral_add_measure hfL hfU]
    _ = _ := by rw [(hSide false).2, (hSide true).2]

end KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
