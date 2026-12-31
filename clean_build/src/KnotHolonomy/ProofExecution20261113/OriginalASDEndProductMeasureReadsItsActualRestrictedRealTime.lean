import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime

universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix

private abbrev EndTime := ↥(Set.Ioi (1 : ℝ))

private abbrev endTimeVolume := (volume : Measure ℝ).comap (Subtype.val : EndTime → ℝ)

private instance endTimeVolumeSigmaFinite : SigmaFinite endTimeVolume :=
  SigmaFinite.of_map endTimeVolume measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)

private theorem read_restricted_cylinder
    {X : Type u} {B : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (m : Measure X) (base : Measure B) [SFinite base]
    (region : Set X) (hOpen : IsOpen region) (read : X → ℝ)
    (cyl : B × EndTime ≃ₜ region)
    (hRead : ∀ p, read (cyl p).val = p.2.val)
    (hMap : Measure.map (fun p => (cyl p).val) (base.prod endTimeVolume) =
      m.restrict region)
    (A : Set ℝ) (hA : MeasurableSet A) (hATime : A ⊆ Set.Ioi 1) :
    let readProduct := fun p : B × EndTime => (p.2.val, p.1)
    let j := fun p : B × EndTime => (cyl p).val
    let fiberCut := (fun p : B × EndTime => p.2.val) ⁻¹' A
    let physicalCut := {q : X | q ∈ region ∧ read q ∈ A}
    let source := (base.prod endTimeVolume).restrict fiberCut
    let target := ((volume : Measure ℝ).restrict A).prod base
    MeasurableEmbedding readProduct ∧ MeasurableEmbedding j ∧
    MeasurableSet physicalCut ∧
    Measure.map readProduct source = target ∧
    Measure.map j source = m.restrict physicalCut ∧
    ∀ (N : Type v) [NormedAddCommGroup N] (p : ℝ≥0∞)
        (f : X → N) (g : ℝ × B → N),
      (∀ x ∈ fiberCut, g (readProduct x) = f (j x)) →
      (MemLp f p (m.restrict physicalCut) ↔ MemLp g p target) ∧
      eLpNorm f p (m.restrict physicalCut) = eLpNorm g p target := by
  intro readProduct j fiberCut physicalCut source target
  have hCoe : MeasurableEmbedding (Subtype.val : EndTime → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hReadProduct : MeasurableEmbedding readProduct :=
    (hCoe.prodMap (MeasurableEmbedding.id (α := B))).comp
      MeasurableEquiv.prodComm.measurableEmbedding
  have hJ : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe hOpen.measurableSet).comp
      cyl.toMeasurableEquiv.measurableEmbedding
  have hFiberCut : MeasurableSet fiberCut :=
    (hCoe.measurable.comp measurable_snd) hA
  have hImage : j '' fiberCut = physicalCut := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(cyl x).property, (hRead x).symm ▸ hx⟩
    · intro hq
      obtain ⟨x, hx⟩ := cyl.surjective ⟨q, hq.1⟩
      refine ⟨x, ?_, congrArg Subtype.val hx⟩
      change x.2.val ∈ A
      rw [← hRead x, hx]
      exact hq.2
  have hPhysicalCut : MeasurableSet physicalCut :=
    hImage ▸ hJ.measurableSet_image' hFiberCut
  have hMapJ : Measure.map j source = m.restrict physicalCut := by
    have hPreimage : j ⁻¹' physicalCut = fiberCut := by
      rw [← hImage, Set.preimage_image_eq _ hJ.injective]
    have hSubset : physicalCut ⊆ region := fun _ hq => hq.1
    change Measure.map j ((base.prod endTimeVolume).restrict fiberCut) = _
    rw [← hPreimage, ← hJ.restrict_map, hMap, Measure.restrict_restrict_of_subset hSubset]
  have hFullProduct : Measure.map readProduct (base.prod endTimeVolume) =
      ((volume : Measure ℝ).restrict (Set.Ioi 1)).prod base := by
    change Measure.map
      ((Prod.map (Subtype.val : EndTime → ℝ) (id : B → B)) ∘ Prod.swap) _ = _
    rw [← Measure.map_map (hCoe.measurable.prodMap measurable_id) measurable_swap,
      Measure.prod_swap, ← Measure.map_prod_map endTimeVolume base hCoe.measurable measurable_id,
      Measure.map_id, map_comap_subtype_coe isOpen_Ioi.measurableSet]
  have hMapProduct : Measure.map readProduct source = target := by
    have hPreimage : readProduct ⁻¹' (A ×ˢ (Set.univ : Set B)) = fiberCut := by
      ext x
      simp [readProduct, fiberCut]
    have hSubset : A ×ˢ (Set.univ : Set B) ⊆ Set.Ioi 1 ×ˢ Set.univ :=
      Set.prod_mono hATime subset_rfl
    change Measure.map readProduct ((base.prod endTimeVolume).restrict fiberCut) =
      ((volume : Measure ℝ).restrict A).prod base
    rw [← hPreimage, ← hReadProduct.restrict_map, hFullProduct,
      Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset hSubset,
      ← Measure.restrict_prod_eq_prod_univ]
  refine ⟨hReadProduct, hJ, hPhysicalCut, hMapProduct, hMapJ, ?_⟩
  intro N _ p f g hRow
  have hRows : f ∘ j =ᵐ[source] g ∘ readProduct :=
    (ae_restrict_mem hFiberCut).mono fun x hx => (hRow x hx).symm
  rw [← hMapJ, ← hMapProduct]
  rw [hJ.memLp_map_measure_iff, hReadProduct.memLp_map_measure_iff,
    hJ.eLpNorm_map_measure, hReadProduct.eLpNorm_map_measure]
  exact ⟨memLp_congr_ae hRows, eLpNorm_congr_ae hRows⟩

def ExpectedWholeB2481 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        (∀ (e : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ timeSet →
          let readProduct := fun p : Cyl e => (p.2.val, p.1)
          let j := fun p : Cyl e => (cyl e p).val
          let fiberCut := (fun p : Cyl e => p.2.val) ⁻¹' A
          let physicalCut := {q : P | q ∈ region e ∧ readTime e q ∈ A}
          let source := (cylVol e).restrict fiberCut
          let target := ((volume : Measure ℝ).restrict A).prod (baseVol e)
          MeasurableEmbedding readProduct ∧ MeasurableEmbedding j ∧
          MeasurableSet physicalCut ∧
          Measure.map readProduct source = target ∧
          Measure.map j source = S.measure.restrict physicalCut ∧
          ∀ (N : Type v) [NormedAddCommGroup N] (p : ℝ≥0∞)
              (f : P → N) (g : ℝ × E e → N),
            (∀ x ∈ fiberCut, g (readProduct x) = f (j x)) →
            (MemLp f p (S.measure.restrict physicalCut) ↔ MemLp g p target) ∧
            eLpNorm f p (S.measure.restrict physicalCut) = eLpNorm g p target) ∧
        (∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
          S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
            (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b)) ∧
        ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M

theorem the_same_original_end_product_measure_reads_its_actual_restricted_real_time :
    ExpectedWholeB2481.{u, v} := by
  unfold ExpectedWholeB2481
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hS region readTime hOpen hRegion hTime
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  obtain ⟨cyl, hCyl, hRead, hMap, hSlabs, hUniform⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hS region readTime hOpen hRegion hTime
  refine ⟨cyl, hCyl, hRead, hMap, ?_, hSlabs, hUniform⟩
  intro e A hA hATime
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hS.metric.1
  let : IsFiniteMeasure (baseVol e) :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) e) hν
  exact read_restricted_cylinder S.measure (baseVol e) (region e) (hOpen e)
    (readTime e) (cyl e) (hRead e) (hMap e) A hA hATime

end KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
