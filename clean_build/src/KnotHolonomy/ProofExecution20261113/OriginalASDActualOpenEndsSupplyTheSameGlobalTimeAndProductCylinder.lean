import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1351:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d9fc3c35b5e0_B1351_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open _root_.Topology

private theorem original_positive_ends_are_disjoint {K : Representative} (disk : ImmersedDisk K) :
    Disjoint (Set.range (ASDGeometry.openEndMap (d := disk) false))
      (Set.range (ASDGeometry.openEndMap (d := disk) true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at h
  have ht : (0 : ℝ) < b.2.val := b.2.property
  have he := positive_attachment_representative_is_unique (Completion.AmbientBoundary disk)
    (Quotient.exact h) ht
  have hb : Completion.outerBoundary disk b.1 = Completion.innerBoundary disk a.1 :=
    congrArg Prod.fst (Sum.inr.inj he)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint disk))
    ⟨(b.1,globalCollarTimeZero disk),rfl⟩
    ⟨(a.1,globalCollarTimeZero disk),(congrArg Subtype.val hb).symm⟩

private def physicalTimeTwo : Completion.PositiveTime := ⟨2, by
  change (0 : ℝ) < 2
  norm_num⟩

private theorem off_axis_time_two {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (b : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)) :
    ASDGeometry.openEndMap (d := disk) e (b.val,physicalTimeTwo) ∉
      Set.range (Completion.surfaceMap disk) := by
  cases e
  · change (b.val, physicalTimeTwo) ∉
      Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    exact b.property
  · change (b.val, physicalTimeTwo) ∉
      Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    exact b.property

run_cmd recordBoundary "ORIGINAL_ATTACHMENT_DISJOINTNESS_AND_OFF_AXIS_END_ORIGINS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure :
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
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  ∃ (region : Bool → Set P) (readTime : Bool → P → ℝ)
    (p₀ : Bool → UnitS3 × Completion.PositiveTime),
    (∀ e, region e = (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain)) ∧
    Disjoint (region false) (region true) ∧
    (∀ e, IsOpen (region e)) ∧
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) ∧
    (∀ e q, readTime e q = height q.val) ∧
    (∀ e, Continuous (readTime e) ∧ Measurable (readTime e)) ∧
    (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) ∧
    (∀ e, endMap e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧ (p₀ e).2.val = 2) ∧
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        (∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
          S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
            (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b)) ∧
        ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom height domain
  let region (e : Bool) : Set P :=
    (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain)
  let readTime (_ : Bool) (q : P) : ℝ := height q.val
  let basePoint (e : Bool) : E e :=
    Classical.choice (KnotHolonomy.Family.KnotComplement.complement_nonempty (ASDGeometry.endKnot (K := K) e))
  let p₀ (e : Bool) : UnitS3 × Completion.PositiveTime :=
    ((basePoint e).val, physicalTimeTwo)
  have hDomain : IsOpen domain := by
    change IsOpen {z : UnitS3 × Completion.PositiveTime | (1 : ℝ) < z.2.val}
    exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hOpen (e : Bool) : IsOpen (region e) := by
    have emb : IsOpenEmbedding (endMap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact (emb.isOpenMap _ hDomain).preimage continuous_subtype_val
  have hRegion (e : Bool) (q : P) : q ∈ region e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
    constructor
    · rintro ⟨z,ht,hzq⟩
      have hoff : endMap e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hzq]
        exact q.property
      exact ⟨z,hoff,ht,Subtype.ext hzq⟩
    · rintro ⟨z,hz,ht,hzq⟩
      exact ⟨z,ht,congrArg Subtype.val hzq⟩
  have hDisjoint : Disjoint (region false) (region true) := by
    apply Set.disjoint_left.mpr
    intro q h₀ h₁
    obtain ⟨a,_,ha⟩ := h₀
    obtain ⟨b,_,hb⟩ := h₁
    exact Set.disjoint_left.mp (original_positive_ends_are_disjoint disk)
      ⟨a,ha⟩ ⟨b,hb⟩
  have hContinuous (e : Bool) : Continuous (readTime e) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hTime (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) (_ht : 1 < z.2.val) :
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  have hOrigin (e : Bool) : endMap e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧
      (p₀ e).2.val = 2 :=
    ⟨off_axis_time_two G e (basePoint e), rfl⟩
  run_tac liftM (recordBoundary "LITERAL_OPEN_END_REGIONS_GLOBAL_HEIGHT_AND_TIME_TWO_POINTS")
  refine ⟨region,readTime,p₀,fun _ => rfl,hDisjoint,hOpen,hRegion,fun _ _ => rfl,
    fun e => ⟨hContinuous e,(hContinuous e).measurable⟩,hTime,hOrigin,?_⟩
  exact OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
    S hGeom region readTime hOpen hRegion hTime

run_cmd recordBoundary "BOTH_LITERAL_ENDS_WITH_THE_ACTUAL_PRODUCT_MEASURE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
