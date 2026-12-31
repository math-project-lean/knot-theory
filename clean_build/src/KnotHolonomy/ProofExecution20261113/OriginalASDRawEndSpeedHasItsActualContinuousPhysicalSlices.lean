import KnotHolonomy.ProofExecution20261113.OriginalASDRawEndPhysicalRowsSupplyTheirActualSignedTailEnergy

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices
universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix InnerProductSpace

private theorem memLp_spatial_slices
    {A B F : Type*} [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup F]
    {m : Measure A} {n : Measure B} [SFinite n]
    {f : A × B → F} {slices : A → Lp F 2 n}
    (hf : MemLp f 2 (m.prod n)) (hs : AEStronglyMeasurable slices m)
    (hSlices : ∀ᵐ t ∂m, (fun y => slices t y) =ᵐ[n] fun y => f (t, y)) :
    MemLp slices 2 m ∧ eLpNorm slices 2 m = eLpNorm f 2 (m.prod n) := by
  have hSection :
      (fun t => ‖slices t‖ₑ ^ 2) =ᵐ[m] fun t => ∫⁻ y, ‖f (t, y)‖ₑ ^ 2 ∂n := by
    filter_upwards [hSlices] with t ht
    rw [Lp.enorm_def]
    calc
      _ = ∫⁻ y, ‖slices t y‖ₑ ^ 2 ∂n := by
        simpa [ENNReal.rpow_two] using
          eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
            (Lp.aestronglyMeasurable (slices t))
      _ = _ := lintegral_congr_ae (ht.mono fun _ hy => congrArg (fun w : F => ‖w‖ₑ ^ 2) hy)
  have hNorm : eLpNorm slices 2 m = eLpNorm f 2 (m.prod n) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hs,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
    have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [hTwo, ENNReal.rpow_two]
    rw [lintegral_prod (fun p => ‖f p‖ₑ ^ 2)
      (hf.aestronglyMeasurable.enorm.pow_const (2 : ℕ))]
    rw [lintegral_congr_ae hSection]
  exact ⟨by simpa only [memLp_iff, hNorm] using hf, hNorm⟩

def ExpectedWholeB2501 : Prop :=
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
        (∀ (side : Bool) (entry gap : ℝ), 1 ≤ entry → 0 < gap →
          let Y := E side
          let νY := baseVol side
          let W := Ioi entry
          let physicalCut := {q : P | q ∈ region side ∧ readTime side q ∈ W}
          let μ := ((volume : Measure ℝ).restrict W).prod νY
          let Ê := EuclideanSpace ℝ (Fin 3)
          let H := Lp Ê 2 νY
          let L := Lp ℝ 2 νY
          ∀ (phys physDt physCurl : P → Ê) (physDiv : P → ℝ)
              (x xDt y : ℝ × Y → Ê) (z : ℝ × Y → ℝ)
              (a aDt R RDt : ℝ → H) (div : ℝ → L),
            MemLp phys 2 (S.measure.restrict physicalCut) →
            MemLp physDt 2 (S.measure.restrict physicalCut) →
            MemLp physCurl 2 (S.measure.restrict physicalCut) →
            MemLp physDiv 2 (S.measure.restrict physicalCut) →
            (∀ p : Cyl side, entry < p.2.val →
              x (p.2.val,p.1) = phys (cyl side p).val ∧
              xDt (p.2.val,p.1) = physDt (cyl side p).val ∧
              y (p.2.val,p.1) = physCurl (cyl side p).val ∧
              z (p.2.val,p.1) = physDiv (cyl side p).val) →
            (∀ t ∈ W, (fun q : Y => a t q) =ᵐ[νY] fun q => x (t,q)) →
            (∀ t ∈ W, (fun q : Y => aDt t q) =ᵐ[νY] fun q => xDt (t,q)) →
            (∀ t ∈ W, (fun q : Y => R t q) =ᵐ[νY]
              fun q => (ASDGeometry.endTimeSign side) • y (t,q)) →
            (∀ t ∈ W, (fun q : Y => div t q) =ᵐ[νY] fun q => z (t,q)) →
            (∀ t, HasDerivAt a (aDt t) t) → (∀ t, HasDerivAt R (RDt t) t) →
            Continuous aDt → Continuous div →
            (∀ t ∈ Ici entry, ⟪a t, RDt t⟫_ℝ = ⟪aDt t, R t⟫_ℝ) →
            (∀ t ∈ W, gap * ‖a t‖ ^ 2 ≤ ‖R t‖ ^ 2 + ‖div t‖ ^ 2) →
            let trace := fun t => ⟪a t, R t⟫_ℝ
            let cross := fun t => ⟪aDt t, R t⟫_ℝ
            let e := fun t => 2 * ‖a t‖ ^ 2
            let q := fun t => ‖aDt t - R t‖ ^ 2 + ‖div t‖ ^ 2
            let spatialPlusTime := fun t => ‖aDt t‖ ^ 2 + ‖R t‖ ^ 2 + ‖div t‖ ^ 2
            (MemLp x 2 μ ∧ eLpNorm x 2 μ = eLpNorm phys 2 (S.measure.restrict physicalCut)) ∧
            (MemLp xDt 2 μ ∧ eLpNorm xDt 2 μ = eLpNorm physDt 2 (S.measure.restrict physicalCut)) ∧
            (MemLp y 2 μ ∧ eLpNorm y 2 μ = eLpNorm physCurl 2 (S.measure.restrict physicalCut)) ∧
            (MemLp z 2 μ ∧ eLpNorm z 2 μ = eLpNorm physDiv 2 (S.measure.restrict physicalCut)) ∧
            (∫ t in W, ‖a t‖ ^ 2) = (∫ p, ‖x p‖ ^ 2 ∂μ) ∧
            (∫ t in W, ‖aDt t‖ ^ 2) = (∫ p, ‖xDt p‖ ^ 2 ∂μ) ∧
            (∫ t in W, ‖R t‖ ^ 2) = (∫ p, ‖y p‖ ^ 2 ∂μ) ∧
            (∫ t in W, ‖div t‖ ^ 2) = (∫ p, ‖z p‖ ^ 2 ∂μ) ∧
            IntegrableOn trace W ∧ IntegrableOn cross W ∧
            IntegrableOn e W ∧ IntegrableOn q W ∧ IntegrableOn spatialPlusTime W ∧
            Tendsto trace atTop (𝓝 0) ∧ (∫ t in W, cross t) = -(trace entry) / 2 ∧
            (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) + trace entry ∧
            (gap / 2) * (∫ t in W, e t) ≤ (∫ t in W, q t) - trace entry ∧
            (trace entry = 0 →
              (∫ t in W, cross t) = 0 ∧
              (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) ∧
              (gap / 2) * (∫ t in W, e t) ≤ ∫ t in W, q t)) ∧
        (∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
          S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
            (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b)) ∧
        (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M) ∧
        ∀ (side : Bool) (entry : ℝ), 1 ≤ entry →
          let Y := E side
          let νY := baseVol side
          let m := (volume : Measure ℝ).restrict (Ioi entry)
          let physicalCut := {q : P | q ∈ region side ∧ readTime side q ∈ Ioi entry}
          ∀ (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
            (X : Type u) [TopologicalSpace X] (field : X → Lp W 2 (S.measure.restrict physicalCut))
            (profile : X → ℝ × Y → W) (speed : X → ℝ → Lp W 2 νY),
            Continuous field →
            (∀ (x : X) (p : Cyl side), entry < p.2.val →
              profile x (p.2.val, p.1) = field x (cyl side p).val) →
            (∀ x, Continuous (speed x)) →
            (∀ x, ∀ᵐ t ∂m, ∀ᵐ y ∂νY, speed x t y = profile x (t,y)) →
            (∀ x, MemLp (profile x) 2 (m.prod νY) ∧
              eLpNorm (profile x) 2 (m.prod νY) = eLpNorm (field x) 2 (S.measure.restrict physicalCut)) ∧
            ∃ Vphys : X → Lp (Lp W 2 νY) 2 m,
              (∀ x, (fun t => Vphys x t) =ᵐ[m] speed x) ∧
              Continuous Vphys ∧
              (∀ x, ‖Vphys x‖ = ‖field x‖) ∧
              (∀ x y, ‖Vphys x - Vphys y‖ = ‖field x - field y‖)

theorem the_same_original_raw_end_speed_has_its_actual_continuous_physical_slices :
    ExpectedWholeB2501.{u, v} := by
  unfold ExpectedWholeB2501
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hS region readTime hOpen hRegion hTime
  let : MeasurableSpace P := borel P
  obtain ⟨cyl, hCyl, hRead, hMap, hRestricted, hEnergy, hSlabs, hUniform⟩ :=
    OriginalASDRawEndPhysicalRowsSupplyTheirActualSignedTailEnergy.the_same_original_raw_end_physical_rows_supply_their_actual_signed_tail_energy.{u, v}
      S hS region readTime hOpen hRegion hTime
  refine ⟨cyl, hCyl, hRead, hMap, hRestricted, hEnergy, hSlabs, hUniform, ?_⟩
  intro side entry hEntry Y νY m physicalCut W _ _ _ X _ field profile speed
    hField hReadProfile hSpeed hSlice
  let : SFinite νY := by
    dsimp [νY, baseVol]
    infer_instance
  have hCut : Ioi entry ⊆ timeSet := fun _ ht => lt_of_le_of_lt hEntry ht
  obtain ⟨_, _, _, _, _, hRows⟩ :=
    hRestricted side (Ioi entry) measurableSet_Ioi hCut
  have hReadRow (f : P → W) (g : ℝ × Y → W)
      (hf : MemLp f 2 (S.measure.restrict physicalCut))
      (hfg : ∀ p : Cyl side, entry < p.2.val → g (p.2.val, p.1) = f (cyl side p).val) :
      MemLp g 2 (m.prod νY) ∧ eLpNorm g 2 (m.prod νY) =
        eLpNorm f 2 (S.measure.restrict physicalCut) := by
    have hRow := hRows W 2 f g hfg
    exact ⟨hRow.1.mp hf, hRow.2.symm⟩
  have hProfile (x : X) := hReadRow (field x) (profile x) (Lp.memLp (field x)) (hReadProfile x)
  have hSpeedMem (x : X) :=
    memLp_spatial_slices (hProfile x).1 (hSpeed x).aestronglyMeasurable (hSlice x)
  let Vphys (x : X) : Lp (Lp W 2 νY) 2 m := (hSpeedMem x).1.toLp (speed x)
  have hVphys (x : X) : (fun t => Vphys x t) =ᵐ[m] speed x :=
    (hSpeedMem x).1.coeFn_toLp
  have hNorm (x : X) : ‖Vphys x‖ = ‖field x‖ := by
    change ‖(hSpeedMem x).1.toLp (speed x)‖ = ‖field x‖
    rw [Lp.norm_toLp, Lp.norm_def (field x), (hSpeedMem x).2, (hProfile x).2]
  have hDiff (x y : X) : ‖Vphys x - Vphys y‖ = ‖field x - field y‖ := by
    have hReadDiff :=
      hReadRow (fun q => field x q - field y q) (fun p => profile x p - profile y p)
        ((Lp.memLp (field x)).sub (Lp.memLp (field y))) (fun p hp => by
          rw [hReadProfile x p hp, hReadProfile y p hp])
    have hSliceDiff :
        ∀ᵐ t ∂m, (fun q => (speed x t - speed y t) q) =ᵐ[νY]
          fun q => profile x (t, q) - profile y (t, q) := by
      filter_upwards [hSlice x, hSlice y] with t hx hy
      filter_upwards [Lp.coeFn_sub (speed x t) (speed y t), hx, hy] with q hSub hX hY
      exact hSub.trans (congrArg₂ (· - ·) hX hY)
    have hSpeedDiff :=
      memLp_spatial_slices hReadDiff.1
        ((hSpeed x).sub (hSpeed y)).aestronglyMeasurable hSliceDiff
    have hVphysDiff :
        ⇑(Vphys x - Vphys y) =ᵐ[m] speed x - speed y := by
      filter_upwards [Lp.coeFn_sub (Vphys x) (Vphys y), hVphys x, hVphys y]
        with t hSub hX hY
      exact hSub.trans (congrArg₂ (· - ·) hX hY)
    have hFieldDiff :
        ⇑(field x - field y) =ᵐ[S.measure.restrict physicalCut] fun q => field x q - field y q :=
      (Lp.coeFn_sub (field x) (field y)).mono fun q hq => by
        simpa only [Pi.sub_apply] using hq
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hVphysDiff, hSpeedDiff.2, hReadDiff.2,
      eLpNorm_congr_ae hFieldDiff]
  have hContinuous : Continuous Vphys := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [Metric.continuousAt_iff'.mp (hField.continuousAt (x := x)) ε hε]
      with y hy
    simpa only [dist_eq_norm, hDiff] using hy
  exact ⟨hProfile, Vphys, hVphys, hContinuous, hNorm, hDiff⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices
