import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalSignedScalarProductRowsSupplyTheirActualHalfLineEnergy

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRawEndPhysicalRowsSupplyTheirActualSignedTailEnergy

universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix InnerProductSpace

private theorem ulift_readback {D : Type*} [MeasurableSpace D]
    {F : Type} [NormedAddCommGroup F] (m : Measure D) (f : D → F) :
    (MemLp (fun d => (ULift.up (f d) : ULift.{v, 0} F)) 2 m ↔ MemLp f 2 m) ∧
    eLpNorm (fun d => (ULift.up (f d) : ULift.{v, 0} F)) 2 m = eLpNorm f 2 m := by
  let lift : D → ULift.{v, 0} F := fun d => ULift.up (f d)
  have hDown : Isometry (ULift.down : ULift.{v, 0} F → F) :=
    Isometry.of_dist_eq fun _ _ => rfl
  have hUp : Isometry (ULift.up : F → ULift.{v, 0} F) :=
    Isometry.of_dist_eq fun _ _ => rfl
  have hMeasurable : AEStronglyMeasurable lift m ↔ AEStronglyMeasurable f m :=
    ⟨hDown.continuous.comp_aestronglyMeasurable, hUp.continuous.comp_aestronglyMeasurable⟩
  have hNorm : eLpNorm lift 2 m = eLpNorm f 2 m := by
    by_cases hf : AEStronglyMeasurable f m
    · exact eLpNorm_congr_norm_ae (hMeasurable.mpr hf) hf (Filter.Eventually.of_forall fun _ => rfl)
    · rw [eLpNorm_of_not_aestronglyMeasurable (hf ∘ hMeasurable.mp),
        eLpNorm_of_not_aestronglyMeasurable hf]
  refine ⟨?_, hNorm⟩
  change eLpNorm lift 2 m < ⊤ ↔ eLpNorm f 2 m < ⊤
  rw [hNorm]

def ExpectedWholeB2484 : Prop :=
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
        ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M

theorem the_same_original_raw_end_physical_rows_supply_their_actual_signed_tail_energy :
    ExpectedWholeB2484.{u, v} := by
  unfold ExpectedWholeB2484
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hS region readTime hOpen hRegion hTime
  let : MeasurableSpace P := borel P
  obtain ⟨cyl, hCyl, hRead, hMap, hRestricted, hSlabs, hUniform⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u, v}
      S hS region readTime hOpen hRegion hTime
  refine ⟨cyl, hCyl, hRead, hMap, hRestricted, ?_, hSlabs, hUniform⟩
  intro side entry gap hEntry hGap Y νY W physicalCut μ Ê H L
    phys physDt physCurl physDiv x xDt y z a aDt R RDt div
    hPhys hPhysDt hPhysCurl hPhysDiv hReadRows hA hADt hR hDiv
    hDerivA hDerivR hContinuousADt hContinuousDiv hSymm hCoercive
  have hW : W ⊆ timeSet := fun _ ht => lt_of_le_of_lt hEntry ht
  obtain ⟨_, _, _, _, _, hRows⟩ :=
    hRestricted side W measurableSet_Ioi hW
  -- Lift only each row's codomain so the same chart works at the contract's universe.
  have hRow {F : Type} [NormedAddCommGroup F] (f : P → F) (g : ℝ × Y → F)
      (hf : MemLp f 2 (S.measure.restrict physicalCut))
      (hfg : ∀ p : Cyl side, entry < p.2.val → g (p.2.val, p.1) = f (cyl side p).val) :
      MemLp g 2 μ ∧ eLpNorm g 2 μ = eLpNorm f 2 (S.measure.restrict physicalCut) := by
    have hLift := hRows (ULift.{v, 0} F) 2 (fun q => ULift.up (f q))
      (fun q => ULift.up (g q)) (fun p hp => congrArg ULift.up (hfg p hp))
    have hfLift := ulift_readback.{v} (S.measure.restrict physicalCut) f
    have hgLift := ulift_readback.{v} μ g
    exact ⟨hgLift.1.mp (hLift.1.mp (hfLift.1.mpr hf)),
      hgLift.2.symm.trans (hLift.2.symm.trans hfLift.2)⟩
  have hx := hRow phys x hPhys fun p hp => (hReadRows p hp).1
  have hxDt := hRow physDt xDt hPhysDt fun p hp => (hReadRows p hp).2.1
  have hy := hRow physCurl y hPhysCurl fun p hp => (hReadRows p hp).2.2.1
  have hz := hRow physDiv z hPhysDiv fun p hp => (hReadRows p hp).2.2.2
  have hSign : |ASDGeometry.endTimeSign side| = 1 := by
    cases side <;> norm_num [ASDGeometry.endTimeSign]
  let : SFinite νY := by
    dsimp [νY, baseVol]
    infer_instance
  have hEnergy :=
    OriginalSignedScalarProductRowsSupplyTheirActualHalfLineEnergy.the_same_signed_scalar_product_rows_supply_their_actual_half_line_energy
      Y νY a aDt R RDt div entry gap hGap hDerivA hDerivR hContinuousADt hContinuousDiv
      hSymm hCoercive x xDt y z (ASDGeometry.endTimeSign side) hSign
      hA hADt hR hDiv hx.1 hxDt.1 hy.1 hz.1
  exact ⟨hx, hxDt, hy, hz, hEnergy.2.2.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRawEndPhysicalRowsSupplyTheirActualSignedTailEnergy
