import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let time ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B1011_BOUNDARY {label} {time}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private theorem cylinder_measurePreserving
    {C P : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure C) (μ : Measure P) (region : Set P) (ho : IsOpen region)
    (cyl : C ≃ₜ region)
    (hmap : Measure.map (fun p => (cyl p).val) m = μ.restrict region) :
    MeasurePreserving cyl m (Measure.comap (Subtype.val : region → P) μ) := by
  let i : region → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hc : Measurable cyl := cyl.continuous.measurable
  refine ⟨hc, hi.map_injective ?_⟩
  change Measure.map i (Measure.map cyl m) = Measure.map i (Measure.comap i μ)
  rw [Measure.map_map hi.measurable hc,
    map_comap_subtype_coe ho.measurableSet μ]
  exact hmap

run_cmd recordBoundary "ACTUAL_PHYSICAL_SUBTYPE_COMAP_END"

private theorem pullback_identity {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (m : Measure X) (v : Lp F 2 m)
    {f : X → X} (hf : MeasurePreserving f m m) (he : f = id) :
    Lp.compMeasurePreserving f hf v = v := by
  subst f
  exact Lp.compMeasurePreserving_id_apply v

private theorem lp_cylinder_equivalence {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Measure X) (μ : Measure Y) (c : X ≃ᵐ Y) (hc : MeasurePreserving c m μ) :
    ∃ U : Lp F 2 μ ≃ₗᵢ[ℝ] Lp F 2 m,
      (∀ v : Lp F 2 μ, (fun x => U v x) =ᵐ[m] fun x => v (c x)) ∧
      (∀ v : Lp F 2 m, (fun y => U.symm v y) =ᵐ[μ] fun y => v (c.symm y)) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hs : MeasurePreserving c.symm μ m := MeasurePreserving.symm c hc
  let f : Lp F 2 μ →ₗᵢ[ℝ] Lp F 2 m := Lp.compMeasurePreservingₗᵢ ℝ c hc
  let g : Lp F 2 m →ₗᵢ[ℝ] Lp F 2 μ := Lp.compMeasurePreservingₗᵢ ℝ c.symm hs
  have hfg : f.toLinearMap.comp g.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving c hc (Lp.compMeasurePreserving c.symm hs v) = v
    rw [← Lp.compMeasurePreserving_comp_apply v hs hc]
    exact pullback_identity m v (hs.comp hc) (funext c.symm_apply_apply)
  have hgf : g.toLinearMap.comp f.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving c.symm hs (Lp.compMeasurePreserving c hc v) = v
    rw [← Lp.compMeasurePreserving_comp_apply v hc hs]
    exact pullback_identity μ v (hc.comp hs) (funext c.apply_symm_apply)
  refine ⟨LinearIsometryEquiv.ofLinearIsometry f g.toLinearMap hfg hgf, ?_, ?_⟩
  · intro v
    exact Lp.coeFn_compMeasurePreserving v hc
  · intro v
    exact Lp.coeFn_compMeasurePreserving v hs

run_cmd recordBoundary "BOTH_EXACT_L2_PULLBACKS_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem actual_end_scalar_color_space_transports_isometrically_with_exact_values :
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
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ U : ∀ e, Lp Color 2 (physVol e) ≃ₗᵢ[ℝ] Lp Color 2 (cylVol e),
          (∀ e (v : Lp Color 2 (physVol e)),
            (fun z => U e v z) =ᵐ[cylVol e] fun z => v (cyl e z)) ∧
          (∀ e (v : Lp Color 2 (cylVol e)),
            (fun q => (U e).symm v q) =ᵐ[physVol e] fun q => v ((cyl e).symm q)) ∧
          (∀ e (T : ASDAdjoint.Section S.bundle), ASDAdjoint.SmoothSection S.bundle S.adjoint T →
            let read := fun q : (region e : Set P) => idColor
              (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val));
            let n := fun q : (region e : Set P) => ‖T q.val‖;
            Continuous read ∧ (∀ q, ‖read q‖ = n q) ∧
            (∀ q, KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (read q) =
              ASDAdjoint.modelMatrix
                (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val))) ∧
            (MemLp read 2 (physVol e) ↔ MemLp n 2 (physVol e)) ∧
            ∀ h : MemLp read 2 (physVol e),
              (fun z => U e (h.toLp read) z) =ᵐ[cylVol e] fun z => read (cyl e z))
:= by
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor
    hS region readTime hOpen hRegion hTime physVol
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  obtain ⟨cyl,hPoint,hRead,hVolume,_,_⟩ :=
    same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue S
      hS region readTime hOpen hRegion hTime
  have hPres (e : Bool) : MeasurePreserving (cyl e) (cylVol e) (physVol e) :=
    cylinder_measurePreserving (cylVol e) S.measure (region e) (hOpen e) (cyl e) (hVolume e)
  have hEach (e : Bool) :=
    lp_cylinder_equivalence (F := Color) (cylVol e) (physVol e) (cyl e).toMeasurableEquiv (hPres e)
  choose U hForward hBackward using hEach
  refine ⟨cyl,hPoint,hRead,hVolume,U,hForward,hBackward,?_⟩
  intro e T hT read n
  let coef := fun q : P => originalActualAdjointEndCoefficient S.bundle e q (T q)
  have hCoefContinuous : Continuous (fun q : region e => coef q.val) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨z,hz,_,hPoint⟩ := (hRegion e q.val).mp q.property
    have hBase : q.val.val ∈ (if e then S.bundle.outer else S.bundle.inner).baseSet := by
      rw [← hPoint]
      let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
      cases e
      · exact S.bundle.inner_end ⟨ep,rfl⟩
      · exact S.bundle.outer_end ⟨ep,rfl⟩
    have hAt := original_actual_adjoint_end_coefficient_smooth
      S.bundle S.adjoint e T hT q.val hBase
    exact hAt.continuousAt.comp continuous_subtype_val.continuousAt
  have hContinuous : Continuous read := idColor.continuous.comp hCoefContinuous
  have hNorm (q : region e) : ‖read q‖ = n q := by
    obtain ⟨z,hz,_,hPoint⟩ := (hRegion e q.val).mp q.property
    change ‖idColor (coef q.val)‖ = ‖T q.val‖
    rw [← hPoint]
    obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value S.bundle e z hz
    exact (idColor.norm_map _).trans ((congrArg norm (hV _)).trans (V.norm_map _))
  have hMatrix (q : region e) :
      SU2HilbertTrace.toMatrix (read q) = ASDAdjoint.modelMatrix (coef q.val) :=
    AdjointModelIdentification.modelIdentification_full_value _
  have hLp : MemLp read 2 (physVol e) ↔ MemLp n 2 (physVol e) := by
    rw [← funext hNorm]
    exact (memLp_norm_iff hContinuous.aestronglyMeasurable).symm
  refine ⟨hContinuous,hNorm,hMatrix,hLp,?_⟩
  intro h
  exact (hForward e (h.toLp read)).trans ((hPres e).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp)

run_cmd recordBoundary "EXACT_ORIGINAL_END_L2_COLOR_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
