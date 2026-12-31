import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceReciprocalHarmonicFieldsEnterTheActualEndWeakModes
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1377:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1377_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_8cd4e94db529_B1377_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem smoothTensor_scale
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : P → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V (𝓡 4)] {p : ℕ}
    (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
    (F : CovariantSobolev.Tensor (n := 4) (V := V) p)
    (hF : CovariantSobolev.SmoothTensor A F) :
    CovariantSobolev.SmoothTensor A (fun q => a q • F q) := by
  intro q k
  let chart := extChartAt (𝓡 4) q
  let e := trivializationAt A V q
  have haChart : ContDiffOn ℝ ∞ (fun x => a (chart.symm x)) chart.target := by
    exact (ha.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q)).contDiffOn
  refine ((haChart.mono Set.inter_subset_left).smul (hF q k)).congr ?_
  intro x hx
  let y := chart.symm x
  have hy : y ∈ e.baseSet := hx.2
  let L := e.continuousLinearEquivAt ℝ y hy
  change (e ⟨y, (a y • F y) (fun j => chartFrame q x (k j))⟩).2 =
    a y • (e ⟨y, F y (fun j => chartFrame q x (k j))⟩).2
  rw [smul_apply]
  change L (a y • F y (fun j => chartFrame q x (k j))) =
    a y • L (F y (fun j => chartFrame q x (k j)))
  exact map_smul L _ _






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

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_original_reference_field_supplies_its_actual_two_reciprocal_fourier_tails :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions → S.BoundaryIsFlat →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp C 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let I := Set.Ioi (1 : ℝ);
      let Time := ↥I;
      let dt := (volume : Measure ℝ);
      let mt := dt.restrict I;
      let mtSub := dt.comap (Subtype.val : Time → ℝ);
      let V := lp (fun _ : ℕ => ℂ) 2;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let read := fun (e : Bool) (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
        (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
      let Opp := fun e : Bool => -κ e;
      let Test := fun ψ : ℝ → ℝ => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        ∀ v : Tensor, CovariantSobolev.SmoothTensor ad v →
          ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
          (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
          MemLp (fun q : P => ‖φ q • v q 0‖) 2 μ →
        ∃ cylRead : ∀ e, (B e × Time) ≃ₜ (region e : Set P),
          (∀ e (p : B e × Time),
            (((cylRead e p).val : P).val : Completion.Ambient disk) =
              ASDGeometry.openEndMap (d := disk) e
                (p.1.val, ⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
          (∀ e (p : B e × Time), r e (cylRead e p).val = p.2.val) ∧
          (∀ e, Measure.map (fun z : B e × Time => (cylRead e z).val) ((μb e).prod mtSub) =
            μ.restrict (region e)) ∧
          let q := fun e (x : B e) (t : Time) => (cylRead e (x,t)).val;
          ∃ u : Bool → Lp V 2 mt,
            let phys := fun e (t : ℝ) => (Real.exp (Opp e * t) : ℂ) • u e t;
            (∀ e, ∀ᵐ t : Time ∂mtSub, ∀ᵐ x : B e ∂μb e,
              let xy := WithLp.ofLp (readScalar e (u e t.val));
              let z := q e x t;
              xy.1 x = read e z (φ z • v z 0) ∧ xy.2 x = 0) ∧
            (∀ e, ∀ᵐ t : Time ∂mtSub, ∀ᵐ x : B e ∂μb e,
              let xy := WithLp.ofLp (readScalar e (phys e t.val));
              let z := q e x t;
              xy.1 x = read e z (v z 0) ∧ xy.2 x = 0) ∧
            (∀ e (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
              (∫ t : ℝ, b.repr (u e t) j *
                (((freq e j : ℂ)^2 - (Opp e : ℂ)^2) * (ψ t : ℂ) -
                ((deriv (deriv ψ) t : ℝ) : ℂ) +
                (2 * (Opp e : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂mt) = 0) ∧
            ∀ e, ∃ (t₀ : ℝ) (a slope : ℂ) (tail dTail : ℝ → V),
              1 < t₀ ∧ t₀ < 2 ∧ (e = true → a = 0 ∧ slope = 0) ∧
              let cartan := fun t : ℝ => (a + slope * ((t - 1 : ℝ) : ℂ)) • b 0;
              (e = false → ∀ᵐ t : ℝ ∂mt, b.repr (phys e t) 0 = a + slope * ((t - 1 : ℝ) : ℂ)) ∧
              (∀ᵐ t : ℝ ∂(dt.restrict (Set.Ioi t₀)), phys e t = cartan t + tail t) ∧
              (∀ t ≥ t₀, ∀ j : ℕ, b.repr (tail t) j = if freq e j = 0 then 0 else
                (Real.exp (-(freq e j) * (t-t₀)) : ℂ) * b.repr (phys e t₀) j) ∧
              (∀ t > t₀+1, ∀ j : ℕ, b.repr (dTail t) j = -(freq e j : ℂ) * b.repr (tail t) j) ∧
              (∀ t > t₀+1, HasDerivAt tail (dTail t) t) ∧
              (∀ t ≥ t₀, ‖tail t‖ ≤ Real.exp (-γ * (t-t₀)) * ‖phys e t₀‖) ∧
              (∀ t > t₀+1, ‖dTail t‖ ≤ 2 * Real.exp (-(γ/2) * (t-t₀)) * ‖phys e t₀‖) ∧
              MemLp tail 2 (dt.restrict (Set.Ioi 3)) ∧ MemLp dTail 2 (dt.restrict (Set.Ioi 3)) := by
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ ad Adj Tan AdjMap TanMap
    hAdj hTan hGeom hFlat hReg region r hOpen hDisjoint hRegion hTime hν z₀
    Kb B μb EndR EndH H I Time dt mt mtSub V Tensor read Opp Test
    b freq readScalar ι TB hRot hι hPhysical hDiag γ hγ hδ hδγ hFreq0 hGap
    v hv hOrb hHarm hNorm

  obtain ⟨hEndWeight,hWeightSmooth,_,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  obtain ⟨cylRead,hCyl,hReadTime,hMap,U,_,_,hTwoColors,_⟩ :=
    OriginalASDEndScalarComplexificationHasTheActualFourierInput.same_original_physical_end_colors_supply_the_exact_complex_time_l2_input
      S hGeom region r hOpen hRegion hTime V readScalar hRot
  let q (e : Bool) (x : B e) (t : Time) : P := (cylRead e (x,t)).val
  let time (t : Time) : Completion.PositiveTime :=
    ⟨t.val,lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
  have hOff (e : Bool) (x : B e) (t : Time) : off e (x.val,time t) := by
    change ASDGeometry.openEndMap (d := disk) e (x.val,time t) ∉ range (Completion.surfaceMap disk)
    have he : (q e x t).val = ASDGeometry.openEndMap (d := disk) e (x.val,time t) :=
      hCyl e (x,t)
    rw [← he]
    exact (q e x t).property
  have hPoint (e : Bool) (x : B e) (t : Time) :
      ASDGeometry.endPoint G e (x.val,time t) (hOff e x t) = q e x t :=
    Subtype.ext (hCyl e (x,t)).symm
  let physVol (e : Bool) : Measure (region e) :=
    Measure.comap (Subtype.val : region e → P) μ
  have hRegionMeas (e : Bool) : MeasurableSet (region e) := (hOpen e).measurableSet
  have hInc (e : Bool) : MeasurePreserving (Subtype.val : region e → P) (physVol e) (μ.restrict (region e)) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe (hRegionMeas e) μ⟩
  have hPres (e : Bool) : MeasurePreserving (cylRead e) ((μb e).prod mtSub) (physVol e) :=
    cylinder_measurePreserving ((μb e).prod mtSub) μ (region e) (hOpen e) (cylRead e) (hMap e)
  let W : Tensor := fun p => φ p • v p
  have hWSmooth : CovariantSobolev.SmoothTensor ad W := smoothTensor_scale φ hWeightSmooth v hv
  have hSection : ASDAdjoint.SmoothSection E J (fun p => W p 0) :=
    original_smooth_scalar_tensor_has_smooth_native_section E J W hWSmooth
  obtain ⟨_,_,_,_,_,_,_,hActualRead⟩ :=
    OriginalASDScalarEndL2HasItsLiteralBoundaryColors.actual_end_scalar_color_space_transports_isometrically_with_exact_values
      S hGeom region r hOpen hRegion hTime
  let f (e : Bool) (p : region e) : C := read e p.val (φ p.val • v p.val 0)
  have hLp (e : Bool) : MemLp (f e) 2 (physVol e) := by
    have h := (hActualRead e (fun p => W p 0) hSection).2.2.2.1
    have hN := (hNorm.mono_measure (Measure.restrict_le_self (s := region e))).comp_measurePreserving (hInc e)
    exact h.mpr hN
  let y (e : Bool) : WithLp 2 (Lp C 2 (physVol e) × Lp C 2 (physVol e)) :=
    WithLp.toLp 2 ((hLp e).toLp (f e), 0)
  let u : Bool → Lp V 2 mt := fun e => U e (y e)
  let phys (e : Bool) (t : ℝ) : V := (Real.exp (Opp e * t) : ℂ) • u e t
  letI : SigmaFinite mtSub := SigmaFinite.of_map mtSub measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)
  have hWeighted (e : Bool) : ∀ᵐ t : Time ∂mtSub, ∀ᵐ x : B e ∂μb e,
      let xy := WithLp.ofLp (readScalar e (u e t.val))
      let z := q e x t
      xy.1 x = read e z (φ z • v z 0) ∧ xy.2 x = 0 := by
    letI : IsFiniteMeasure (μb e) := patchedConeMeasure_isFinite (Kb e) hν
    have hF := (hPres e).quasiMeasurePreserving.ae_eq_comp (hLp e).coeFn_toLp
    have hZ := (hPres e).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_zero (E := C) (p := 2) (μ := physVol e))
    have swap := Measure.measurePreserving_swap (μ := mtSub) (ν := μb e)
    have hF' := Measure.ae_ae_of_ae_prod (swap.quasiMeasurePreserving.tendsto_ae hF)
    have hZ' := Measure.ae_ae_of_ae_prod (swap.quasiMeasurePreserving.tendsto_ae hZ)
    filter_upwards [hTwoColors e (y e),hF',hZ'] with t hPair hFt hZt
    filter_upwards [hPair,hFt,hZt] with x hPairx hx hz
    exact ⟨hPairx.1.trans hx,hPairx.2.trans hz⟩
  have hScale (e : Bool) (p : P) (hp : p ∈ region e) (c : ℝ) (a : Adj p) :
      read e p (c • a) = c • read e p a := by
    obtain ⟨z,hz,_,rfl⟩ := (hRegion e p).mp hp
    obtain ⟨F,hF⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e z hz
    dsimp only [read]
    rw [hF (c • a),hF a,map_smul,map_smul]
  have hWeight (e : Bool) (x : B e) (t : Time) :
      φ (q e x t) = Real.exp (-Opp e * t.val) := by
    have h := hEndWeight.1.2.2.2 e (x.val,time t) t.property (hOff e x t)
    rw [hPoint e x t] at h
    cases e
    · simpa [φ,Opp,κ,time] using h
    · simpa [φ,Opp,κ,time] using h
  have hUnweighted (e : Bool) : ∀ᵐ t : Time ∂mtSub, ∀ᵐ x : B e ∂μb e,
      let xy := WithLp.ofLp (readScalar e (phys e t.val))
      let z := q e x t
      xy.1 x = read e z (v z 0) ∧ xy.2 x = 0 := by
    filter_upwards [hWeighted e] with t ht
    let a := Real.exp (Opp e * t.val)
    let ss := WithLp.ofLp (readScalar e (u e t.val))
    have hR : WithLp.ofLp (readScalar e (phys e t.val)) = (a • ss.1, a • ss.2) := by
      change WithLp.ofLp (readScalar e ((a : ℂ) • u e t.val)) = _
      have hReal : (a : ℂ) • u e t.val = a • u e t.val :=
        IsScalarTower.algebraMap_smul ℂ a (u e t.val)
      rw [hReal,map_smul,WithLp.ofLp_smul]
      rfl
    rw [hR]
    filter_upwards [ht, Lp.coeFn_smul a ss.1, Lp.coeFn_smul a ss.2] with x hx h₁ h₂
    change ss.1 x = read e (q e x t) (φ (q e x t) • v (q e x t) 0) ∧ ss.2 x = 0 at hx
    change (a • ss.1) x = _ ∧ (a • ss.2) x = _
    have hFactor : a * φ (q e x t) = 1 := by
      change Real.exp (Opp e * t.val) * φ (q e x t) = 1
      rw [hWeight e x t,show -Opp e * t.val = -(Opp e * t.val) by ring,← Real.exp_add]
      simp
    refine ⟨?_,?_⟩
    · change (a • ss.1) x = read e (q e x t) (v (q e x t) 0)
      calc
        _ = a • ss.1 x := h₁
        _ = (a * φ (q e x t)) • read e (q e x t) (v (q e x t) 0) := by
          rw [hx.1,hScale e _ (cylRead e (x,t)).property,smul_smul]
        _ = _ := by rw [hFactor,one_smul]
    · change (a • ss.2) x = 0
      rw [show (a • ss.2) x = a • ss.2 x from h₂,hx.2,smul_zero]
  run_tac liftM (recordBoundary "LITERAL_WEIGHTED_AND_UNWEIGHTED_COLORS")
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  have hCompactCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan
  have hStrips :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_smooth_scalar_has_its_native_h2_tests_on_every_physical_end_strip
      S hGeom hAdj hTan ⟨hCompactCore,hReg⟩ region r hOpen hDisjoint hRegion hTime
  have hLocalCore (e : Bool) (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
      ∃ (A L : ℝ) (core : Core), 1 < A ∧ A ≤ a ∧ b ≤ L ∧
        (∀ (x : B e) (t : Time), t.val ∉ Icc A L → core.val.val (q e x t) 0 = 0) ∧
        ∀ (x : B e) (t : Time), t.val ∈ Ioo a b →
          core.val.val (q e x t) 0 = φ (q e x t) • v (q e x t) 0 := by
    obtain ⟨A,L,_,hA,hAa,hbL,_,_,_,_,_,hGen⟩ := hStrips e a b ha hab
    obtain ⟨core,_,hCore⟩ := hGen v hv hOrb
    refine ⟨A,L,core,hA,hAa.le,hbL.le,?_,?_⟩
    · intro x t ht
      have h := (hCore (x.val,time t) (hOff e x t)).1 ht
      rw [hPoint e x t] at h
      exact congrArg (fun F => F 0) h
    · intro x t ht
      have h := (hCore (x.val,time t) (hOff e x t)).2 ⟨ht.1.le,ht.2.le⟩
      rw [hPoint e x t] at h
      exact congrArg (fun F => F 0) h
  have hMode (e : Bool) (j : ℕ) (ψ : ℝ → ℝ) (hψ : Test ψ) :
      (∫ t : ℝ, b.repr (u e t) j *
        (((freq e j : ℂ)^2 - (Opp e : ℂ)^2) * (ψ t : ℂ) -
          ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (Opp e : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂mt) = 0 := by
    exact OriginalASDReferenceReciprocalHarmonicFieldsEnterTheActualEndWeakModes.the_same_original_reference_harmonic_field_satisfies_every_reciprocal_end_mode
      S hGeom hReg e (region e) (hOpen e) (hRegion e) hν (z₀ e) (ι e) (hι e) hFlat
      b (freq e) (readScalar e) (hRot e) (TB e) (hPhysical e) (hDiag e) v hv hHarm
      (cylRead e) (hCyl e) (hMap e) (hLocalCore e) (u e) (hWeighted e) j ψ hψ
  run_tac liftM (recordBoundary "SAME_FIELD_WEAK_MODES")
  refine ⟨cylRead,hCyl,hReadTime,hMap,u,hWeighted,hUnweighted,hMode,?_⟩
  intro e
  have hNonneg : 0 ≤ Opp e := by cases e <;> simp [Opp,κ,hδ.le]
  have hLt : Opp e < γ := by cases e <;> simp [Opp,κ,hγ,hδγ]
  have hOut : e = true → Opp e = 0 := by rintro rfl; simp [Opp,κ]
  have hIn : e = false → 0 < Opp e ∧ freq e 0 = 0 := by
    rintro rfl
    simpa [Opp,κ] using And.intro hδ hFreq0
  exact OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail.the_same_reciprocal_end_modes_have_the_actual_affine_cartan_part_and_strong_decaying_tail
    V b (freq e) e (Opp e) γ hNonneg hγ hLt hOut hIn (hGap e) (u e) (hMode e)

run_cmd recordBoundary "ACTUAL_BOTH_PHYSICAL_FOURIER_TAILS"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails
