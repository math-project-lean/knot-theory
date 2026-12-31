import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails
import KnotHolonomy.ProofExecution20261113.OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualGlobalW2pEstimate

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanCorrectedEndTailsGiveGlobalNativeEnergyInputs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1390:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b9d94be3e8ae_B1390_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open CovariantSobolev

elab "compactScalar1390%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "cutoff_mul_is_smooth")

private abbrev TimeTail := ↥(Ioi (1 : ℝ))

private theorem same_cylinder_restricted_to_time_slice {B P : Type*}
    [MeasurableSpace B] [MeasurableSpace P] (m : Measure B) [SFinite m]
    (μ : Measure P) (reg : Set P) (p : B × TimeTail → P) (hp : Measurable p)
    (r : P → ℝ) (hr : Measurable r) (hrp : ∀ z, r (p z) = z.2.val)
    (hmap : Measure.map p (m.prod ((volume : Measure ℝ).comap (Subtype.val : TimeTail → ℝ))) = μ.restrict reg)
    (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Ioi (1 : ℝ)) :
    let sub : TimeTail → ℝ := Subtype.val;
    let ν := (m.prod ((volume : Measure ℝ).comap sub)).restrict (univ ×ˢ (sub ⁻¹' s));
    Measure.map p ν = μ.restrict (reg ∩ r ⁻¹' s) ∧
    MeasurePreserving (Prod.map id sub) ν (m.prod ((volume : Measure ℝ).restrict s)) := by
  intro sub ν
  let dt := (volume : Measure ℝ)
  let tm := dt.comap sub
  have hs₀ : Measurable sub := measurable_subtype_coe
  have htm : Measure.map sub tm = dt.restrict (Ioi 1) := map_comap_subtype_coe measurableSet_Ioi dt
  let : SigmaFinite tm := SigmaFinite.of_map tm hs₀.aemeasurable (by rw [htm]; infer_instance)
  have htm' : Measure.map sub (tm.restrict (sub ⁻¹' s)) = dt.restrict s := by
    rw [← Measure.restrict_map hs₀ hs,htm,Measure.restrict_restrict_of_subset hsub]
  constructor
  · have hpre : p ⁻¹' (r ⁻¹' s) = univ ×ˢ (sub ⁻¹' s) := by
      ext z
      simp only [Set.mem_preimage,hrp,Set.mem_prod,Set.mem_univ,true_and,sub]
    change Measure.map p ((m.prod tm).restrict (univ ×ˢ (sub ⁻¹' s))) = _
    rw [← hpre,← Measure.restrict_map hp (hr hs),hmap,Measure.restrict_restrict (hr hs),inter_comm]
  · refine ⟨measurable_id.prodMap hs₀,?_⟩
    change Measure.map (Prod.map id sub) ((m.prod tm).restrict (univ ×ˢ (sub ⁻¹' s))) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ,← Measure.map_prod_map _ _ measurable_id hs₀,
      Measure.map_id,htm']

private theorem transfer_memLp_through_embedding {B P F : Type*} [MeasurableSpace B] [MeasurableSpace P]
    [NormedAddCommGroup F] (μ : Measure P) (T : Set P)
    (p : B → P) (hp : MeasurableEmbedding p) (ν : Measure B)
    (hmap : Measure.map p ν = μ.restrict T) (f : P → F) (g : B → F)
    (hg : MemLp g 2 ν) (hRead : g =ᵐ[ν] f ∘ p) : MemLp f 2 (μ.restrict T) := by
  rw [← hmap,hp.memLp_map_measure_iff]
  exact hg.ae_eq hRead

run_cmd recordBoundary "EXACT_PHYSICAL_PRODUCT_MEASURE_ON_EVERY_MEASURABLE_TIME_SLICE"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_actual_two_end_tails_and_compact_middle_supply_the_global_corrected_scalar_and_native_time_speed :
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
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
  let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
  let I := Set.Ioi (1 : ℝ);
  let Time := ↥I;
  let pos := fun (t : Time) =>
    (⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩ : Completion.PositiveTime);
  let read := fun (e : Bool) (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
    (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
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
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
  let dt := (volume : Measure ℝ);
  let mtSub := dt.comap (Subtype.val : Time → ℝ);
  ∀ (cylRead : ∀ e, (B e × Time) ≃ₜ (region e : Set P))
    (hCyl : ∀ e (p : B e × Time),
      (((cylRead e p).val : P).val : Completion.Ambient disk) =
        ASDGeometry.openEndMap (d := disk) e (p.1.val, pos p.2)),
    (∀ e (p : B e × Time), r e (cylRead e p).val = p.2.val) →
    (∀ e, Measure.map (fun z : B e × Time => (cylRead e z).val) ((μb e).prod mtSub) =
      μ.restrict (region e)) →
    let hOff := fun (e : Bool) (y : B e) (t : Time) =>
      show off e (y.val,pos t) from by
        change ASDGeometry.openEndMap (d := disk) e (y.val,pos t) ∉ Set.range (Completion.surfaceMap disk)
        rw [← hCyl e (y,t)]
        exact (cylRead e (y,t)).val.property;
    let p := fun (e : Bool) (y : B e) (t : Time) =>
      ASDGeometry.endPoint G e (y.val,pos t) (hOff e y t);
    let τ := fun (e : Bool) (y : B e) (t : Time) =>
      ASDGeometry.endVector G e (y.val,pos t) (hOff e y t) (0,1);
    let color := FixedCone.referenceColor;
    ∀ (v ζ : Tensor),
      CovariantSobolev.SmoothTensor ad v → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
      (∀ q ∈ region false, ‖ζ q 0‖ ≤ 1) →
    let F := fun (e : Bool) (z : B e × ℝ) =>
      if ht : z.2 ∈ I then
        let q := p e z.1 ⟨z.2,ht⟩;
        read e q (v q 0)
      else 0;
    let dF := fun (e : Bool) (z : B e × ℝ) =>
      if ht : z.2 ∈ I then
        let q := p e z.1 ⟨z.2,ht⟩;
        read e q (Dref.val (fun x => v x 0) q (τ e z.1 ⟨z.2,ht⟩))
      else 0;
    ∀ c : ℝ,
    let step : Bool → ℝ → P → ℝ := by
      classical
      exact fun e a q =>
        if q ∈ region e then Real.smoothTransition (r e q - a) else 0;
    let cR : Tensor := fun q => step false 2 q • ζ q;
    let V := v - c • cR;
    let zero := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) T (0 : ℕ);
    MemLp (zero cR) ∞ μ →
    let ce := fun e : Bool => if e then (0 : ℝ) else c;
    (∀ e (y : B e) (t : Time),
      ‖dF e (y,t.val)‖ = ‖Dref.val (fun x => v x 0) (p e y t) (τ e y t)‖ ∧
      ‖F e (y,t.val) - ce e • color‖ =
        ‖v (p e y t) 0 - ce e • ζ (p e y t) 0‖) →
    (∀ e,
      let m := (μb e).prod (dt.restrict (Set.Ioi (3 : ℝ)));
      MemLp (fun z : B e × ℝ => F e z - ce e • color) 2 m ∧ MemLp (dF e) 2 m) →
    v = (fun q => V q + c • (step false 2 q • ζ q)) ∧
    (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) ∧ MemLp (zero V) 2 μ ∧
    ∃ speed : P → ℝ,
      (∀ q, 0 ≤ speed q) ∧ MemLp speed 2 μ ∧
      (∀ e (z : cyl) (hz : off e z), 3 < z.2.val →
        let q := ASDGeometry.endPoint G e z hz;
        speed q = ‖Dref.val (fun p => v p 0) q (ASDGeometry.endVector G e z hz (0,1))‖) ∧
      ∀ q, (∀ e, ¬ (q ∈ region e ∧ 3 < r e q)) → speed q = 0 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref cyl off C idColor Tensor Kb B μb I Time pos read μ ad Adj Tan AdjMap TanMap
    hAdj hTan hGeom region r hOpen hDisj hRegion hTime hClockMeas dt mtSub cylRead hCyl hClock hPush
    hOff p τ color v ζ hv hvOrb hζ F dF c step cR V zero hCartanTop ce hNorms hTails
  let b := ASDDomains.coefficientBasis
  have hRecorded (T : Tensor) : zero T = CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T :=
    original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref T
  have hZeroCFC (T : Tensor) (q : P) :
      zero T q = CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q) := by
    rw [hRecorded]
    simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    rfl
  have hZeroNorm (T : Tensor) (q : P) : ‖zero T q‖ = ‖T q 0‖ := by
    rw [hZeroCFC]
    exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (T q)
  have hZeroSub (q : P) : zero V q = zero v q - c • zero cR q := by
    rw [hZeroCFC,hZeroCFC,hZeroCFC]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q - c • cR q) = _
    rw [map_sub,map_smul]
  have hZeroVmeas : Measurable (zero v) := by
    have hm : @Measurable P (JetValue 0 0) (borel P) (borel (JetValue 0 0)) (zero v) := by
      rw [hRecorded]
      exact original_scalar_metric_readout_measurable E J hAdj g v hv
    change @Measurable P (JetValue 0 0) (borel P) _ (zero v)
    rw [BorelSpace.measurable_eq (α := JetValue 0 0)]
    exact hm
  have hZeroMeas : AEStronglyMeasurable (zero V) μ :=
    (hZeroVmeas.aestronglyMeasurable.sub (hCartanTop.aestronglyMeasurable.const_smul c)).congr
      (ae_of_all _ fun q => (hZeroSub q).symm)
  refine ⟨?_,fun q hq => (hZeroNorm ζ q).trans_le (hζ q hq),?_⟩
  · funext q
    change v q = v q - c • (step false 2 q • ζ q) + c • (step false 2 q • ζ q)
    abel
  let tailSet (e : Bool) := region e ∩ r e ⁻¹' Ioi (3 : ℝ)
  let mid := (tailSet false ∪ tailSet true)ᶜ
  have htMeas (e : Bool) : MeasurableSet (tailSet e) := (hOpen e).measurableSet.inter (hClockMeas e measurableSet_Ioi)
  have hmMeas : MeasurableSet mid := ((htMeas false).union (htMeas true)).compl
  have htDisj : Disjoint (tailSet false) (tailSet true) := hDisj.mono inter_subset_left inter_subset_left
  let Cval (e : Bool) (z : B e × Time) : P := (cylRead e z).val
  let nativeSide (e : Bool) (z : B e × Time) : B e × ℝ := (z.1,z.2.val)
  let sliceMeas (e : Bool) (s : Set ℝ) := ((μb e).prod mtSub).restrict
    (univ ×ˢ ((Subtype.val : Time → ℝ) ⁻¹' s))
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  have hμb (e : Bool) : IsFiniteMeasure (μb e) := patchedConeMeasure_isFinite (Kb e) hν
  have hEmb (e : Bool) : MeasurableEmbedding (Cval e) :=
    (MeasurableEmbedding.subtype_coe (hOpen e).measurableSet).comp (cylRead e).measurableEmbedding
  have hMaps (e : Bool) (s : Set ℝ) (hs : MeasurableSet s) (hSubset : s ⊆ I) :
      Measure.map (Cval e) (sliceMeas e s) = μ.restrict (region e ∩ r e ⁻¹' s) ∧
      MeasurePreserving (nativeSide e) (sliceMeas e s) ((μb e).prod (dt.restrict s)) := by
    letI : IsFiniteMeasure (μb e) := hμb e
    exact same_cylinder_restricted_to_time_slice (μb e) μ (region e) (Cval e) (hEmb e).measurable
      (r e) (hClockMeas e) (hClock e) (hPush e) s hs hSubset
  let νTail (e : Bool) := sliceMeas e (Ioi (3 : ℝ))
  have hTailMaps (e : Bool) :
      Measure.map (Cval e) (νTail e) = μ.restrict (tailSet e) ∧
      MeasurePreserving (nativeSide e) (νTail e) ((μb e).prod (dt.restrict (Ioi (3 : ℝ)))) :=
    hMaps e _ measurableSet_Ioi (fun q hq => (by norm_num : (1 : ℝ) < 3).trans hq)
  have hTae (e : Bool) : ∀ᵐ z : B e × Time ∂νTail e, 3 < z.2.val :=
    ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_Ioi.preimage measurable_subtype_coe))
      |>.mono fun _ hz => hz.2
  have hpEq (e : Bool) (y : B e) (t : Time) : p e y t = Cval e (y,t) := by
    apply Subtype.ext
    exact (hCyl e (y,t)).symm
  have hTailAt (e : Bool) (y : B e) (t : Time) (ht : 3 < t.val) : Cval e (y,t) ∈ tailSet e := by
    refine ⟨(cylRead e (y,t)).property,?_⟩
    change 3 < r e (Cval e (y,t))
    rw [show r e (Cval e (y,t)) = t.val from hClock e (y,t)]
    exact ht
  have hCorrected (e : Bool) (y : B e) (t : Time) (ht : 3 < t.val) :
      ‖zero V (Cval e (y,t))‖ = ‖F e (y,t.val) - ce e • color‖ := by
    rw [← hpEq e y t,hZeroNorm,(hNorms e y t).2]
    let q := p e y t
    change ‖v q 0 - c • (step false 2 q • ζ q 0)‖ = ‖v q 0 - ce e • ζ q 0‖
    have hClock' : r e q = t.val := hTime e (y.val,pos t) (hOff e y t) t.property
    have hq : q ∈ region e := by
      change p e y t ∈ region e
      rw [hpEq]
      exact (cylRead e (y,t)).property
    cases e
    · have hOne : step false 2 q = 1 := by
        change (if q ∈ region false then Real.smoothTransition (r false q-2) else 0) = 1
        rw [ite_eq_left hq,hClock']
        exact Real.smoothTransition.one_of_one_le (by linarith)
      have hc : ce false = c := rfl
      rw [hOne,one_smul,hc]
    · have hOff : q ∉ region false := fun h => Set.disjoint_left.mp hDisj h hq
      have hz : step false 2 q = 0 := ite_eq_right hOff
      have hc : ce true = 0 := rfl
      simp only [hz,zero_smul,smul_zero,hc]
  have hZTail (e : Bool) : MemLp (zero V) 2 (μ.restrict (tailSet e)) := by
    have hZ : MemLp (fun q => ‖zero V q‖) 2 (μ.restrict (tailSet e)) := by
      have hComp := ((hTails e).1.norm).comp_measurePreserving (hTailMaps e).2
      apply transfer_memLp_through_embedding μ (tailSet e) (Cval e) (hEmb e) (νTail e) (hTailMaps e).1
        (fun q => ‖zero V q‖) _ hComp
      filter_upwards [hTae e] with z hz
      exact (hCorrected e z.1 z.2 hz).symm
    apply hZ.of_le (hZeroMeas.mono_measure Measure.restrict_le_self)
    exact ae_of_all _ fun q => by rw [Real.norm_of_nonneg (norm_nonneg (zero V q))]
  run_tac liftM (recordBoundary "ACTUAL_TWO_CORRECTED_PHYSICAL_TAILS_HAVE_NATIVE_ZEROTH_L2")
  obtain ⟨Λ,_hAnchor,_hΛ,hCut,hχ,_hEventually,_hUniform,hAmbient,_hCartan⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hGeom region r hOpen hDisj hRegion hTime
  let a₀ : ℝ := 3 + ((0 : ℕ) : ℝ)
  let χA (q : Completion.Ambient disk) := 1 - Λ false a₀ q - Λ true a₀ q
  obtain ⟨hχSmooth,hχCompact,hχLift,_hχDerivative,_hχBand⟩ := hAmbient 0
  have ha₀ : 1 < a₀ := by norm_num [a₀]
  have hCutZero (e : Bool) (q : P) (hq : q ∉ region e) : Λ e a₀ q.val = 0 := by
    exact image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ e a₀ p.val) fun hs =>
      hq ((hCut e a₀ ha₀).2.1 hs)
  have hχOne (q : P) (hq : q ∈ mid) : χA q.val = 1 := by
    have ha : a₀ = 3 := by norm_num [a₀]
    by_cases hf : q ∈ region false
    · have hle : r false q ≤ a₀ := le_of_not_gt fun h => by
        apply hq
        refine Or.inl ⟨hf,?_⟩
        change 3 < r false q
        rwa [← ha]
      exact (hχ 0).2.2.1 false q hf hle
    · by_cases ht : q ∈ region true
      · have hle : r true q ≤ a₀ := le_of_not_gt fun h => by
          apply hq
          refine Or.inr ⟨ht,?_⟩
          change 3 < r true q
          rwa [← ha]
        exact (hχ 0).2.2.1 true q ht hle
      · change 1 - Λ false a₀ q.val - Λ true a₀ q.val = 1
        rw [hCutZero false q hf,hCutZero true q ht,sub_zero,sub_zero]
  let Wmid : Tensor := fun q => χA q.val • v q
  have hWend : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => χA q.val) :=
    hχSmooth.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hWSmooth : CovariantSobolev.SmoothTensor ad Wmid :=
    (compactScalar1390%) S (fun q : P => χA q.val) v hWend hv
  have hWOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 Wmid := by
    intro s
    let Chart := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν Chart.chart
    let ψ := ASDGeometry.uniformizingMap G ν Chart.chart
    obtain ⟨θ,hθ,hθRead,hθDeck⟩ := hvOrb s
    obtain ⟨hΛSmooth,hΛDeck⟩ := hχLift s
    refine ⟨fun x => (χA (ψ x)) • θ x,hΛSmooth.smul hθ,?_,?_⟩
    · intro z y
      let q := ASDAdjoint.coverPoint ν Chart.chart z
      change χA q.val • θ z.val y = Chart.fiberIsometry z
        (χA q.val • v q (fun i => ASDAdjoint.coverTangent ν Chart.chart z (y i)))
      rw [map_smul,hθRead z y]
    · intro j x hx y
      have hχValue : χA (ψ (ASDAdjoint.deckCoordinates ν j x)) = χA (ψ x) := hΛDeck j hx
      change χA (ψ (ASDAdjoint.deckCoordinates ν j x)) •
        θ (ASDAdjoint.deckCoordinates ν j x)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) x (y i)) =
        Chart.isotropy j (χA (ψ x) • θ x y)
      rw [hχValue,hθDeck j x hx y,map_smul]
  have hWoutside (q : P) (hq : q.val ∉ tsupport χA) : Wmid q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro y
    change χA q.val • v q y = 0
    rw [image_eq_zero_of_notMem_tsupport hq,zero_smul]
  obtain ⟨core,hCore⟩ :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan Wmid (tsupport χA) hχCompact hWoutside hWSmooth hWOrb
  have hCoreL2 : MemLp (zero Wmid) 2 μ := by
    rw [← hCore]
    exact core.val.property.2 (0 : Fin 3)
  have hVmid : MemLp (zero v) 2 (μ.restrict mid) := by
    apply (hCoreL2.restrict mid).ae_eq
    filter_upwards [ae_restrict_mem (μ := μ) hmMeas] with q hq
    change zero Wmid q = zero v q
    have hEq : Wmid q = v q := by
      apply ContinuousMultilinearMap.ext
      intro y
      change χA q.val • v q y = v q y
      rw [hχOne q hq,one_smul]
    rw [hZeroCFC,hZeroCFC,hEq]
  let window := Ioc (2 : ℝ) 3
  let band := region false ∩ r false ⁻¹' window
  have hWindow : window ⊆ I := fun t ht => (by norm_num : (1 : ℝ) < 2).trans ht.1
  have hBandMeas : MeasurableSet band := (hOpen false).measurableSet.inter (hClockMeas false measurableSet_Ioc)
  have hBandMap := hMaps false window measurableSet_Ioc hWindow
  have hBandFinite : IsFiniteMeasure (μ.restrict band) := by
    letI : IsFiniteMeasure (dt.restrict window) := ⟨by
      change (volume : Measure ℝ).restrict (Ioc (2 : ℝ) 3) univ < (⊤ : ℝ≥0∞)
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    letI : IsFiniteMeasure (μb false) := hμb false
    refine ⟨?_⟩
    calc
      (μ.restrict band) univ = (sliceMeas false window) univ := by
        rw [← hBandMap.1,Measure.map_apply (hEmb false).measurable MeasurableSet.univ,preimage_univ]
      _ = ((μb false).prod (dt.restrict window)) univ := by
        rw [← (hBandMap.2).map_eq,Measure.map_apply (hBandMap.2).measurable MeasurableSet.univ,preimage_univ]
      _ < (⊤ : ℝ≥0∞) := measure_lt_top _ _
  have hCRmid : MemLp (zero cR) 2 (μ.restrict mid) := by
    letI : IsFiniteMeasure (μ.restrict band) := hBandFinite
    have hInBand : MemLp (zero cR) 2 (μ.restrict band) := (hCartanTop.restrict band).mono_exponent le_top
    have hCutCartan : MemLp (band.indicator (zero cR)) 2 μ :=
      (memLp_indicator_iff_restrict hBandMeas).mpr hInBand
    apply (hCutCartan.restrict mid).ae_eq
    filter_upwards [ae_restrict_mem (μ := μ) hmMeas] with q hq
    by_cases hBand : q ∈ band
    · exact indicator_of_mem hBand _
    · have hstep : step false 2 q = 0 := by
        by_cases hr : q ∈ region false
        · have hhigh : r false q ≤ 3 := le_of_not_gt fun h => hq (Or.inl ⟨hr,h⟩)
          have hlow : r false q ≤ 2 := le_of_not_gt fun h => hBand ⟨hr,h,hhigh⟩
          change (if q ∈ region false then Real.smoothTransition (r false q-2) else 0) = 0
          rw [ite_eq_left hr,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlow)]
        · exact ite_eq_right hr
      have hzero : zero cR q = 0 := by
        apply norm_eq_zero.mp
        rw [hZeroNorm]
        change ‖step false 2 q • ζ q 0‖ = 0
        rw [hstep,zero_smul,norm_zero]
      change band.indicator (zero cR) q = zero cR q
      rw [indicator_of_notMem hBand,hzero]
  have hZmid : MemLp (zero V) 2 (μ.restrict mid) :=
    (hVmid.sub (hCRmid.const_smul c)).ae_eq (ae_of_all _ fun q => (hZeroSub q).symm)
  have hZall : MemLp (zero V) 2 μ := by
    have hf := (memLp_indicator_iff_restrict (htMeas false)).mpr (hZTail false)
    have ht := (memLp_indicator_iff_restrict (htMeas true)).mpr (hZTail true)
    have hm := (memLp_indicator_iff_restrict hmMeas).mpr hZmid
    apply (hf.add (ht.add hm)).ae_eq
    apply ae_of_all
    intro q
    change (tailSet false).indicator (zero V) q + ((tailSet true).indicator (zero V) q +
      mid.indicator (zero V) q) = zero V q
    by_cases hF : q ∈ tailSet false
    · have hT : q ∉ tailSet true := fun h => Set.disjoint_left.mp htDisj hF h
      have hM : q ∉ mid := fun h => h (Or.inl hF)
      rw [indicator_of_mem hF,indicator_of_notMem hT,indicator_of_notMem hM,add_zero,add_zero]
    · by_cases hT : q ∈ tailSet true
      · have hM : q ∉ mid := fun h => h (Or.inr hT)
        rw [indicator_of_notMem hF,indicator_of_mem hT,indicator_of_notMem hM,add_zero,zero_add]
      · have hM : q ∈ mid := fun h => h.elim hF hT
        rw [indicator_of_notMem hF,indicator_of_notMem hT,indicator_of_mem hM,zero_add,zero_add]
  run_tac liftM (recordBoundary "SAME_FULL_AXIS_COMPACT_MIDDLE_AND_FINITE_CARTAN_TRANSITION")
  refine ⟨hZall,?_⟩
  let speedAt (e : Bool) (q : P) : ℝ := if hq : q ∈ tailSet e then
    ‖dF e (nativeSide e ((cylRead e).symm ⟨q,hq.1⟩))‖ else 0
  have hSpeedAt (e : Bool) (y : B e) (t : Time) (ht : 3 < t.val) :
      speedAt e (Cval e (y,t)) = ‖dF e (y,t.val)‖ := by
    unfold speedAt
    rw [dite_eq_left (hTailAt e y t ht)]
    have hArg : (⟨Cval e (y,t),(hTailAt e y t ht).1⟩ : region e) = cylRead e (y,t) :=
      Subtype.ext rfl
    rw [hArg,(cylRead e).symm_apply_apply] <;> rfl
  have hSpeedSide (e : Bool) : MemLp (speedAt e) 2 μ := by
    have hComp := ((hTails e).2.norm).comp_measurePreserving (hTailMaps e).2
    have hMem := transfer_memLp_through_embedding μ (tailSet e) (Cval e) (hEmb e) (νTail e) (hTailMaps e).1
      (speedAt e) _ hComp (by
        filter_upwards [hTae e] with z hz
        exact (hSpeedAt e z.1 z.2 hz).symm)
    have hEq : (tailSet e).indicator (speedAt e) = speedAt e := by
      funext q
      by_cases hq : q ∈ tailSet e
      · exact indicator_of_mem hq _
      · rw [indicator_of_notMem hq]
        unfold speedAt
        rw [dite_eq_right hq]
    rw [← hEq]
    exact (memLp_indicator_iff_restrict (htMeas e)).mpr hMem
  let speed (q : P) := speedAt false q + speedAt true q
  have hSpeedNonneg (e : Bool) (q : P) : 0 ≤ speedAt e q := by
    change 0 ≤ (if hq : q ∈ tailSet e then
      ‖dF e (nativeSide e ((cylRead e).symm ⟨q,hq.1⟩))‖ else 0)
    split
    · exact norm_nonneg _
    · exact le_rfl
  refine ⟨speed,fun q => add_nonneg (hSpeedNonneg false q) (hSpeedNonneg true q),
    (hSpeedSide false).add (hSpeedSide true),?_,?_⟩
  · intro e z hz ht
    rcases z with ⟨y,⟨t,htPos⟩⟩
    let bdy : B e := ASDGeometry.endBoundaryPoint G e (y,⟨t,htPos⟩) hz
    let tm : Time := ⟨t,(by norm_num : (1 : ℝ) < 3).trans ht⟩
    let q := p e bdy tm
    have hQ : q = Cval e (bdy,tm) := hpEq e bdy tm
    have hHere : q ∈ tailSet e := hQ.symm ▸ hTailAt e bdy tm ht
    have hS : speedAt e q = ‖dF e (bdy,tm.val)‖ := hQ.symm ▸ hSpeedAt e bdy tm ht
    have hN := (hNorms e bdy tm).1
    change speed q = ‖Dref.val (fun p => v p 0) q (τ e bdy tm)‖
    change speedAt false q + speedAt true q = _
    cases e
    · have hOther : q ∉ tailSet true := fun h => Set.disjoint_left.mp htDisj hHere h
      have h0 : speedAt true q = 0 := dite_eq_right hOther
      rw [h0,add_zero,hS]
      exact hN
    · have hOther : q ∉ tailSet false := fun h => Set.disjoint_left.mp htDisj h hHere
      have h0 : speedAt false q = 0 := dite_eq_right hOther
      rw [h0,zero_add,hS]
      exact hN
  · intro q hq
    have hf : speedAt false q = 0 := dite_eq_right (hq false)
    have ht : speedAt true q = 0 := dite_eq_right (hq true)
    change speedAt false q + speedAt true q = 0
    rw [hf,ht,zero_add]

run_cmd recordBoundary "SAME_GLOBAL_CORRECTED_NATIVE_DATA_AND_EXACT_PHYSICAL_TIME_SPEED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanCorrectedEndTailsGiveGlobalNativeEnergyInputs
