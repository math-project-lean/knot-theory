import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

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

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeJetsHaveActualProductL2Bounds

universe u

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open scoped InnerProductSpace

universe v w

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1105:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_063a3b865290_B1105_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem joint_time_derivative_smooth
    {B C : Type} [TopologicalSpace B] [ChartedSpace (Model 3) B] [IsManifold (𝓡 3) ∞ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : B × ℝ → C}
    (hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ f {z | 1 < z.2}) :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
      (fun z : B × ℝ => deriv (fun t => f (z.1,t)) z.2) {z | 1 < z.2} := by
  intro x hx
  have hOpen : IsOpen {z : B × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
  have hfAt := (hf x hx).contMDiffAt (hOpen.mem_nhds hx)
  let I := (𝓡 3).prod 𝓘(ℝ,ℝ)
  have hMove : ContMDiff (I.prod 𝓘(ℝ,ℝ)) I ∞
      (fun p : (B × ℝ) × ℝ => (p.1.1,p.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  let family := fun (z : B × ℝ) (t : ℝ) => f (z.1,t)
  have hParam : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (Function.uncurry family) (x,x.2) :=
    hfAt.comp (x,x.2) hMove.contMDiffAt
  have hDeriv := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,C))
    (J := I) (J' := I) (m := ∞) family Prod.snd id (fun _ => (1 : ℝ))
    hParam contMDiffAt_snd contMDiffAt_id contMDiffAt_const (by simp)
  rw [inTangentCoordinates_model_space] at hDeriv
  have hd : ContMDiffAt I 𝓘(ℝ,C) ∞
      (fun y : B × ℝ => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) (family y) y.2 1) x := hDeriv
  have hRead : (fun y : B × ℝ => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) (family y) y.2 1) =
      (fun y : B × ℝ => deriv (fun t => f (y.1,t)) y.2) := by
    funext y
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hRead] at hd
  exact hd.contMDiffWithinAt

private def selectedEndTime (fallback : Completion.PositiveTime) (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t,ht⟩ else fallback

private theorem selectedEndTime_smooth (fallback : Completion.PositiveTime) {t : ℝ} (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (selectedEndTime fallback) t := by
  have hg : (Subtype.val ∘ selectedEndTime fallback : ℝ → ℝ) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    change 0 < r at hr
    change (selectedEndTime fallback r).val = r
    rw [show selectedEndTime fallback r = ⟨r,hr⟩ from dite_eq_left hr]
  exact (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (selectedEndTime fallback) t).mp
    (contMDiffAt_id.congr_of_eventuallyEq hg)

private theorem actual_boundary_input_off {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
    (t : Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) e (y.val,t) ∉ range (Completion.surfaceMap disk) := by
  cases e
  · change (y.val,t) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    exact y.property
  · change (y.val,t) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    exact y.property

private def nativeColorProjection : (SU2Model →L[ℝ] SU2Model) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  AdjointModelIdentification.modelIdentification.val.toLinearIsometry.toContinuousLinearMap.comp
    originalModelAdjointCoefficientRetraction

private theorem end_vector_pair_with_time {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ e (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk))
      (v : (Model 3 × ℝ)),
      D.metric.tensor (ASDGeometry.endPoint G e z hz)
        (ASDGeometry.endVector G e z hz v) (ASDGeometry.endVector G e z hz (0,1)) = v.2 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro e z ht hz v
  have h0 : ASDGeometry.endSpatialVector G e z hz (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD.1
  let b := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν
  have h := hD.2.2 e z ht hz v (0,1)
  change _ = v.2 * 1 + b.tensor (ASDGeometry.endBoundaryPoint G e z hz)
    (ASDGeometry.endSpatialVector G e z hz v) (ASDGeometry.endSpatialVector G e z hz (0,1)) at h
  rw [h0, map_zero, mul_one, add_zero] at h
  exact h

private theorem native_tensor_evaluation_le_cfc_readout
    {n r k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type w} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    (g : SmoothMetric (n := n) M) (q : M) (b : Module.Basis (Fin r) ℝ F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 n) q) (V q))
    (x : PhysicalTangent g q) (i : Fin n) (hx : ‖x‖ = 1) :
    ‖T (fun _ => x.val)‖ ≤ ‖CFCMetricReadout.originalTensorReadout F g q b T‖ := by
  classical
  have hOrth : Orthonormal ℝ (({i} : Set (Fin n)).domRestrict (fun _ => x)) := by
    let : Subsingleton (↥({i} : Set (Fin n))) := ⟨fun a b => Subtype.ext (Set.subsingleton_singleton a.property b.property)⟩
    exact orthonormal_subsingleton_iff.mpr fun _ => hx
  obtain ⟨B,hB⟩ := hOrth.exists_orthonormalBasis_extension_of_card_eq
    (PhysicalTensorReadout.physical_finrank g q)
  have hBi : B i = x := hB i (Set.mem_singleton i)
  have hSquare : ‖T (fun _ => x.val)‖ ^ 2 ≤
      ‖CFCMetricReadout.originalTensorReadout F g q b T‖ ^ 2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq F g q b B T]
    have hSingle := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin k → Fin n)))
      (f := fun a => ‖physicalTensor g q T (fun j => B (a j))‖ ^ 2)
      (fun a _ => sq_nonneg ‖physicalTensor g q T (fun j => B (a j))‖)
      (Finset.mem_univ (fun _ => i))
    simpa only [hBi, physicalTensor_apply] using hSingle
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hSquare

private theorem lp_bound_via_restricted_map
    {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    {μ : Measure X} {ν : Measure Y} {s : Set Y} {m : X → Y}
    {F : X → A} {J : Y → B}
    (hMap : MeasurePreserving m μ (ν.restrict s)) (hJ : MemLp J 2 ν)
    (hF : AEStronglyMeasurable F μ) (hNorm : ∀ x, ‖F x‖ ≤ ‖J (m x)‖) :
    MemLp F 2 μ ∧ eLpNorm F 2 μ ≤ eLpNorm J 2 ν := by
  have hR : MemLp J 2 (ν.restrict s) := hJ.mono_measure Measure.restrict_le_self
  have hComp : MemLp (J ∘ m) 2 μ := hR.comp_measurePreserving hMap
  have hAE : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖(J ∘ m) x‖ := Eventually.of_forall hNorm
  refine ⟨hComp.mono hF hAE, ?_⟩
  calc
    eLpNorm F 2 μ ≤ eLpNorm (J ∘ m) 2 μ := eLpNorm_mono_ae hF hAE
    _ = eLpNorm J 2 (ν.restrict s) := eLpNorm_comp_measurePreserving hR.aestronglyMeasurable hMap
    _ ≤ eLpNorm J 2 ν := eLpNorm_mono_measure J Measure.restrict_le_self

run_cmd recordBoundary "UNIT_PHYSICAL_TRACE_AND_RESTRICTED_L2_CONTROL"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_original_cfc_jets_control_the_literal_end_time_derivatives_in_L2 :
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
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let E4 := S.bundle;
  let Tensor := ASDAdjoint.CovariantTensor E4 0;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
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
        ∀ (e : Bool) (T : Tensor), CovariantSobolev.SmoothTensor ad T →
          let J := fun (j : Fin 3) => CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) T j.val;
          (∀ j : Fin 3, MemLp (J j) 2 S.measure) →
          ∀ fallback : Completion.PositiveTime,
            let coeff := fun (y : E e) (s : ℝ) => (idColor
              (originalModelAdjointCoefficientRetraction
                ((originalActualAdjointEndSection E4 e (fun q => T q 0)
                  (y.val,if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else fallback)).restrictScalars ℝ)) : Color);
            let profile := fun (j : Fin 3) (z : Cyl e) =>
              if j.val = 0 then coeff z.1 z.2.val
              else if j.val = 1 then deriv (coeff z.1) z.2.val
              else deriv (deriv (coeff z.1)) z.2.val;
            (∀ z : Cyl e, ContDiffAt ℝ ∞ (coeff z.1) z.2.val) ∧
            (∀ (j : Fin 3) (z : Cyl e), ‖profile j z‖ ≤ ‖J j (cyl e z).val‖) ∧
            ∀ j : Fin 3, MemLp (profile j) 2 (cylVol e) ∧
              eLpNorm (profile j) 2 (cylVol e) ≤ eLpNorm (J j) 2 S.measure
:= by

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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap g ad E4 Tensor Color idColor
    hGeom hWeight region readTime hOpen hRegion hTime
  obtain ⟨cyl,hChart,hReadTime,hMap,_,_⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region readTime hOpen hRegion hTime
  refine ⟨cyl,hChart,hReadTime,hMap,?_⟩
  run_tac liftM (recordBoundary "ACTUAL_ORIGINAL_CYLINDER_AND_PRODUCT_MEASURE")
  intro e T hT J hJ fallback coeff profile

  let Kb := ASDGeometry.endKnot (K := K) e
  let B := E e
  let input : B × ℝ → UnitS3 × Completion.PositiveTime :=
    fun z => (z.1.val, selectedEndTime fallback z.2)
  have hInputOff (z : B × ℝ) :
      ASDGeometry.openEndMap (d := disk) e (input z) ∉ range (Completion.surfaceMap disk) :=
    actual_boundary_input_off G e z.1 (selectedEndTime fallback z.2)
  let D : Set (B × ℝ) := {z | 1 < z.2}
  have hInput (z : B × ℝ) (hz : z ∈ D) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel ∞ input z := by
    have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : B => (y.val : UnitS3)) :=
      contMDiff_subtype_val (U := KnotHolonomy.Family.KnotComplement.complementOpen Kb)
    have ht := selectedEndTime_smooth fallback (lt_trans zero_lt_one (show 1 < z.2 from hz))
    exact (hi.contMDiffAt.comp z contMDiffAt_fst).prodMk (ht.comp z contMDiffAt_snd)
  have hσ := original_smooth_scalar_tensor_section E4 S.adjoint T hT
  have h0 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Color) ∞
      (fun z : B × ℝ => coeff z.1 z.2) D := by
    intro z hz
    have hEnd := original_actual_adjoint_endSection_smooth E4 S.adjoint e (fun q => T q 0) hσ
      (input z) (hInputOff z)
    change ContMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Color) ∞
      (fun p : B × ℝ => nativeColorProjection
        (originalActualAdjointEndSection E4 e (fun q => T q 0) (input p))) D z
    exact (nativeColorProjection.contDiff.contMDiff.contMDiffAt.comp z
      (hEnd.comp z (hInput z hz))).contMDiffWithinAt
  have h1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Color) ∞
      (fun z : B × ℝ => deriv (coeff z.1) z.2) D := joint_time_derivative_smooth h0
  have h2 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Color) ∞
      (fun z : B × ℝ => deriv (deriv (coeff z.1)) z.2) D := joint_time_derivative_smooth h1
  let incl : Cyl e → B × ℝ := fun z => (z.1,z.2.val)
  have hi : Continuous incl :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : MapsTo incl univ D := fun z _ => z.2.property
  have hRestrict (f : B × ℝ → Color) (hf : ContinuousOn f D) :
      Continuous (fun z : Cyl e => f (z.1,z.2.val)) := by
    simpa only [Function.comp_def, incl] using
      (continuousOn_univ.mp (hf.comp hi.continuousOn hm))
  have hContinuous (j : Fin 3) : Continuous (profile j) := by
    by_cases hzero : j.val = 0
    · simpa only [profile, ite_eq_left hzero] using
        hRestrict (fun z => coeff z.1 z.2) h0.continuousOn
    by_cases hone : j.val = 1
    · simpa only [profile, ite_eq_right hzero, ite_eq_left hone] using
        hRestrict (fun z => deriv (coeff z.1) z.2) h1.continuousOn
    · simpa only [profile, ite_eq_right hzero, ite_eq_right hone] using
        hRestrict (fun z => deriv (deriv (coeff z.1)) z.2) h2.continuousOn
  run_tac liftM (recordBoundary "ALL_THREE_ACTUAL_COLOR_PROFILES_JOINTLY_CONTINUOUS")

  have hLocal (z : Cyl e) :
      ContDiffAt ℝ ∞ (coeff z.1) z.2.val ∧
      ∀ j : Fin 3, ‖profile j z‖ ≤ ‖J j (cyl e z).val‖ := by
    let t : ℝ := z.2.val
    have ht : 1 < t := z.2.property
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    let p : UnitS3 × Completion.PositiveTime := (z.1.val,⟨t,ht0⟩)
    have hp : endMap e p ∉ range (Completion.surfaceMap disk) :=
      actual_boundary_input_off G e z.1 p.2
    let q : P := ASDGeometry.endPoint G e p hp
    have hq : (cyl e z).val = q := by
      apply Subtype.ext
      exact hChart e z
    let X : TangentSpace (𝓡 4) q := ASDGeometry.endVector G e p hp (0,1)
    let x : PhysicalTangent g q := ⟨X⟩
    have hUnit : ‖x‖ = 1 := by
      have hs : ‖x‖ ^ 2 = 1 :=
        (norm_sq_eq_g g q x).trans
          (end_vector_pair_with_time G S.metricData ν hGeom.metric e p ht hp (0,1))
      nlinarith [norm_nonneg x]
    let nativeCoeff : ℝ → Color := fun s => idColor
      (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E4 e (fun y => T y 0)
          (p.1,if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else p.2)).restrictScalars ℝ))
    have hGerm : coeff z.1 =ᶠ[𝓝 t] nativeCoeff := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      change 0 < s at hs
      simp only [coeff, nativeCoeff, dite_eq_left hs, p]
    let read (v : ASDAdjoint.Fiber E4 q) : Color :=
      idColor (originalActualAdjointEndCoefficient E4 e q v)
    have hNative : ContDiffAt ℝ ∞ nativeCoeff t ∧
        nativeCoeff t = read (T q 0) ∧
        deriv nativeCoeff t = read (CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q ![X]) ∧
        deriv (deriv nativeCoeff) t =
          read (CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 2 q ![X,X]) := by
      obtain ⟨hSmooth,hValue,hFirst,hSecond,_⟩ :=
        OriginalASDEndScalarHasItsLiteralTimeDerivatives.same_original_scalar_temporal_jets_are_the_exact_color_derivatives
          S hGeom hWeight e (region e) (hOpen e) (hRegion e) T hT p hp ht
      exact ⟨hSmooth,hValue,hFirst,hSecond⟩
    refine ⟨hNative.1.congr_of_eventuallyEq hGerm,?_⟩
    obtain ⟨U,hU⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E4 e p hp
    have hColor (a : ASDAdjoint.Fiber E4 q) : ‖read a‖ = ‖a‖ := by
      change ‖AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient E4 e q a)‖ = ‖a‖
      rw [LinearIsometryEquiv.norm_map, hU a, LinearIsometryEquiv.norm_map]
    have hJet (k : ℕ) :
        ‖CovariantSobolev.jetAt ad g S.nativeAdjoint.val T k q (fun _ => X)‖ ≤
          ‖CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) T k q‖ := by
      let A := S.reference.val.val
      let Bjet := AdjointHigherCovariantJets.smoothJetTensor E4 S.adjoint g A S.nativeAdjoint T hT k q
      have hRead : CovariantSobolev.jetAt ad g S.nativeAdjoint.val T k q =
          fun a => Bjet a :=
        (AdjointHigherCovariantJets.smoothJetTensor_full_value
          E4 S.adjoint g A S.nativeAdjoint T hT k q).symm
      have hWeighted :
          CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) T k q =
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis Bjet :=
        (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ad g S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T k q Bjet hRead).trans
            (one_smul ℝ _)
      rw [hRead,hWeighted]
      exact native_tensor_evaluation_le_cfc_readout g q ASDDomains.coefficientBasis Bjet x 0 hUnit
    intro j
    rw [hq]
    fin_cases j
    · change ‖coeff z.1 t‖ ≤ ‖J 0 q‖
      rw [hGerm.eq_of_nhds, hNative.2.1, hColor]
      have hZero :
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 0 q (fun _ => X) = T q 0 := by
        simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
          FiberBundle.extend_apply_self]
        congr 1
        funext i
        exact Fin.elim0 i
      rw [← hZero]
      exact hJet 0
    · change ‖deriv (coeff z.1) t‖ ≤ ‖J 1 q‖
      rw [hGerm.deriv_eq, hNative.2.2.1, hColor]
      have hv : (![X] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => X := by
        funext i
        fin_cases i
        rfl
      rw [hv]
      exact hJet 1
    · change ‖deriv (deriv (coeff z.1)) t‖ ≤ ‖J 2 q‖
      rw [hGerm.deriv.deriv_eq, hNative.2.2.2, hColor]
      have hv : (![X,X] : Fin 2 → TangentSpace (𝓡 4) q) = fun _ => X := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      exact hJet 2
  run_tac liftM (recordBoundary "ORIGINAL_UNIT_TIME_TENSOR_NORM_BOUNDS")
  refine ⟨fun z => (hLocal z).1, fun j z => (hLocal z).2 j, ?_⟩
  intro j
  have hPres : MeasurePreserving (fun z : Cyl e => (cyl e z).val)
      (cylVol e) (S.measure.restrict (region e)) :=
    ⟨(continuous_subtype_val.comp (cyl e).continuous).measurable, hMap e⟩
  exact lp_bound_via_restricted_map hPres (hJ j)
    (hContinuous j).aestronglyMeasurable (fun z => (hLocal z).2 j)

run_cmd recordBoundary "ACTUAL_CYLINDER_TIME_JETS_AND_L2_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeJetsHaveActualProductL2Bounds
