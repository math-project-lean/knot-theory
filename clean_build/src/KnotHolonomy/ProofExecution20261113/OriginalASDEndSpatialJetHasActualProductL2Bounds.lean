import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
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

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.ManifoldConnections

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1107:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_719f910221d1_B1107_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open CovariantSobolev PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

private def physicalTimeOpen : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (1 : ℝ),isOpen_Ioi⟩
private abbrev PhysicalTime := ↥physicalTimeOpen

/-- The spatial evaluation of the actual connection is smooth in both
parameters when the slices are the values of one smooth color function. -/
private theorem spatial_evaluation_of_joint_color_smooth (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ y v, A y v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (sl : PhysicalTime → ConeSmoothSection K SU2HilbertTrace.HilbertSU2)
    (f : Complement K × PhysicalTime → SU2HilbertTrace.HilbertSU2)
    (hf : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f)
    (hread : ∀ y t, sl t y = f (y,t))
    (W : ∀ y : Complement K, TangentSpace (𝓡 3) y)
    (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,W y⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    Continuous (fun z : Complement K × PhysicalTime =>
      hilbertNativeAdjointConnection (𝓡 3) A hA (fun y => sl z.2 y) z.1 (W z.1)) := by
  let I := (𝓡 3).prod 𝓘(ℝ,ℝ)
  let C := SU2HilbertTrace.HilbertSU2
  let B := Complement K
  let sec := fun y => (⟨y,W y⟩ : TangentBundle (𝓡 3) B)
  let lift := fun z : B × PhysicalTime =>
    (⟨z,(W z.1,0)⟩ : TangentBundle I (B × PhysicalTime))
  have hS : ContMDiff I (𝓡 3).tangent ∞ (sec ∘ Prod.fst : B × PhysicalTime → _) :=
    hW.comp contMDiff_fst
  have hZ : ContMDiff I (𝓘(ℝ,ℝ)).tangent ∞
      (fun z : B × PhysicalTime => (⟨z.2,0⟩ : TangentBundle 𝓘(ℝ,ℝ) PhysicalTime)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,ℝ) : PhysicalTime → Type)).comp contMDiff_snd
  have hLift : ContMDiff I I.tangent ∞ lift :=
    (contMDiff_equivTangentBundleProd_symm
      (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) (M := B) (M' := PhysicalTime)).comp (hS.prodMk hZ)
  have hD : ContMDiff I 𝓘(ℝ,C) ∞ (fun z : B × PhysicalTime =>
      mvfderiv I f z (W z.1,0)) :=
    (mvfderiv_evaluation_contMDiff I f hf).comp hLift
  have hCoeff := (tangentFormToSU2_evaluation_contMDiff (𝓡 3) A hA hreg).comp hS
  have hBracket := (su2BracketCLM.contDiff.comp_contMDiff hCoeff).clm_apply
    (SU2HilbertTrace.toActual.contDiff.comp_contMDiff hf)
  have hB : Continuous (fun z : B × PhysicalTime =>
      SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA z.1 (W z.1)) (f z)) := by
    exact (SU2HilbertTrace.toActual.symm.continuous.comp hBracket.continuous).congr (fun _ => rfl)
  apply (hD.continuous.add hB).congr
  rintro ⟨y,t⟩
  let slice : B → B × PhysicalTime := fun q => (q,t)
  have hSlice : ContMDiff (𝓡 3) I ∞ slice := contMDiff_id.prodMk contMDiff_const
  have hv : mfderiv (𝓡 3) I slice y (W y) = (W y,0) := by
    have hid : MDifferentiableAt (𝓡 3) (𝓡 3) (id : B → B) y := mdifferentiableAt_id
    have hconst : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (fun _ : B => t) y :=
      mdifferentiableAt_const
    have he := DFunLike.congr_fun (mfderiv_prodMk hid hconst) (W y)
    rw [mfderiv_id,mfderiv_const] at he
    exact he
  have hc := mvfderiv_comp_apply y ((hf (y,t)).mdifferentiableAt (by simp))
    ((hSlice y).mdifferentiableAt (by simp)) (W y)
  change mvfderiv (𝓡 3) (f ∘ slice) y (W y) =
    mvfderiv I f (y,t) (mfderiv (𝓡 3) I slice y (W y)) at hc
  rw [hv] at hc
  have he : (fun q : B => sl t q) = f ∘ slice := funext fun q => hread q t
  change mvfderiv I f (y,t) (W y,0) +
    SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA y (W y)) (f (y,t)) =
    hilbertNativeAdjointConnection (𝓡 3) A hA (fun q => sl t q) y (W y)
  rw [hilbertNativeAdjointConnection_apply, he, hc, hread y t]

run_cmd recordBoundary "JOINT_ACTUAL_SPATIAL_CONNECTION_EVALUATION"

private theorem boundaryInclusion_invertible (B : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement B) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement B → UnitS3) p).IsInvertible := by
  classical
  let U := complementOpen B
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt (x := q) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q).mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    have hy : y.val ∈ U := y.property
    rw [dite_eq_left hy]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : Model 3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩



set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_first_cfc_jet_controls_the_actual_angular_gradient_in_L2 :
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
        ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (e : Bool) (T : Tensor),
          CovariantSobolev.SmoothTensor ad T →
          let J₁ := CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) T 1;
          MemLp J₁ 2 S.measure →
          let Kb := ASDGeometry.endKnot (K := K) e;
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
          let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
          let d := nativeSmoothD0 cov hcov;
          ∃ sl : Time → ConeSmoothSection Kb Color,
            (∀ (y : E e) (t : Time),
              sl t y = idColor (originalActualAdjointEndCoefficient E4 e (cyl e (y,t)).val
                (T (cyl e (y,t)).val 0))) ∧
            let middle := fun t => FixedCone.smoothNativeField Kb (0,-d (sl t));
            let M := fun z : Cyl e => FixedCone.fieldCoordinates Kb (ν : ℝ) (zEnd e)
              (middle z.2) z.1;
            (∀ z : Cyl e, ‖M z‖ ≤ ‖J₁ (cyl e z).val‖) ∧
            MemLp M 2 (cylVol e) ∧ eLpNorm M 2 (cylVol e) ≤ eLpNorm J₁ 2 S.measure ∧
            ∀ᵐ t ∂timeVol, FixedCone.NativeMemL2 Kb (ν : ℝ) (zEnd e) (middle t) := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap g ad E4 Tensor Color idColor hGeom
    region readTime hOpen hRegion hTime
  obtain ⟨cyl,hPoint,hReadTime,hVolume,_,_⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVolume,?_⟩
  intro hν zEnd e T hT J₁ hJ₁ Kb A hA hreg cov hcov d
  let B := E e
  let tm (t : Time) : Completion.PositiveTime :=
    ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
  let ζ (z : Cyl e) : UnitS3 × Completion.PositiveTime := (z.1.val,tm z.2)
  have hSlices (t : Time) :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom e (tm t) t.property T hT
  dsimp only at hSlices
  choose hoff sl hSl hSpatial using hSlices
  let q (z : Cyl e) : P := ASDGeometry.endPoint G e (ζ z) (hoff z.2 z.1)
  have hq (z : Cyl e) : q z = (cyl e z).val := Subtype.ext (hPoint e z).symm
  have hSlCyl (y : B) (t : Time) :
      sl t y = idColor (originalActualAdjointEndCoefficient E4 e (cyl e (y,t)).val
        (T (cyl e (y,t)).val 0)) := by
    have hh := hSl t y
    change sl t y = idColor (originalActualAdjointEndCoefficient E4 e (q (y,t)) (T (q (y,t)) 0)) at hh
    rwa [hq (y,t)] at hh
  refine ⟨sl,hSlCyl,?_⟩
  intro middle M
  run_tac liftM (recordBoundary "SAME_B1005_CYLINDER_AND_B1038_ANGULAR_SLICES")

  let σ : ASDAdjoint.Section E4 := fun p => T p 0
  have hσ : ASDAdjoint.SmoothSection E4 S.adjoint σ :=
    original_smooth_scalar_tensor_section E4 S.adjoint T hT
  let RealEnd := SU2Model →L[ℝ] SU2Model
  let I := (𝓡 3).prod 𝓘(ℝ,ℝ)
  let W : (UnitS3 × Completion.PositiveTime) → RealEnd :=
    originalActualAdjointEndSection E4 e σ
  let colorProjection : RealEnd →L[ℝ] Color :=
    idColor.toLinearIsometry.toContinuousLinearMap.comp originalModelAdjointCoefficientRetraction
  let f := fun z : B × PhysicalTime => colorProjection (W (ζ z))
  have htm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : PhysicalTime => tm t) := by
    intro t
    apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (fun t : PhysicalTime => tm t) t).mp
    exact (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := physicalTimeOpen)).contMDiffAt
  have hζ : ContMDiff I Completion.ambientEndModel ∞ (fun z : B × PhysicalTime => ζ z) :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen Kb)).comp contMDiff_fst).prodMk
      (htm.comp contMDiff_snd)
  have hW : ContMDiff I 𝓘(ℝ,RealEnd) ∞ (fun z : B × PhysicalTime => W (ζ z)) := by
    intro z
    have h := original_actual_adjoint_endSection_smooth E4 S.adjoint e σ hσ (ζ z) (hoff z.2 z.1)
    exact h.comp z (hζ z)
  have hf : ContMDiff I 𝓘(ℝ,Color) ∞ f := colorProjection.contDiff.contMDiff.comp hW
  have hFVal (y : B) (t : PhysicalTime) : sl t y = f (y,t) := by
    have hPointValue := hSl t y
    change sl t y =
      idColor (originalActualAdjointEndCoefficient E4 e (q (y,t)) (σ (q (y,t)))) at hPointValue
    rw [hPointValue]
    have hRecover := original_actual_end_adjoint_coefficient_recovers_endSection E4 e σ (ζ (y,t)) (hoff t y)
    change ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
      (originalActualAdjointEndCoefficient E4 e (q (y,t)) (σ (q (y,t)))) = W (ζ (y,t)) at hRecover
    change _ = colorProjection (W (ζ (y,t)))
    rw [← hRecover]
    change _ = idColor (originalModelAdjointCoefficientRetraction
      (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E4 e (q (y,t)) (σ (q (y,t))))))
    rw [original_model_adjoint_coefficient_retraction_full_value]
  let frame (y : B) (i : Fin 3) := patchedConeFrame Kb (ν : ℝ) (zEnd e) y i
  have hCovCont (i : Fin 3) :
      Continuous (fun z : Cyl e => d (sl z.2) z.1 (frame z.1 i)) := by
    have h := spatial_evaluation_of_joint_color_smooth Kb A hA hreg sl f hf hFVal
      (fun y => frame y i) (patchedConeFrame_contMDiff Kb hν.ne' (zEnd e) i)
    exact h
  have hMCont : Continuous M := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Color)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact (hCovCont 0).neg
    · exact (hCovCont 1).neg
    · exact (hCovCont 2).neg
  run_tac liftM (recordBoundary "ACTUAL_BOTH_PARAMETER_COLOR_AND_GRADIENT_CONTINUITY")


  have hNorm (z : Cyl e) : ‖M z‖ ≤ ‖J₁ (cyl e z).val‖ := by
    rcases z with ⟨y,t⟩
    let p := ζ (y,t)
    let Q := q (y,t)
    let inc : B → UnitS3 := Subtype.val
    let velocity (u : TangentSpace (𝓡 3) y) : TangentSpace Completion.ambientEndModel p :=
      (mfderiv (𝓡 3) (𝓡 3) inc y u,0)
    let lift (u : TangentSpace (𝓡 3) y) :=
      ASDGeometry.endVector G e p (hoff t y) (velocity u)
    let τ := ASDGeometry.endVector G e p (hoff t y) (0,1)
    have hSpatialRead (u : TangentSpace (𝓡 3) y) :
        ASDGeometry.endSpatialVector G e p (hoff t y) (velocity u) = u :=
      (boundaryInclusion_invertible Kb y).inverse_apply_eq.mpr rfl
    have hTimeSpatialZero : ASDGeometry.endSpatialVector G e p (hoff t y) (0,1) = 0 := by
      unfold ASDGeometry.endSpatialVector
      exact map_zero _
    have hBoundary : ASDGeometry.endBoundaryPoint G e p (hoff t y) = y := Subtype.ext rfl
    have hZero (u : TangentSpace (𝓡 3) y) : patchedConeInner Kb (ν : ℝ) y u 0 = 0 := by
      have h := patchedConeInner_smul_right Kb (ν : ℝ) (0 : ℝ) y u (0 : TangentSpace (𝓡 3) y)
      simpa only [zero_smul,zero_mul] using h
    have hgTime : g.tensor Q τ τ = 1 := by
      have h := hGeom.metric.2.2 e p t.property (hoff t y) (0,1) (0,1)
      rw [hTimeSpatialZero,hBoundary] at h
      change g.tensor Q τ τ = 1*1 + patchedConeInner Kb (ν : ℝ) y 0 0 at h
      simpa only [mul_one,hZero,add_zero] using h
    have hgMixed (u : TangentSpace (𝓡 3) y) : g.tensor Q (lift u) τ = 0 := by
      have h := hGeom.metric.2.2 e p t.property (hoff t y) (velocity u) (0,1)
      rw [hTimeSpatialZero,hSpatialRead,hBoundary] at h
      change g.tensor Q (lift u) τ = 0*1 + patchedConeInner Kb (ν : ℝ) y u 0 at h
      simpa only [zero_mul,hZero,zero_add] using h
    have hgSpace (u w : TangentSpace (𝓡 3) y) :
        g.tensor Q (lift u) (lift w) = patchedConeInner Kb (ν : ℝ) y u w := by
      have h := hGeom.metric.2.2 e p t.property (hoff t y) (velocity u) (velocity w)
      rw [hSpatialRead,hSpatialRead,hBoundary] at h
      change g.tensor Q (lift u) (lift w) = 0*0 + patchedConeInner Kb (ν : ℝ) y u w at h
      simpa only [zero_mul,zero_add] using h
    let V : Fin 4 → TangentSpace (𝓡 4) Q := Fin.cons τ (fun i => lift (frame y i))
    have hV : ∀ i j : Fin 4, g.tensor Q (V i) (V j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [V] using hgTime
        · change g.tensor Q τ (lift (frame y j')) = _
          rw [g.symmetric,hgMixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero j'))]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · change g.tensor Q (lift (frame y i')) τ = _
          rw [hgMixed]
          simp
        · change g.tensor Q (lift (frame y i')) (lift (frame y j')) = _
          rw [hgSpace,patchedConeFrame_inner Kb hν.ne']
          simp only [Fin.succ_inj]
    let Vp (i : Fin 4) : PhysicalTangent g Q := ⟨V i⟩
    have hOrtho : Orthonormal ℝ Vp := (orthonormal_iff_ite).2 fun i j => hV i j
    have hDim : Fintype.card (Fin 4) = Module.finrank ℝ (PhysicalTangent g Q) :=
      (Module.finrank_eq_card_basis (CFCMetricReadout.originalMetricONB g Q).toBasis).symm
    have hSpan := hOrtho.linearIndependent.span_eq_top_of_card_eq_finrank hDim
    let basis := OrthonormalBasis.mk hOrtho hSpan.ge
    have hBasis : ⇑basis = Vp := OrthonormalBasis.coe_mk hOrtho hSpan.ge
    let U : (TangentSpace (𝓡 4) Q) [×1]→L[ℝ] ASDAdjoint.Fiber E4 Q :=
      AdjointHigherCovariantJets.smoothJetTensor E4 S.adjoint g S.reference.val.val S.nativeAdjoint T hT 1 Q
    have hU (v : Fin 1 → TangentSpace (𝓡 4) Q) :
        U v = CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 Q v :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E4 S.adjoint g S.reference.val.val
        S.nativeAdjoint T hT 1 Q) v
    have hJ : J₁ Q = CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E4) (p := 1) ad g Q ASDDomains.coefficientBasis U := by
      apply PiLp.ext
      intro i
      change 1 * metricFiberCoefficient ad ASDDomains.coefficientBasis Q
        (CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 Q
          (fun j => metricFrame g Q (i.1 j))) i.2 = _
      rw [one_mul,← hU]
      rfl
    have hJNorm : ‖J₁ Q‖ ^ 2 = ∑ i : Fin 4, ‖U ![V i]‖ ^ 2 := by
      rw [hJ,CFCMetricReadout.originalTensorReadout_norm_sq ad g Q ASDDomains.coefficientBasis basis U]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ ?_
      intro a
      rw [physicalTensor_apply]
      have hArg : (fun j : Fin 1 => (basis (a j)).val) =
          ![V (Equiv.funUnique (Fin 1) (Fin 4) a)] := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rw [hBasis]
        rfl
      rw [hArg]
    have hSpatialNorm (i : Fin 3) :
        ‖d (sl t) y (frame y i)‖ = ‖U ![lift (frame y i)]‖ := by
      have he := hSpatial t y (velocity (frame y i)) rfl
      change idColor (originalActualAdjointEndCoefficient E4 e Q
        (CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 Q ![lift (frame y i)])) =
        cov (fun yy : B => sl t yy) y
          (ASDGeometry.endSpatialVector G e p (hoff t y) (velocity (frame y i))) at he
      rw [hSpatialRead,← hU] at he
      obtain ⟨R,hR⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E4 e p (hoff t y)
      change ‖cov (fun yy : B => sl t yy) y (frame y i)‖ = _
      rw [← he,hR,idColor.norm_map,R.norm_map]
    have hMNorm : ‖M (y,t)‖ ^ 2 = ∑ i : Fin 3, ‖d (sl t) y (frame y i)‖ ^ 2 := by
      change ‖FixedCone.fiberCoordinates Kb (ν : ℝ) (zEnd e) y (middle t y)‖ ^ 2 = _
      rw [FixedCone.fiberCoordinates_norm_sq Kb hν.ne', FixedCone.extendedInner,
        FixedCone.coloredCometric_frame Kb hν.ne']
      change inner ℝ (0 : Color) 0 + (∑ i : Fin 3,
        inner ℝ (-(d (sl t) y (frame y i))) (-(d (sl t) y (frame y i)))) = _
      simp only [real_inner_self_eq_norm_sq,norm_neg,norm_zero,zero_pow (Nat.succ_ne_zero _),zero_add]
    have hSq : ‖M (y,t)‖ ^ 2 ≤ ‖J₁ Q‖ ^ 2 := by
      rw [hMNorm,hJNorm,Fin.sum_univ_succ (fun i : Fin 4 => ‖U ![V i]‖ ^ 2)]
      simp only [hSpatialNorm,V,Fin.cons_zero,Fin.cons_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hn := (sq_le_sq₀ (norm_nonneg (M (y,t))) (norm_nonneg (J₁ Q))).mp hSq
    change ‖M (y,t)‖ ≤ ‖J₁ (q (y,t))‖ at hn
    rwa [hq (y,t)] at hn
  run_tac liftM (recordBoundary "ACTUAL_UNIT_TIME_AND_THREE_SPATIAL_ONB_FIRST_JET_BOUND")

  let readPoint (z : Cyl e) : P := (cyl e z).val
  have hMeas : Measurable readPoint := (continuous_subtype_val.comp (cyl e).continuous).measurable
  have hpush : Measure.map readPoint (cylVol e) ≤ S.measure := by
    rw [hVolume e]
    exact Measure.restrict_le_self
  have hMap := hJ₁.mono_measure hpush
  have hComp : MemLp (J₁ ∘ readPoint) 2 (cylVol e) :=
    hMap.comp_of_map hMeas.aemeasurable
  have hMLp : MemLp M 2 (cylVol e) :=
    hComp.of_le hMCont.aestronglyMeasurable (Eventually.of_forall hNorm)
  have hMLpNorm : eLpNorm M 2 (cylVol e) ≤ eLpNorm J₁ 2 S.measure := by
    calc
      _ ≤ eLpNorm (J₁ ∘ readPoint) 2 (cylVol e) :=
        eLpNorm_mono_ae hMCont.aestronglyMeasurable (Eventually.of_forall hNorm)
      _ = eLpNorm J₁ 2 (Measure.map readPoint (cylVol e)) :=
        (eLpNorm_map_measure hMap.aestronglyMeasurable hMeas.aemeasurable).symm
      _ ≤ _ := eLpNorm_mono_measure J₁ hpush
  refine ⟨hNorm,hMLp,hMLpNorm,?_⟩
  let : IsFiniteMeasure (baseVol e) := patchedConeMeasure_isFinite Kb hν
  let : SigmaFinite timeVol := SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)
  have hIntegral : Integrable (fun z : Cyl e => ‖M z‖ ^ 2) ((baseVol e).prod timeVol) :=
    hMLp.norm.integrable_sq
  filter_upwards [hIntegral.prod_left_ae] with t ht
  have hct : Continuous (fun y : B => M (y,t)) := hMCont.comp (continuous_id.prodMk continuous_const)
  exact (memLp_two_iff_integrable_sq_norm hct.aestronglyMeasurable).mpr ht

run_cmd recordBoundary "ACTUAL_PRODUCT_L2_AND_AE_NATIVE_ANGULAR_SLICES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
