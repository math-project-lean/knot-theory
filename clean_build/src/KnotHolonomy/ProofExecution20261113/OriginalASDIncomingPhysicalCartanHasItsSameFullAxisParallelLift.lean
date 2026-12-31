import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedParallelCartanReadsExtendAcrossTheSameAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDIncomingPhysicalCartanHasItsSameFullAxisParallelLift

universe u

open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1445:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b6a5c9d02c80_B1445_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev CoordinateColor := EuclideanSpace ℝ (Fin (Module.finrank ℝ Ad))
private abbrev Connection := V4 →L[ℝ] Ad →L[ℝ] Ad

private theorem same_section_transport {X : Type*} {Fiber : X → Type*}
    (f : ∀ x, Fiber x) {x y : X} (h : x = y) : (h.symm ▸ f y) = f x := by
  cases h
  rfl

private theorem local_lift_value {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} {E : FramedSU2Bundle.{u} disk G}
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (T : ASDAdjoint.Section E) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
    ASDAdjoint.localLift E C T z.val = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)) :=
  dite_eq_left z.property

set_option linter.style.haveILetI false in
private theorem cover_lift_smooth {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C T) (ASDAdjoint.OffAxisSource (G := G) ν C.chart) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro ν omega C T hT x hx
  let Ω : TopologicalSpace.Opens V4 := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  let z : Ω := ⟨x,hx⟩
  have hs : ContMDiff 𝓘(ℝ,V4) 𝓘(ℝ,Ad) ∞ (fun p : Ω => ASDAdjoint.localLift E C T p.val) := by
    have h := original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C T hT
    convert h using 1
    funext p
    exact local_lift_value C T p
  exact (contMDiffAt_subtype_iff.mp (hs z)).contDiffAt.contDiffWithinAt

private theorem continuous_cover_point {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (ASDAdjoint.coverPoint ν C) := by
  have hmap : ContinuousOn (ASDGeometry.uniformizingMap G ν C) (ASDGeometry.uniformizingSource G ν C) :=
    C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hres : ContinuousOn (ASDGeometry.uniformizingMap G ν C)
      (ASDAdjoint.OffAxisSource (G := G) ν C) := hmap.mono fun _ hz => hz.1
  exact (continuousOn_iff_continuous_domRestrict.mp hres).subtype_mk fun z => z.property.2

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem genuine_parallel_section_germ {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (region : Set P), IsOpen region →
      ∀ ζ : ASDAdjoint.CovariantTensor E 0,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) region →
        ∀ q ∈ region,
          (∀ v : TangentSpace (𝓡 4) q,
            CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D ζ 1 q (fun _ => v) = 0) →
          ∃ T : ASDAdjoint.Section E,
            ASDAdjoint.SmoothSection E J T ∧
            (∀ᶠ p in 𝓝 q, T p = ζ p 0) ∧
            (∀ v : TangentSpace (𝓡 4) q, D T q v = 0) := by
  classical
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace V4 P
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro g D region hRegion ζ hζ q hq hPar
  have hdisj : Disjoint regionᶜ ({q} : Set P) := Set.disjoint_singleton_right.mpr (by simpa using hq)
  obtain ⟨ψ,hψ₀,hψ₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    hRegion.isClosed_compl (isClosed_singleton (x := q)) hdisj (n := ⊤)
  have hs : tsupport (ψ : P → ℝ) ⊆ region := by
    intro p hp
    by_contra hn
    have he : ∀ᶠ y in 𝓝 p, ψ y = 0 :=
      hψ₀.filter_mono (nhds_le_nhdsSet (show p ∈ regionᶜ from hn))
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  let T : ASDAdjoint.Section E := fun p => ψ p • ζ p 0
  have hT : ASDAdjoint.SmoothSection E J T :=
    ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn hRegion hs hζ
  have hOne : ∀ᶠ p in 𝓝 q, ψ p = 1 := by simpa only [nhdsSet_singleton] using hψ₁
  have hGerm : ∀ᶠ p in 𝓝 q, T p = ζ p 0 := hOne.mono fun p hp => by
    change ψ p • ζ p 0 = ζ p 0
    rw [hp,one_smul]
  refine ⟨T,hT,hGerm,?_⟩
  intro v
  have hD := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hT.contMDiffAt.mdifferentiableAt (by simp))
    (((hζ q hq).contMDiffAt (hRegion.mem_nhds hq)).mdifferentiableAt (by simp))
    (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) hGerm
  rw [hD,← original_adjoint_scalar_first_native_jet_value E J g D ζ q v]
  exact hPar v

run_cmd recordBoundary "ACTUAL_NATIVE_CARTAN_GERM_AND_ITS_ZERO_REFERENCE_DERIVATIVE"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem parallel_cover_germ {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (g : ASDGeometry.Metric G) (B : V4 → Connection),
      let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      ASDAdjoint.CoverConnectionCondition E C J A D B →
      ∀ (region : Set P), IsOpen region →
        ∀ ζ : ASDAdjoint.CovariantTensor E 0,
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
            (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) region →
          ∀ (z : Ω), let q := ASDAdjoint.coverPoint ν C.chart z;
            q ∈ region →
            (∀ v : TangentSpace (𝓡 4) q,
              CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val ζ 1 q (fun _ => v) = 0) →
            let lift := ASDAdjoint.localLift E C (fun p => ζ p 0);
            ContDiffAt ℝ ∞ lift z.val ∧ ∀ v : V4,
              fderiv ℝ lift z.val v = -(B z.val v (lift z.val)) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro ν omega C A D g B Ω hB region hRegion ζ hζ z q hq hPar lift
  obtain ⟨T,hT,hGerm,hZero⟩ := genuine_parallel_section_germ E J g D.val region hRegion ζ hζ q hq hPar
  let liftT := ASDAdjoint.localLift E C T
  have hEqSub : ∀ᶠ w : Ω in 𝓝 z, liftT w.val = lift w.val := by
    have hp : ∀ᶠ w : Ω in 𝓝 z, T (ASDAdjoint.coverPoint ν C.chart w) =
        ζ (ASDAdjoint.coverPoint ν C.chart w) 0 :=
      (continuous_cover_point ν C.chart).continuousAt.tendsto.eventually hGerm
    filter_upwards [hp] with w hw
    exact (local_lift_value C T w).trans ((congrArg (C.fiberIsometry w) hw).trans
      (local_lift_value C (fun p => ζ p 0) w).symm)
  have hzO : Ω ∈ 𝓝 z.val := C.offAxis_open.mem_nhds z.property
  have hMap : Filter.map ((↑) : Ω → V4) (𝓝 z) = 𝓝 z.val := by
    rw [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr hzO]
  have hEq : liftT =ᶠ[𝓝 z.val] lift := by
    rw [← hMap]
    exact hEqSub
  have hTL : ContDiffAt ℝ ∞ liftT z.val :=
    (cover_lift_smooth E J C T hT z.val z.property).contDiffAt hzO
  refine ⟨hTL.congr_of_eventuallyEq hEq.symm,?_⟩
  intro v
  let tangent := ASDAdjoint.coverTangent ν C.chart z v
  have hFiberZero : C.fiberIsometry z (D.val T q tangent) = 0 :=
    (congrArg (C.fiberIsometry z) (hZero tangent)).trans (map_zero (C.fiberIsometry z))
  have hSum : fderivWithin ℝ liftT Ω z.val v + B z.val v (liftT z.val) = 0 :=
    (hB.2.2 T hT z v).trans hFiberZero
  rw [fderivWithin_of_isOpen C.offAxis_open z.property,hEq.fderiv_eq (𝕜 := ℝ),hEq.eq_of_nhds] at hSum
  exact eq_neg_iff_add_eq_zero.mpr hSum

private def endomorphism_coordinates (e : Ad ≃ₗᵢ[ℝ] CoordinateColor) :
    (Ad →L[ℝ] Ad) →L[ℝ] CoordinateColor →L[ℝ] CoordinateColor :=
  (e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv).toContinuousLinearMap

private theorem endomorphism_coordinates_value (e : Ad ≃ₗᵢ[ℝ] CoordinateColor)
    (A : Ad →L[ℝ] Ad) (x : CoordinateColor) :
    endomorphism_coordinates e A x = e (A (e.symm x)) := rfl

private theorem parallel_equation_in_coordinates (e : Ad ≃ₗᵢ[ℝ] CoordinateColor)
    (B : V4 → Connection) (lift : V4 → Ad) (x : V4)
    (hSm : ContDiffAt ℝ ∞ lift x)
    (hEq : ∀ v : V4, fderiv ℝ lift x v = -(B x v (lift x))) :
    ContDiffAt ℝ ∞ (e ∘ lift) x ∧
      ∀ v : V4, fderiv ℝ (e ∘ lift) x v = -(endomorphism_coordinates e (B x v) (e (lift x))) := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffAt ℝ ∞ (L ∘ lift) x ∧
    ∀ v : V4, fderiv ℝ (L ∘ lift) x v = -(endomorphism_coordinates e (B x v) (e (lift x)))
  refine ⟨L.contDiff.contDiffAt.comp x hSm,?_⟩
  have hD := (L.hasFDerivAt.comp x (hSm.differentiableAt (by simp)).hasFDerivAt).fderiv
  intro v
  rw [hD,ContinuousLinearMap.comp_apply,hEq v,endomorphism_coordinates_value,
    LinearIsometryEquiv.symm_apply_apply,map_neg]
  rfl

run_cmd recordBoundary "ORIGINAL_COVER_CONNECTION_AND_FIXED_ORTHONORMAL_COORDINATES"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_incoming_cartan_section_extends_with_its_same_full_axis_equation :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := ASDGeometry.openEndMap (d := disk) false;
  ∀ (region : Set P), IsOpen region →
    (∀ q, q ∈ region ↔ ∃ (p : cyl) (hp : em p ∉ Set.range (Completion.surfaceMap disk)),
      1 < p.2.val ∧ ASDGeometry.endPoint G false p hp = q) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart => ASDAdjoint.coverPoint ν C.chart z;
      let map := ASDGeometry.uniformizingMap G ν C.chart;
      let O := U ∩ map ⁻¹' (em '' {p : cyl | 1 < p.2.val});
      let AX : Set V := {z | ASDGeometry.normalProjection z = 0};
      let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ map;
      let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
      let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let δ := fun (i : Fin 4) (f : V → F) x => fderiv ℝ f x (dir i);
      let iter := fun (word : List (Fin 4)) (f : V → F) => word.foldr δ f;
      ∃ B : V → V →L[ℝ] ad →L[ℝ] ad,
        ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧ IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
        ∀ (x₀ : V) (R : ℝ), 0 < R → Metric.closedBall x₀ R ⊆ O →
          let ball := Metric.ball x₀ R;
          ∃ (L : NNReal) (Kbound : ℕ → ℝ), (∀ k, 0 < Kbound k) ∧
            ∀ ζ : ASDAdjoint.CovariantTensor E 0,
              ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
                (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) region →
              (∀ q ∈ region, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
                CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
              ∃ ext : V → F,
                LipschitzWith L ext ∧ ContDiffOn ℝ ∞ ext ball ∧
                (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, z.val ∈ ball →
                  ext z.val = e (C.fiberIsometry z (ζ (pc z) 0))) ∧
                (∀ x ∈ ball, ‖ext x‖ ≤ 1) ∧
                (∀ x ∈ ball, ∀ v : V,
                  fderiv ℝ ext x v = -(e (B x v (e.symm (ext x))))) ∧
                (∀ (k : ℤ), MapsTo (ASDAdjoint.deckCoordinates ν k) ball ball →
                  ∀ x ∈ ball, ext (ASDAdjoint.deckCoordinates ν k x) = e (C.isotropy k (e.symm (ext x)))) ∧
                ∀ word : List (Fin 4), ∀ x ∈ Metric.closedBall x₀ (R/2),
                  ‖iter word ext x‖ ≤ Kbound word.length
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
  intro E J g Aref Dref ad hGeom cyl em region hRegion hRegionValues s C V U pc map O AX time F e dir δ iter
  obtain ⟨B,_,_,hB,_⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  obtain ⟨_,_,hO,hTime,_⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hGeom s false
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hOffId : Ω = U ∩ {x : V | ASDGeometry.normalProjection x ≠ 0} :=
    original_off_axis_source_eq ν C.chart
  have hReadRegion (z : Ω) (hz : z.val ∈ O) : pc z ∈ region := by
    obtain ⟨p,hpt,hpEq⟩ := hz.2
    have hpOff : em p ∉ Set.range (Completion.surfaceMap disk) :=
      hpEq.symm ▸ z.property.2
    have hq : ASDGeometry.endPoint G false p hpOff = pc z := Subtype.ext hpEq
    exact (hRegionValues (pc z)).mpr ⟨p,hpOff,hpt,hq⟩
  let BC : V → V →L[ℝ] F →L[ℝ] F :=
    fun x => (endomorphism_coordinates e).comp (B x)
  have hBC : ContDiffOn ℝ ∞ BC O :=
    contDiffOn_const.clm_comp (hB.1.mono (show O ⊆ U from inter_subset_left))
  refine ⟨B,hB,hO,hTime,?_⟩
  intro x₀ R hR hClosed ball
  let off : Set V := ball \ AX
  have hBallO : ball ⊆ O := Metric.ball_subset_closedBall.trans hClosed
  have off_to_Ω : off ⊆ Ω := by
    intro x hx
    rw [hOffId]
    exact ⟨(hBallO hx.1).1,hx.2⟩
  have Ω_to_off (z : Ω) (hz : z.val ∈ ball) : z.val ∈ off := by
    have hh := (Set.ext_iff.mp hOffId z.val).mp z.property
    exact ⟨hz,hh.2⟩
  run_tac liftM (recordBoundary "SAME_INCOMING_REGION_COVER_CONNECTION_AND_FIXED_BALL")
  obtain ⟨L,Kbound,hK,extend⟩ :=
    OriginalASDBoundedParallelCartanReadsExtendAcrossTheSameAxis.the_same_bounded_parallel_cover_field_extends_smoothly_across_the_original_axis
      ν (Module.finrank ℝ ad) O x₀ R hO hR hClosed BC hBC 1 zero_le_one
  refine ⟨L,Kbound,hK,?_⟩
  intro ζ hζ hζPar
  let lift := ASDAdjoint.localLift E C (fun q => ζ q 0)
  let f : V → F := e ∘ lift
  have hF (z : Ω) (hz : z.val ∈ ball) :
      ContDiffAt ℝ ∞ f z.val ∧ ∀ v : V, fderiv ℝ f z.val v = -(BC z.val v (f z.val)) := by
    have hq := hReadRegion z (hBallO hz)
    obtain ⟨hSm,hEq⟩ := parallel_cover_germ E J C Aref Dref g B hB region hRegion ζ hζ z hq (hζPar (pc z) hq).2
    exact parallel_equation_in_coordinates e B lift z.val hSm hEq
  have hFSm : ContDiffOn ℝ ∞ f off :=
    fun x hx => (hF ⟨x,off_to_Ω hx⟩ hx.1).1.contDiffWithinAt
  have hFRead (z : Ω) : f z.val = e (C.fiberIsometry z (ζ (pc z) 0)) :=
    congrArg e (local_lift_value C (fun q => ζ q 0) z)
  have hFNorm (x : V) (hx : x ∈ off) : ‖f x‖ ≤ 1 := by
    let z : Ω := ⟨x,off_to_Ω hx⟩
    rw [show f x = e (C.fiberIsometry z (ζ (pc z) 0)) from hFRead z,e.norm_map,
      LinearIsometryEquiv.norm_map]
    exact (hζPar (pc z) (hReadRegion z (hBallO hx.1))).1.le
  have hFEq (x : V) (hx : x ∈ off) (v : V) :
      fderiv ℝ f x v = -(BC x v (f x)) := (hF ⟨x,off_to_Ω hx⟩ hx.1).2 v
  run_tac liftM (recordBoundary "SAME_CARTAN_NATIVE_VALUES_AND_ZERO_DERIVATIVE_OFF_AXIS")
  obtain ⟨ext,hLip,hSm,hRead,hNorm,hEq,_,hDeck,hOrders⟩ := extend f hFSm hFNorm hFEq
  refine ⟨ext,hLip,hSm,?_,hNorm,?_,?_,?_⟩
  · intro z hz
    exact (hRead (Ω_to_off z hz)).trans (hFRead z)
  · intro x hx v
    have hval : BC x v (ext x) = e (B x v (e.symm (ext x))) :=
      endomorphism_coordinates_value e (B x v) (ext x)
    exact (hEq x hx v).trans (congrArg (fun a : F => -a) hval)
  · intro k hk x hx
    let Rk := ASDAdjoint.deckCoordinates ν k
    let Jk : F ≃ₗᵢ[ℝ] F := e.symm.trans ((C.isotropy k).trans e)
    have hDeckΩ (z : Ω) (hz : z.val ∈ ball) : Rk z.val ∈ Ω := by
      have hzU : z.val ∈ U := z.property.1
      have hb : map (Rk z.val) = map z.val := C.deck_base k z.val hzU
      refine ⟨C.deck_source k z.val hzU,?_⟩
      change map (Rk z.val) ∉ range (Completion.surfaceMap disk)
      rw [hb]
      exact z.property.2
    have hDeckOff : MapsTo Rk off off := by
      intro y hy
      let z : Ω := ⟨y,off_to_Ω hy⟩
      let w : Ω := ⟨Rk y,hDeckΩ z hy.1⟩
      exact Ω_to_off w (hk hy.1)
    have hDeckF : EqOn (f ∘ Rk) (Jk ∘ f) off := by
      intro y hy
      let z : Ω := ⟨y,off_to_Ω hy⟩
      let w : Ω := ⟨Rk y,hDeckΩ z hy.1⟩
      have hb : pc w = pc z := Subtype.ext (C.deck_base k y z.property.1)
      have hFib := C.deck_fibers k z w rfl hb (ζ (pc z) 0)
      rw [same_section_transport (fun q => ζ q 0) hb] at hFib
      change f w.val = Jk (f z.val)
      rw [hFRead w,hFRead z]
      change e (C.fiberIsometry w (ζ (pc w) 0)) =
        e (C.isotropy k (e.symm (e (C.fiberIsometry z (ζ (pc z) 0)))))
      rw [LinearIsometryEquiv.symm_apply_apply,hFib]
    exact hDeck k Jk hk hDeckOff hDeckF hx
  · intro word x hx
    simpa only [mul_one] using hOrders word x hx

run_cmd recordBoundary "SAME_FULL_AXIS_CARTAN_DECK_LAW_AND_FIXED_ORDER_BOUNDS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDIncomingPhysicalCartanHasItsSameFullAxisParallelLift
