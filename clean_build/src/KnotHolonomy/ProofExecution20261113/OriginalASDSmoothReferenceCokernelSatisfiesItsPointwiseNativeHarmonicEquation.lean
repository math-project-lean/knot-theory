import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothReferenceCokernelSatisfiesItsPointwiseNativeHarmonicEquation

universe u

open _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1392:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let path ← IO.getEnv "B1392_AUTHOR_BOUNDARIES"
  let cwd ← IO.Process.getCurrentDir
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_9bde56b36066_B1392_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem compact_plateau {P : Type u} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P] [SigmaCompactSpace P]
    [LocallyCompactSpace P] {C U : Set P} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) :
    ∃ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ 0 ≤ χ ∧
      HasCompactSupport χ ∧ Function.support χ ⊆ U ∧
      ∃ V : Set P, IsOpen V ∧ C ⊆ V ∧ EqOn χ 1 V := by
  obtain ⟨O,hO,hCO,hOC⟩ := exists_isOpen_superset_and_isCompact_closure hC
  have hOpen := hO.inter hU
  have hSub : C ⊆ O ∩ U := fun p hp => ⟨hCO hp,hCU hp⟩
  obtain ⟨V,hV,hCV,hVO⟩ := hC.exists_isOpen_closure_subset (hOpen.mem_nhdsSet.mpr hSub)
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 4) (n := (⊤ : ℕ∞)) hOpen isClosed_closure hVO
  refine ⟨χ,hχ,fun p => (hRange (mem_range_self p)).1,?_,?_,V,hV,hCV,?_⟩
  · change IsCompact (closure (Function.support χ))
    rw [hSupp]
    exact hOC.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  · rw [hSupp]
    exact inter_subset_right
  · intro p hp
    exact (hOne p).mp (subset_closure hp)

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_smooth_reference_cokernel_is_pointwise_native_harmonic :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let φ := S.weight;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let supp := fun (T : Tensor) => closure {q : P | T q 0 ≠ 0};
  ∀ v : Tensor, CovariantSobolev.SmoothTensor ad v →
    (∀ a : Core 2,
      Integrable (fun p : P => inner ℝ (v p 0) (Δ (fun q => φ q • a.val.val q) p 0)) μ ∧
      (∫ p : P, inner ℝ (v p 0) (Δ (fun q => φ q • a.val.val q) p 0) ∂μ) = 0) →
    (∀ W : Tensor, CovariantSobolev.SmoothTensor ad W → IsCompact (supp W) →
      Integrable (fun q : P => inner ℝ (Δ v q 0) (W q 0)) μ ∧
      (∫ q : P, inner ℝ (Δ v q 0) (W q 0) ∂μ) = 0) ∧
    ∀ q : P, Δ v q 0 = 0 := by
  classical
  intro K disk ν omega S G P V M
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
  intro E J g Aref Dref ad hGeom hReg Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Tensor φ Δ supp v hv hcok
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : SigmaCompactSpace P := inferInstance
  let A : ASDConfiguration.SmoothSU2Connection E := S.reference
  obtain ⟨_,hφ,hPos,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  have hφne (q : P) : φ q ≠ 0 := (hPos q).1.ne'
  have hInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hφne
  have hZero (T : Tensor) {q : P} (hq : q ∉ supp T) : T q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro args
    rw [show args = 0 from Subsingleton.elim _ _]
    change T q 0 = 0
    by_contra h
    exact hq (subset_closure h)
  have hOrbCompact (T : Tensor) (hTs : CovariantSobolev.SmoothTensor ad T)
      {Kc : Set P} (hKc : IsCompact Kc) (hTzero : ∀ p : P, p ∉ Kc → T p = 0) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := by
    let Kamb : Set M := Subtype.val '' Kc
    have hKamb : IsCompact Kamb := hKc.image continuous_subtype_val
    have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
      intro x hx hx'
      obtain ⟨q,_,rfl⟩ := hx'
      exact q.property hx
    intro s
    let C := S.atlas.charts s
    let cover := ASDGeometry.uniformizingMap G ν C.chart
    let Uc := ASDGeometry.uniformizingSource G ν C.chart
    let F := originalActualOffAxisCoverTensor E J C 0 T
    have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    have hCover : ContinuousOn cover Uc :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)
    have hReadF := original_actual_off_axis_cover_tensor_full_value E J C 0 T
    have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 T hTs
    refine original_smooth_native_tensor_lift_is_orbifold E C 0 T F ?_ hReadF
    intro z hz
    by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
    · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
        by_contra h
        exact ho ⟨hz,h⟩
      have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
        (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
          (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
      have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hlocal] with y hy
        by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y,hyOff⟩
          let q := ASDAdjoint.coverPoint ν C.chart y'
          have hq : q ∉ Kc := fun h => hy ⟨q,h,rfl⟩
          apply ContinuousMultilinearMap.ext
          intro args
          calc
            F y args = C.fiberIsometry y' (T q (fun i => ASDAdjoint.coverTangent ν C.chart y' (args i))) :=
              hReadF y' args
            _ = (0 : OriginalCoverTensorSpace 0) args := by rw [hTzero q hq]; simp
        · change originalActualOffAxisCoverTensor E J C 0 T y = 0
          simp [originalActualOffAxisCoverTensor,hyOff]
      exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt
  have hRecip (W : Tensor) (hW : CovariantSobolev.SmoothTensor ad W) (hK : IsCompact (supp W)) :
      ∃ a : Core 2, (fun q : P => φ q • a.val.val q) = W := by
    let T : Tensor := fun q => (φ q)⁻¹ • W q
    let Kc : Set M := Subtype.val '' supp W
    have hKc : IsCompact Kc := hK.image continuous_subtype_val
    have hTs : CovariantSobolev.SmoothTensor ad T :=
      original_smooth_scalar_mul_tensor E J _ hInv 0 W hW
    have hTzero (q : P) (hq : q ∉ supp W) : T q = 0 := by
      change (φ q)⁻¹ • W q = 0
      rw [hZero W hq]
      exact smul_zero (A := TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q) ((φ q)⁻¹)
    have hTa := OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan T Kc hKc (fun q hq => hTzero q (fun h => hq ⟨q,h,rfl⟩))
      hTs (hOrbCompact T hTs hK hTzero)
    obtain ⟨a,ha⟩ := hTa
    refine ⟨a,funext fun q => ?_⟩
    rw [ha]
    change φ q • ((φ q)⁻¹ • W q) = W q
    rw [smul_smul,mul_inv_cancel₀ (hφne q),one_smul]
  run_tac liftM (recordBoundary "COMPACT_RECIPROCAL_TEST_CORE")

  let deriv (T : Tensor) := Dref.val (fun q => T q 0)
  have hDeriv {T U : Tensor} (hT : CovariantSobolev.SmoothTensor ad T)
      (hU : CovariantSobolev.SmoothTensor ad U) {q : P} (he : ∀ᶠ p in 𝓝 q, T p = U p) :
      deriv T q = deriv U q := by
    have hTs := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hUs := original_smooth_scalar_tensor_has_smooth_native_section E J U hU
    exact Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hTs q).mdifferentiableAt (by simp)) ((hUs q).mdifferentiableAt (by simp)) univ_mem
      (he.mono fun p hp => congrArg (fun t : TangentSpace (𝓡 4) p [×0]→L[ℝ] Adj p => t 0) hp)
  have hZeroSmooth : CovariantSobolev.SmoothTensor ad (0 : Tensor) := by
    apply original_scalar_smooth_tensor_of_section E J (0 : Tensor)
    exact Bundle.contMDiff_zeroSection (IB := 𝓡 4) (F := ad) ℝ (ASDAdjoint.Fiber E)
  have hDerivZero (W : Tensor) (hW : CovariantSobolev.SmoothTensor ad W)
      (q : P) (hq : q ∉ supp W) :
      deriv W q = 0 := by
    have he : ∀ᶠ p in 𝓝 q, W p = (0 : Tensor) p :=
      Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hq)
        (fun p hp => hZero W hp)
    exact (hDeriv hW hZeroSmooth he).trans (Dref.val.isCovariantDerivativeOnUniv.zero (x := q))
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let grad := fun (T : Tensor) (q : P) =>
    originalScalarGradientCoefficientIsometry r
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 1 q)
  have hFirst (T : Tensor) (q : P) (i : Fin 1 → Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val T 1 q
            (fun j => CovariantSobolev.metricFrame g q (i j)) =
        deriv T q (CovariantSobolev.metricFrame g q (i 0)) := by
    have he : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (i j)) =
        fun _ : Fin 1 => CovariantSobolev.metricFrame g q (i 0) := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
    exact (congrArg (fun v : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val T 1 q v) he).trans
      (original_adjoint_scalar_first_native_jet_value E J g Dref.val T q _)
  have hGradCongr (T U : Tensor) (q : P) (h : deriv T q = deriv U q) :
      grad T q = grad U q := by
    apply congrArg (originalScalarGradientCoefficientIsometry r)
    apply PiLp.ext
    intro ix
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
        (CovariantSobolev.jetAt ad g Dref.val T 1 q (fun j => CovariantSobolev.metricFrame g q (ix.1 j))) ix.2 =
      (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
        (CovariantSobolev.jetAt ad g Dref.val U 1 q (fun j => CovariantSobolev.metricFrame g q (ix.1 j))) ix.2
    rw [hFirst,hFirst,h]
  have hGradZero (T : Tensor) (q : P) (h : deriv T q = 0) : grad T q = 0 := by
    change originalScalarGradientCoefficientIsometry r
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 1 q) = _
    rw [← map_zero (originalScalarGradientCoefficientIsometry r)]
    apply congrArg (originalScalarGradientCoefficientIsometry r)
    apply PiLp.ext
    intro ix
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
        (CovariantSobolev.jetAt ad g Dref.val T 1 q
          (fun j => CovariantSobolev.metricFrame g q (ix.1 j))) ix.2 = 0
    rw [hFirst,h]
    simp [CovariantSobolev.metricFiberCoefficient]
  have hΔZero (W : Tensor) (hW : CovariantSobolev.SmoothTensor ad W) (hc : IsCompact (supp W))
      (q : P) (hq : q ∉ supp W) : Δ W q 0 = 0 := by
    obtain ⟨χ,hχ,_,_,hχsupp,Vc,_,hCV,hOne⟩ :=
      compact_plateau hc (U := ({q} : Set P)ᶜ) isClosed_singleton.isOpen_compl
        (fun p hp hpq => hq ((Set.mem_singleton_iff.mp hpq) ▸ hp))
    have hχq : χ q = 0 := Function.notMem_support.mp (fun h => (hχsupp h) rfl)
    have he : (fun p : P => χ p • W p) = W := by
      funext p
      by_cases hp : p ∈ supp W
      · rw [show χ p = 1 from hOne (hCV hp),one_smul]
      · rw [hZero W hp]
        exact smul_zero (A := TangentSpace (𝓡 4) p [×0]→L[ℝ] ASDAdjoint.Fiber E p) (χ p)
    have hProd := original_scalar_weight_native_delta_product E J g Aref Dref χ hχ W hW q
    change Δ (fun p => χ p • W p) q 0 = _ at hProd
    have hDW : Dref.val (fun p => W p 0) q = 0 := hDerivZero W hW q hq
    have hJ0 (i : Fin 4) : CovariantSobolev.jetAt ad g Dref.val W 1 q
        ![CovariantSobolev.metricFrame g q i] = 0 := by
      let t := CovariantSobolev.metricFrame g q i
      have hArg : (![t] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => t := by
        funext j
        fin_cases j
        rfl
      calc
        _ = CovariantSobolev.jetAt ad g Dref.val W 1 q (fun _ => t) :=
          congrArg (fun args => CovariantSobolev.jetAt ad g Dref.val W 1 q args) hArg
        _ = Dref.val (fun p => W p 0) q t :=
          original_adjoint_scalar_first_native_jet_value E J g Dref.val W q t
        _ = 0 := by rw [hDW]; rfl
    let mixed (i : Fin 4) : ASDAdjoint.Fiber E q :=
      mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i) •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val W 1 q
          ![CovariantSobolev.metricFrame g q i]
    have hMix : (∑ i : Fin 4, mixed i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact (congrArg (fun z : ASDAdjoint.Fiber E q =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i) • z) (hJ0 i)).trans
          (smul_zero (mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i)))
    have hMain : χ q • Δ W q 0 = 0 :=
      (congrArg (fun t : ℝ => t • Δ W q 0) hχq).trans (zero_smul ℝ _)
    have hFirstMix : (-2 : ℝ) • (∑ i : Fin 4, mixed i) = 0 :=
      (congrArg (fun z : ASDAdjoint.Fiber E q => (-2 : ℝ) • z) hMix).trans (smul_zero (-2 : ℝ))
    have hW0 : W q 0 = 0 :=
      congrArg (fun T : TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q => T 0) (hZero W hq)
    have hLast : originalRealScalarLaplacian g χ hχ q • W q 0 = 0 :=
      (congrArg (fun z : ASDAdjoint.Fiber E q => originalRealScalarLaplacian g χ hχ q • z) hW0).trans
        (smul_zero (originalRealScalarLaplacian g χ hχ q))
    have heval : Δ (fun p => χ p • W p) q 0 = Δ W q 0 :=
      congrArg (fun T : Tensor => Δ T q 0) he
    calc
      Δ W q 0 = Δ (fun p => χ p • W p) q 0 := heval.symm
      _ = χ q • Δ W q 0 + (-2 : ℝ) • (∑ i : Fin 4, mixed i) +
          originalRealScalarLaplacian g χ hχ q • W q 0 := hProd
      _ = 0 :=
        ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hMain hFirstMix) hLast) :
          _ = (0 : ASDAdjoint.Fiber E q) + 0 + 0).trans (by simp only [add_zero])

  have hWeak (W : Tensor) (hW : CovariantSobolev.SmoothTensor ad W) (hK : IsCompact (supp W)) :
      Integrable (fun q : P => inner ℝ (Δ v q 0) (W q 0)) μ ∧
      (∫ q : P, inner ℝ (Δ v q 0) (W q 0) ∂μ) = 0 := by
    obtain ⟨a,ha⟩ := hRecip W hW hK
    have hZ := (hcok a).2
    rw [ha] at hZ
    obtain ⟨χ,hχ,_,hχK,_,Vc,hVc,hCV,hOne⟩ :=
      compact_plateau hK isOpen_univ (subset_univ _)
    let vχ : Tensor := fun q => χ q • v q
    have hvχ : CovariantSobolev.SmoothTensor ad vχ :=
      original_smooth_scalar_mul_tensor E J χ hχ 0 v hv
    have hcχ : IsCompact (supp vχ) := by
      apply hχK.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro q hq
      change χ q ∈ {a : ℝ | a ≠ 0}
      intro hzero
      exact hq (by change χ q • v q 0 = 0; rw [hzero,zero_smul])
    have hg₁ := OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
      S hGeom A Dref v W hv hW hK
    have hg₂ := OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
      S hGeom A Dref W vχ hW hvχ hcχ
    have hEnergy (q : P) : inner ℝ (grad v q) (grad W q) = inner ℝ (grad W q) (grad vχ q) := by
      by_cases hq : q ∈ supp W
      · have he : ∀ᶠ p in 𝓝 q, vχ p = v p :=
          Filter.mem_of_superset (hVc.mem_nhds (hCV hq)) fun p hp => by
            change χ p • v p = v p
            rw [show χ p = 1 from hOne hp,one_smul]
        rw [hGradCongr vχ v q (hDeriv hvχ hv he),real_inner_comm]
      · rw [hGradZero W q (hDerivZero W hW q hq),inner_zero_right,inner_zero_left]
    have hPair (q : P) : inner ℝ (Δ W q 0) (vχ q 0) = inner ℝ (v q 0) (Δ W q 0) := by
      by_cases hq : q ∈ supp W
      · change inner ℝ (Δ W q 0) (χ q • v q 0) = _
        rw [show χ q = 1 from hOne (hCV hq),one_smul,real_inner_comm]
      · rw [hΔZero W hW hK q hq,inner_zero_left,inner_zero_right]
    refine ⟨hg₁.1,hg₁.2.2.trans ?_⟩
    calc
      (∫ q : P, inner ℝ (grad v q) (grad W q) ∂μ) =
          ∫ q : P, inner ℝ (grad W q) (grad vχ q) ∂μ :=
        integral_congr_ae (Eventually.of_forall hEnergy)
      _ = ∫ q : P, inner ℝ (Δ W q 0) (vχ q 0) ∂μ := hg₂.2.2.symm
      _ = ∫ q : P, inner ℝ (v q 0) (Δ W q 0) ∂μ :=
        integral_congr_ae (Eventually.of_forall hPair)
      _ = 0 := hZ
  run_tac liftM (recordBoundary "ACTUAL_GREEN_IDENTITY")

  refine ⟨hWeak,?_⟩
  intro q
  by_contra hn
  letI : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hGeom.volume
  have hΔs : CovariantSobolev.SmoothTensor ad (Δ v) :=
    original_scalar_native_delta_core_smooth E J g Aref Dref v hv
  obtain ⟨χ,hχ,hχnonneg,hχK,_,Vc,_,hCV,hOne⟩ :=
    compact_plateau (isCompact_singleton (x := q)) isOpen_univ (subset_univ _)
  let W : Tensor := fun p => χ p • Δ v p
  have hW : CovariantSobolev.SmoothTensor ad W :=
    original_smooth_scalar_mul_tensor E J χ hχ 0 (Δ v) hΔs
  have hK : IsCompact (supp W) := by
    apply hχK.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro p hp
    change χ p ∈ {a : ℝ | a ≠ 0}
    intro hzero
    exact hp (by change χ p • Δ v p 0 = 0; rw [hzero,zero_smul])
  let f : P → ℝ := fun p => inner ℝ (Δ v p 0) (W p 0)
  have hf : Continuous f :=
    (OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct.same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A Dref
      (fun p => Δ v p 0) (fun p => W p 0)
      (original_smooth_scalar_tensor_has_smooth_native_section E J (Δ v) hΔs)
      (original_smooth_scalar_tensor_has_smooth_native_section E J W hW)).1.continuous
  have hnn (p : P) : 0 ≤ f p := by
    change 0 ≤ inner ℝ (Δ v p 0) (χ p • Δ v p 0)
    rw [real_inner_smul_right]
    exact mul_nonneg (hχnonneg p) real_inner_self_nonneg
  have hfp : 0 < f q := by
    change 0 < inner ℝ (Δ v q 0) (χ q • Δ v q 0)
    rw [show χ q = 1 from hOne (hCV (by simp)),one_smul]
    exact real_inner_self_pos.mpr hn
  have hOpen : IsOpen (f ⁻¹' Ioi 0) := isOpen_Ioi.preimage hf
  have hPos : 0 < μ (Function.support f) :=
    (hOpen.measure_pos μ ⟨q,hfp⟩).trans_le
      (measure_mono fun p hp => (show 0 < f p from hp).ne')
  obtain ⟨hInt,hEq⟩ := hWeak W hW hK
  exact (ne_of_gt ((integral_pos_iff_support_of_nonneg hnn hInt).mpr hPos)) hEq

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothReferenceCokernelSatisfiesItsPointwiseNativeHarmonicEquation
