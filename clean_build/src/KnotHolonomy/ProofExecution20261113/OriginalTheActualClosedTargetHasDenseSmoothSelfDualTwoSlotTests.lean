import KnotHolonomy.ProofExecution20261113.OriginalTwoGenuineSmoothConnectionsGiveTheThreeActualCommutatorActions
import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalOrdersAdmitOneAndTheSameSignedReciprocalTarget

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open FirstCovariantTensor LeviCivitaSmooth
open private tensorEvaluation_eventually chartComponent_smoothAt from
  KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedTargetHasDenseSmoothSelfDualTwoSlotTests

universe u

section LocalChart

open NormedSpace ChartMetricCoefficients ChartLeviCivita LeviCivitaKoszul LocalTangentCalculus

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

private theorem chart_at_inverse (a : M) (Y : VectorField (n := n) (M := M))
    {z : Model n} (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hYat : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) ((extChartAt (𝓡 n) a).symm z)) :
    ContDiffAt ℝ ∞ (chartVector a Y) z := by
  let e := extChartAt (𝓡 n) a
  let Z := VectorField.mpullback 𝓘(ℝ, Model n) (𝓡 n) e.symm Y
  have he : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hZsection : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞
      (fun w => (⟨w, Z w⟩ : TangentBundle 𝓘(ℝ, Model n) (Model n))) z := by
    have h := (hYat.contMDiffWithinAt (s := Set.univ)).mpullback_vectorField_preimage he hi (by simp)
    simpa only [Set.preimage_univ, contMDiffWithinAt_univ, Z, e] using h
  have hZ : ContDiffAt ℝ ∞ Z z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mp hZsection
  apply hZ.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  dsimp only [Z, VectorField.mpullback_apply, chartVector]
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hw
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  symm
  apply hinv.inverse_apply_eq.mpr
  symm
  have hc := congrArg (fun f => f (Y (e.symm w)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hw)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  change (mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm w) ((mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (e.symm w)) (Y (e.symm w))) = Y (e.symm w)
  dsimp only [e] at hc ⊢
  convert! hc using 1

end LocalChart

private theorem smooth_evaluation_at
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (q : ASDGeometry.Complement G)
      (Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G)),
    (∀ j, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro p T hT q Y hY
  classical
  let e := extChartAt (𝓡 4) q
  let c (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)
  let s (β : Fin p → Fin 4) (x : ASDGeometry.Complement G) :=
    T x (fun j => nativeChartCoordinateField (𝓡 4) q
      (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) q)
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hc (β : Fin p → Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (c β) q := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
      (fun x => ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)) q
    apply ContMDiffAt.prod
    intro j hj
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
      (chart_at_inverse q (Y j) hz (by simpa only [e, extChartAt_to_inv] using hY j))
    exact hv.contMDiffAt.comp q he
  have hs (β : Fin p → Fin 4) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, s β x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    chartComponent_smoothAt E J T hT q β
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin 4, c β x • s β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    apply ContMDiffAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E J T q Y] with x hx
  exact congrArg (fun a : ASDAdjoint.Fiber E x =>
    (⟨x, a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hx

private theorem dense_core_inside_closure
    {X : Type u} [TopologicalSpace X] (C Y : Set X) (hY : Y = closure C) :
    Dense {y : Y | y.val ∈ C} := by
  intro y
  apply closure_subtype.mpr
  have hy : y.val ∈ closure C := by
    exact (show Y ⊆ closure C from hY.le) y.property
  refine closure_mono ?_ hy
  intro x hx
  have hxY : x ∈ Y := by
    rw [hY]
    exact subset_closure hx
  exact ⟨⟨x, hxY⟩, hx, rfl⟩

theorem the_actual_closed_target_has_dense_smooth_self_dual_two_slot_tests :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    let S₀ : Set Y := {y | y.val ∈
      ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint m}
    Dense S₀ ∧
    ∀ y ∈ S₀, ∃ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, (WithLp.toLp 2 (0, (WithLp.ofLp y.val).2 0 q) : NativePointRows) = read q F) ∧
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) ∧
      (∀ q, ASDGeometry.hodgeAt G g q (F q) = F q) ∧
      (∀ q, (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = F q) := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro m Y hY g ad μ val VF smooth good read S₀
  constructor
  · exact dense_core_inside_closure
      (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint m)
      (Y : Set (ASDLinearization.TargetSpace μ m)) hY
  intro y hy
  change y.val ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ
    S.reference S.nativeAdjoint m at hy
  obtain ⟨b₀, b₂, F, hyval, hF⟩ := hy
  let T : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => (F q).toContinuousMultilinearMap
  have hT : b₂.val.val = T := funext fun q => (hF q).1
  have hSm : CovariantSobolev.SmoothTensor ad T := by
    rw [← hT]
    exact b₂.val.property.1
  have hFixed (q : P) : ASDGeometry.hodgeAt G g q (F q) = F q := (hF q).2
  refine ⟨F, ?_, ?_, hFixed, ?_⟩
  · have hslot : ∀ᵐ q ∂μ, (WithLp.ofLp y.val).2 0 q =
        CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) b₂.val.val 0 q := by
      rw [hyval]
      exact (b₂.val.property.2 0).coeFn_toLp
    rw [hT] at hslot
    filter_upwards [hslot] with q hq
    have hRead : CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0 q = (1 : ℝ) • val q 2 T :=
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q (T q) (by
          funext v
          change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
          exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _))
    rw [one_smul] at hRead
    exact congrArg (fun w : NativeCoordinate 2 =>
      (WithLp.toLp 2 (0, w) : NativePointRows)) (hq.trans hRead)
  · intro q V W hV hW
    let fields : Fin 2 → VF := ![V,W]
    have hfields (j : Fin 2) : smooth (fields j) q := by
      fin_cases j
      · exact hV
      · exact hW
    have heval := smooth_evaluation_at S.bundle S.adjoint T hSm q fields hfields
    have heq : (fun x : P => T x (fun j => fields j x)) =
        (fun x : P => F x ![V x,W x]) := by
      funext x
      have hargs : (fun j => fields j x) = ![V x,W x] := by
        funext j
        fin_cases j <;> rfl
      exact congrArg (T x) hargs
    change good (fun x => T x (fun j => fields j x)) q at heval
    rw [heq] at heval
    exact heval
  · intro q
    rw [hFixed, ← two_smul ℝ, smul_smul]
    norm_num

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ m : ℕ, ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
    let VF := ∀ q : P, TangentSpace (𝓡 4) q
    let smooth := fun (V : VF) (q : P) =>
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
    let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
    let read := fun (q : P) (U : ASDClosedGraph.TwoForm S.bundle) =>
      (WithLp.toLp 2 (0, val q 2 (fun r => (U r).toContinuousMultilinearMap)) :
        NativePointRows)
    let S₀ : Set Y := {y | y.val ∈
      ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint m}
    Dense S₀ ∧
    ∀ y ∈ S₀, ∃ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ᵐ q ∂μ, (WithLp.toLp 2 (0, (WithLp.ofLp y.val).2 0 q) : NativePointRows) = read q F) ∧
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) ∧
      (∀ q, ASDGeometry.hodgeAt G g q (F q) = F q) ∧
      (∀ q, (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = F q) := the_actual_closed_target_has_dense_smooth_self_dual_two_slot_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedTargetHasDenseSmoothSelfDualTwoSlotTests
