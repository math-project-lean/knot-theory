import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms
import KnotHolonomy.ProofExecution20261113.OriginalBodyActualAxialParallelFrame
import Pro002Resume.OriginalEndJointRankOneCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalBodyProductH2HasItsActualStrongL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise ContDiff Manifold InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement ASDSectors
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open private local_inverse_for_b2355_coordinate_itself pushed_columns_have_zero_native_LC_at_axial_product_germ
  nativeFieldOfChartValues nativeFieldOfChartValues_smoothAt chartVector_nativeFieldOfChartValues
  original_axial_cancellation_for_fixed_native_column actual_native_b2355_line_is_the_same_time_ray
  original_actual_end_colored_ray_has_ordinary_derivative actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots
  actual_adjoint_colored_axial_is_ordinary original_color_eq_of_all_original_fiber_actions
  from KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false




namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

/-- Actual, not freely chosen, neighboring axial rows of the original smooth
core. The default below unit time is only a global real-function extension;
no native boundary slice there is asserted. -/
def sameCoreAxialCoefficient
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (_a : CobordismPerturbations.ConnectionCore S)
      (_off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk)),
      Fin 3 → ℝ → B → NativeBodySliceFiber := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro a off j r y
  exact if hr : 1 < r then
    let t : Completion.PositiveTime := ⟨r, zero_lt_one.trans hr⟩
    let p : UnitS3 × Completion.PositiveTime := (y.val,t)
    let q := ASDGeometry.endPoint G true p (off y t)
    let fr := actualEndMetricFrame S true p (off y t) 1
    WithLp.toLp 2 (fun i : Fin 3 =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle true q
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a.val.val j.val q
              (fun l : Fin (CovariantSobolev.tensorRank 1 j.val) =>
                if l.val < j.val then fr 0 else fr i.succ))))
    else 0

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
set_option maxHeartbeats 420000 in
private theorem sameCoreAxialCoefficient_positive_literal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
      (j : Fin 3) (t : Completion.PositiveTime) (_ht : 1 < t.val) (y : B) (i : Fin 3),
        let p : UnitS3 × Completion.PositiveTime := (y.val,t)
        let q := ASDGeometry.endPoint G true p (off y t)
        let fr := actualEndMetricFrame S true p (off y t) 1
        sameCoreAxialCoefficient S a off j t.val y i =
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle true q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a.val.val j.val q
                  (fun l : Fin (CovariantSobolev.tensorRank 1 j.val) =>
                    if l.val < j.val then fr 0 else fr i.succ))) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro a off j t ht y i
  rcases t with ⟨τ,hτ⟩
  change (1 : ℝ) < τ at ht
  unfold sameCoreAxialCoefficient
  simp only [id_eq,dite_eq_left ht,PiLp.toLp_apply]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open private chartComponent_smoothAt from
  KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
open private sum_model_basis from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

set_option maxHeartbeats 820000 in
/-- Finite expansion of the original smooth native tensor in the same
tangent trivialization. This is used at orders 1, 2 and 3 of the original body. -/
private theorem actual_original_smooth_adjoint_tensor_evaluation_along_native_map
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    {P EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP)
    [TopologicalSpace P] [ChartedSpace HP P] :
    let M := ASDGeometry.Complement G
    let F := ASDAdjoint.AdjointModel
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {m : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) m),
      CovariantSobolev.SmoothTensor F T →
      ∀ (f : P → M), ContMDiff IP (𝓡 4) ∞ f →
        ∀ v : ∀ _j : Fin m, ∀ x : P, TangentSpace (𝓡 4) (f x),
          (∀ j, ContMDiff IP (𝓡 4).tangent ∞
            (fun x => (⟨f x,v j x⟩ : TangentBundle (𝓡 4) M))) →
          ContMDiff IP ((𝓡 4).prod 𝓘(ℝ,F)) ∞
            (fun x => (⟨f x,T (f x) (fun j => v j x)⟩ : TotalSpace F (ASDAdjoint.Fiber E))) := by
  classical
  let M := ASDGeometry.Complement G
  let F := ASDAdjoint.AdjointModel
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro m T hT f hf v hv x₀
  let q := f x₀
  let e := extChartAt (𝓡 4) q
  let eT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) q
  let eF := trivializationAt F (ASDAdjoint.Fiber E) q
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let z (j : Fin m) (x : P) : Model 4 := (eT (⟨f x,v j x⟩ : TangentBundle (𝓡 4) M)).2
  let Q (b : Fin m → Fin 4) (y : M) := T y (fun j =>
    nativeChartCoordinateField (𝓡 4) q (a4 (b j)) y)
  let c (b : Fin m → Fin 4) (x : P) : ℝ := ∏ j : Fin m, z j x (b j)
  let u (b : Fin m → Fin 4) (x : P) : F :=
    (eF (⟨f x,Q b (f x)⟩ : TotalSpace F (ASDAdjoint.Fiber E))).2
  have hz (j : Fin m) : ContMDiffAt IP 𝓘(ℝ,Model 4) ∞ (z j) x₀ := by
    have hi := (hv j).contMDiffAt (x := x₀)
    rw [Bundle.contMDiffAt_totalSpace] at hi
    exact hi.2
  have hc (b : Fin m → Fin 4) : ContMDiffAt IP 𝓘(ℝ) ∞ (c b) x₀ := by
    apply ContMDiffAt.prod
    intro j _
    exact (EuclideanSpace.proj (𝕜 := ℝ) (b j)).contDiff.contMDiff.contMDiffAt.comp x₀ (hz j)
  have hu (b : Fin m → Fin 4) : ContMDiffAt IP 𝓘(ℝ,F) ∞ (u b) x₀ := by
    have hs := (chartComponent_smoothAt E J T hT q b).comp x₀ hf.contMDiffAt
    rw [Bundle.contMDiffAt_totalSpace] at hs
    exact hs.2
  have hsum : ContMDiffAt IP 𝓘(ℝ,F) ∞
      (fun x => ∑ b : Fin m → Fin 4, c b x • u b x) x₀ := by
    apply ContMDiffAt.sum
    intro b _
    exact (hc b).smul (hu b)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hf.contMDiffAt,hsum.congr_of_eventuallyEq ?_⟩
  have hE : ∀ᶠ x in 𝓝 x₀, f x ∈ e.source :=
    hf.continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source q))
  have hF : ∀ᶠ x in 𝓝 x₀, f x ∈ eF.baseSet :=
    hf.continuous.continuousAt.tendsto.eventually
      (eF.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ q))
  filter_upwards [hE,hF] with x hx hxf
  have htSource : f x ∈ (chartAt (Model 4) q).source := by
    change f x ∈ (extChartAt (𝓡 4) q).source at hx
    simpa only [extChartAt_source] using hx
  have htBase : f x ∈ eT.baseSet := by
    change f x ∈ (chartAt (Model 4) q).source
    exact htSource
  have hRep (j : Fin m) : v j x = ∑ i : Fin 4, z j x i •
      nativeChartCoordinateField (𝓡 4) q (a4 i) (f x) := by
    let y := f x
    let D := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm (e y)
    have hZ : z j x = mfderiv (𝓡 4) 𝓘(ℝ,Model 4) e y (v j x) := by
      change (eT (⟨y,v j x⟩ : TangentBundle (𝓡 4) M)).2 = _
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
        (F := Model 4) (E := TangentSpace (𝓡 4)) ℝ eT htBase (v j x)]
      exact DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt htSource) (v j x)
    have hw (i : Fin 4) : nativeChartCoordinateField (𝓡 4) q (a4 i) y = D (a4 i) := by
      have he := nativeChartCoordinateField_inverseChart (𝓡 4) q (a4 i) (e.map_source hx)
      rw [e.left_inv hx] at he
      exact he
    have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := q) hx
    rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hinv
    have hb : (∑ i : Fin 4, z j x i • a4 i) = z j x := sum_model_basis (z j x)
    calc
      v j x = D (z j x) := by
        rw [hZ]
        exact (DFunLike.congr_fun hinv (v j x)).symm
      _ = D (∑ i : Fin 4, z j x i • a4 i) := congrArg D hb.symm
      _ = ∑ i : Fin 4, z j x i • nativeChartCoordinateField (𝓡 4) q (a4 i) (f x) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hw]
  have hTerms : T (f x) (fun j => v j x) = ∑ b : Fin m → Fin 4, c b x • Q b (f x) := by
    conv_lhs => rw [show (fun j => v j x) = _ from funext hRep]
    change (T (f x)).toMultilinearMap (fun j => _) = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun b _ => (T (f x)).toMultilinearMap.map_smul_univ _ _
  change (eF (⟨f x,T (f x) (fun j => v j x)⟩ :
    TotalSpace F (ASDAdjoint.Fiber E))).2 = ∑ b : Fin m → Fin 4, c b x • u b x
  rw [hTerms]
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (F := F) (E := ASDAdjoint.Fiber E) ℝ eF hxf, map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (c b x • ·)
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := F) (E := ASDAdjoint.Fiber E) ℝ eF hxf (Q b (f x)))

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalEndColorSmoothRead

private theorem same_body_core_rows_give_jointly_smooth_original_products
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (j : Fin 3),
      ∃ v : B × Completion.PositiveTime → NativeBodySliceFiber,
        ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ v ∧
        ∀ (y : B) (r : Completion.PositiveTime) (_hr : 1 < r.val),
          sameCoreAxialCoefficient S a off j r.val y = v (y,r) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))

  dsimp only
  intro a off j
  let B := Complement (ASDGeometry.endKnot (K := K) true)
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let T := a.val.val
  let hT := a.val.property.1
  let I := AdjointModelIdentification.modelIdentification.val
  let Tg := smoothJetTensor E J g A D T hT j.val
  let q := actualEndMap G true
  let m := CovariantSobolev.tensorRank 1 j.val
  let tag (i : Fin 3) (l : Fin m) : Fin 4 := if l.val < j.val then 0 else i.succ
  let W (p : B × Completion.PositiveTime) (i : Fin 4) : TangentSpace (𝓡 4) (q p) :=
    ASDGeometry.endVector G true (p.1.val,p.2) (actual_boundary_cylinder_is_off_surface G true p)
      (actualBoundaryCylinderDirection true (ν : ℝ) 1 p i)
  let V (i : Fin 3) (p : B × Completion.PositiveTime) := Tg (q p) (fun l => W p (tag i l))
  let v (p : B × Completion.PositiveTime) : NativeBodySliceFiber :=
    WithLp.toLp 2 (fun i : Fin 3 => I (originalActualAdjointEndCoefficient E true (q p) (V i p)))
  have hn : (ν : ℝ) ≠ 0 := by
    have hp : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
    exact hp.ne'
  have hcolor (i : Fin 3) : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => v p i) := by
    have hNative := actual_original_smooth_adjoint_tensor_evaluation_along_native_map
      E J Completion.ambientEndModel Tg (smoothJetTensor_smooth E J g A D T hT j.val)
      q (actualEndMap_smooth G true) (fun l p => W p (tag i l))
      (fun l => actual_end_directions_are_jointly_native_smooth G true hn 1 (tag i l))
    exact original_end_color_of_native_smooth_map Completion.ambientEndModel E J true
      q (V i) hNative (actualEndMap_lies_in_original_end_framing E true)
  have hvec : ContMDiff Completion.ambientEndModel 𝓘(ℝ,Fin 3 → SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => fun i => v p i) := contMDiff_pi_space.mpr hcolor
  have hto : ContDiff ℝ ∞ (@WithLp.toLp 2 (Fin 3 → SU2HilbertTrace.HilbertSU2)) :=
    PiLp.contDiff_toLp
  refine ⟨v,hto.contMDiff.comp hvec,?_⟩
  intro y r hr
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).injective
  funext i
  change sameCoreAxialCoefficient S a off j r.val y i = v (y,r) i
  rw [sameCoreAxialCoefficient_positive_literal S a off j r hr y i]
  have hFr (k : Fin 4) : W (y,r) k = actualEndMetricFrame S true (y.val,r) (off y r) 1 k :=
    Fin.cases (by rfl) (fun _ => by rfl) k
  have hJ := congrFun (smoothJetTensor_full_value E J g A D T hT j.val (q (y,r)))
    (fun l => W (y,r) (tag i l))
  have hIf : (fun l : Fin m =>
      if l.val < j.val then actualEndMetricFrame S true (y.val,r) (off y r) 1 0
      else actualEndMetricFrame S true (y.val,r) (off y r) 1 i.succ) =
        (fun l => actualEndMetricFrame S true (y.val,r) (off y r) 1 (tag i l)) := by
    funext l
    by_cases h : l.val < j.val
    · simp only [tag,ite_eq_left h]
    · simp only [tag,ite_eq_right h]
  rw [hIf]
  change I (originalActualAdjointEndCoefficient E true (q (y,r))
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T j.val (q (y,r))
      (fun l => actualEndMetricFrame S true (y.val,r) (off y r) 1 (tag i l)))) = I
        (originalActualAdjointEndCoefficient E true (q (y,r)) (V i (y,r)))
  have hW : (fun l : Fin m => actualEndMetricFrame S true (y.val,r) (off y r) 1 (tag i l)) =
      fun l => W (y,r) (tag i l) := funext fun l => (hFr _).symm
  rw [hW]
  exact congrArg (fun z => I (originalActualAdjointEndCoefficient E true (q (y,r)) z)) hJ.symm

private theorem actual_body_axial_rows_have_same_joint_measurable_representatives
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (j : Fin 3),
      Measurable (fun z : ℝ × B => sameCoreAxialCoefficient S a off j z.1 z.2) ∧
        ∀ y : B, ContinuousOn (fun t => sameCoreAxialCoefficient S a off j t y) (Ioi 1) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))

  dsimp only
  intro a off j
  let B := Complement (ASDGeometry.endKnot (K := K) true)
  obtain ⟨v,hv,hLit⟩ := same_body_core_rows_give_jointly_smooth_original_products S hGeom a off j
  let pos (t : ℝ) : Completion.PositiveTime := ⟨max 1 t, by
    change (0 : ℝ) < max 1 t
    exact (show (0 : ℝ) < 1 from zero_lt_one).trans_le (le_max_left (1 : ℝ) t)⟩
  have hc : Continuous pos := (continuous_const.max continuous_id).subtype_mk _
  have hpoint (y : B) (t : ℝ) (ht : 1 < t) : sameCoreAxialCoefficient S a off j t y = v (y,pos t) := by
    have hpos : (pos t).val = t := max_eq_right ht.le
    have h' : 1 < (pos t).val := by simpa only [hpos] using ht
    simpa only [hpos] using hLit y (pos t) h'
  have hExt : (fun z : ℝ × B => sameCoreAxialCoefficient S a off j z.1 z.2) =
      (Prod.fst ⁻¹' Ioi (1 : ℝ)).indicator (fun z : ℝ × B => v (z.2,pos z.1)) := by
    funext z
    by_cases hz : 1 < z.1
    · have hz' : z ∈ (Prod.fst ⁻¹' Ioi (1 : ℝ) : Set (ℝ × B)) := hz
      rw [indicator_of_mem hz']
      exact hpoint z.2 z.1 hz
    · have hz' : z ∉ (Prod.fst ⁻¹' Ioi (1 : ℝ) : Set (ℝ × B)) := hz
      rw [indicator_of_notMem hz']
      unfold sameCoreAxialCoefficient
      simp only [id_eq,dite_eq_right hz]
  refine ⟨?_,?_⟩
  · rw [hExt]
    exact (hv.continuous.comp (continuous_snd.prodMk (hc.comp continuous_fst))).measurable.indicator
      (measurable_fst isOpen_Ioi.measurableSet)
  · intro y
    exact (hv.continuous.comp (continuous_const.prodMk hc)).continuousOn.congr
      (fun t ht => hpoint y t ht)

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace



namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
open KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout

/-- The original core itself supplies each of the three genuine zero-weight
ambient jets needed for H².  No integrability is inserted by a new hypothesis. -/
private theorem true_original_core_already_has_its_three_unweighted_native_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace M := borel M
    ∀ (a : CobordismPerturbations.ConnectionCore S) (j : Fin 3),
      MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val) 2 S.measure := by
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace M := borel M
  dsimp only
  intro a j
  have hj : j.val < 3 := j.isLt
  have hm : 4 ≤ S.order := hGeom.order_admissible
  have hOrder : j.val < (S.order - 1) + 1 := by omega
  exact a.val.property.2 ⟨j.val,hOrder⟩

set_option maxHeartbeats 900000 in
/-- Energy of the same physical three outgoing framed slots, dominated by
the same admitted unweighted native ambient jet.  The bound 3 is
deliberately non-sharp; only actual, finite coefficient energy is needed. -/
private theorem actual_body_axial_cone_coefficients_bounded_by_the_original_native_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk)),
      ∀ (j : Fin 3) (t : Completion.PositiveTime), 1 < t.val → ∀ y : B,
        let q := ASDGeometry.endPoint G true (y.val,t) (off y t)
        ‖sameCoreAxialCoefficient S a off j t.val y‖ ≤ 3 *
          ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val q‖ := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  dsimp only
  intro a off j t ht y
  let p : UnitS3 × Completion.PositiveTime := (y.val,t)
  let q := ASDGeometry.endPoint G true p (off y t)
  let fr := actualEndMetricFrame S true p (off y t) 1
  let Tg := smoothJetTensor S.bundle S.adjoint S.metricData.metric S.reference.val.val
    S.nativeAdjoint a.val.val a.val.property.1 j.val
  let wj (i : Fin 3) (l : Fin (CovariantSobolev.tensorRank 1 j.val)) : Fin 4 :=
    if l.val < j.val then 0 else i.succ
  let Q := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val q
  let F := sameCoreAxialCoefficient S a off j t.val y
  let I := AdjointModelIdentification.modelIdentification.val
  let L := originalActualAdjointEndCoefficientLinear S.bundle true q
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  have hJ := smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q
  have hFrame := same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
    S hGeom hν true p ht (off y t) 1 (CovariantSobolev.tensorRank 1 j.val) (Tg q)
  obtain ⟨read,hread,_,_⟩ :=
    same_original_end_fiber_coefficient_has_its_actual_isometric_inverse S true p (off y t)
  have hQ :
      Q = CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) (p := CovariantSobolev.tensorRank 1 j.val)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (Tg q) := by
    exact (weightedJet_eq_smul_originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val q (Tg q) hJ.symm).trans
        (one_smul ℝ _)
  let argIf (i : Fin 3) (l : Fin (CovariantSobolev.tensorRank 1 j.val)) :=
    if l.val < j.val then fr 0 else fr i.succ
  let arg (i : Fin 3) (l : Fin (CovariantSobolev.tensorRank 1 j.val)) := fr (wj i l)
  let Jet := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val a.val.val j.val q
  let C (x : ASDAdjoint.Fiber S.bundle q) := I (L x)
  have hfr (i : Fin 3) : argIf i = arg i := by
    funext l
    by_cases h : l.val < j.val
    · simp only [argIf,arg,wj,if_pos h]
    · simp only [argIf,arg,wj,if_neg h]
  have hSlot (i : Fin 3) : F i = read (Tg q (arg i)) := by
    have hL : F i = C (Jet (argIf i)) := sameCoreAxialCoefficient_positive_literal S a off j t ht y i
    have hJ' : Tg q (arg i) = Jet (arg i) := congrFun hJ (arg i)
    calc
      F i = C (Jet (argIf i)) := hL
      _ = C (Jet (arg i)) := congrArg (C ∘ Jet) (hfr i)
      _ = C (Tg q (arg i)) := congrArg C hJ'.symm
      _ = read (Tg q (arg i)) := (hread _).symm
  have hComp (i : Fin 3) : ‖F i‖ ≤ ‖Q‖ :=
    calc
      ‖F i‖ = ‖read (Tg q (arg i))‖ := congrArg norm (hSlot i)
      _ = ‖Tg q (arg i)‖ := read.norm_map _
      _ ≤ ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) (p := CovariantSobolev.tensorRank 1 j.val)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (Tg q)‖ :=
        hFrame.2 (wj i)
      _ = ‖Q‖ := congrArg norm hQ.symm
  change ‖F‖ ≤ 3 * ‖Q‖
  have hSq : ‖F‖ ^ 2 ≤ 3 * ‖Q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      (∑ i : Fin 3, ‖F i‖ ^ 2) ≤ ∑ _ : Fin 3, ‖Q‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hComp i) 2)
      _ = 3 * ‖Q‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  nlinarith [sq_nonneg ‖Q‖]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open private matrixAction from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

/-- The original adjoint coefficient is determined by the original
physical framed action on *all* bundle vectors.  Therefore the B1754
body restriction read has the correct Hilbert normalization, with no
independent gauge or scalar choice. -/
private theorem actual_native_hilbert_color_of_same_physical_framed_action
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G true p hp
      ∀ (T : ASDAdjoint.Fiber E q) (B : su2),
        (∀ z : E.Fiber q,
          matrixAction (B : Matrix2) (ASDReference.endCoefficient E true q z) =
          ASDReference.endCoefficient E true q (ASDAdjoint.AdjointFiber.toEnd _ T z)) →
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E true q T) = SU2HilbertTrace.toActual.symm B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p hp T B hAction
  let q := ASDGeometry.endPoint G true p hp
  have hb : q.val ∈ E.outer.baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E true p hp
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E true p hp
  have hConj : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V T) =
      (originalActualEndomorphismCoefficient E true q T).restrictScalars ℝ := by
    change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V T)).restrictScalars ℝ = _
    rw [hV T]
  have hTV : originalActualAdjointEndCoefficientLinear E true q T = V T := by
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change originalModelAdjointCoefficientRetraction
      ((originalActualEndomorphismCoefficient E true q T).restrictScalars ℝ) = V T
    rw [← hConj,original_model_adjoint_coefficient_retraction_full_value]
  rw [hTV]
  apply original_color_eq_of_all_original_fiber_actions
  intro x
  let z := U.symm x
  have hRead : ASDReference.endCoefficient E true q z = x :=
    (hU z).symm.trans (U.apply_symm_apply x)
  have hz : E.outer.symmL ℂ q.val x = z := by
    have hr := original_actual_end_framing_inverse_value E true q hb z
    rw [hRead] at hr
    exact hr
  have hs := original_actual_endomorphism_coefficient_full_value E true q hb T x
  change originalActualEndomorphismCoefficient E true q T x =
    ASDReference.endCoefficient E true q (ASDAdjoint.AdjointFiber.toEnd _ T (E.outer.symmL ℂ q.val x)) at hs
  rw [hz] at hs
  rw [hConj]
  exact hs.trans ((hAction z).symm.trans (congrArg (matrixAction (B : Matrix2)) hRead))

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open FloerPerturbations
attribute [local instance] LieRing.ofAssociativeRing
open private matrixAction from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

/-- The zeroth genuine outgoing native core coefficient equals the B1754
physical body restriction's normalized reference increment on every
real slice over the original outgoing cone. -/
private theorem same_native_core_zeroth_slot_is_original_normalized_B1754_slice
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ a : CobordismPerturbations.ConnectionCore S,
      ∀ off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk),
      ∃ Rbody : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a),
        ∀ (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B),
          sameCoreAxialCoefficient S a off 0 t.val y = normalizedNativeBodySlice S a Rbody t ht y := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro a off
  obtain ⟨Rbody,hRbody⟩ := the_original_perturbed_core_has_its_actual_end_restrictions S hGeom a
  refine ⟨Rbody,?_⟩
  intro t ht y
  let p : UnitS3 × Completion.PositiveTime := (y.val,t)
  let q := ASDGeometry.endPoint G true p (off y t)
  let Y := ASDGeometry.endKnot (K := K) true
  have hY : ASDGeometry.endBoundaryPoint G true p (off y t) = y := Subtype.ext rfl
  apply PiLp.ext
  intro i
  let w := patchedConeFrame Y (ν : ℝ) 1 y i
  let V : TangentSpace Completion.ambientEndModel p := (w,0)
  let Q := a.val.val q ![ASDGeometry.endVector G true p (off y t) V]
  let R := Rbody.connection true t ht
  let B : su2 := ⟨R.val y w - (S.boundary true).val y w,
    su2.sub_mem (R.property.1 y w) ((S.boundary true).property.1 y w)⟩
  have hSpatial : ASDGeometry.endSpatialVector G true p (off y t) V = w :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G true p (off y t) V
  have hRead := actual_native_hilbert_color_of_same_physical_framed_action S.bundle p (off y t) Q B
  have hAll (z : S.bundle.Fiber q) : matrixAction (B : Matrix2) (ASDReference.endCoefficient S.bundle true q z) =
      ASDReference.endCoefficient S.bundle true q (ASDAdjoint.AdjointFiber.toEnd _ Q z) := by
    have h := hRbody true t ht p rfl (off y t) V rfl z
    dsimp only at h
    rw [hSpatial,hY] at h
    exact h
  change sameCoreAxialCoefficient S a off 0 t.val y i = _
  rw [sameCoreAxialCoefficient_positive_literal S a off 0 t ht y i]
  simp only [Fin.val_zero,Nat.not_lt_zero,if_false,CovariantSobolev.jetAt,
    CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self,
    normalizedNativeBodySlice,PiLp.toLp_apply]
  change AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficientLinear S.bundle true q
      (a.val.val q (fun j : Fin 1 => actualEndMetricFrame S true p (off y t) 1 i.succ))) =
    SU2HilbertTrace.toActual.symm B
  have hSlot :
      (fun _ : Fin 1 => actualEndMetricFrame S true p (off y t) 1 i.succ) =
        ![ASDGeometry.endVector G true p (off y t) V] := by
    funext j
    fin_cases j
    simp only [actualEndMetricFrame,Fin.cons_succ,hY,V,w]
    rfl
  rw [hSlot]
  exact hRead hAll

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u

open private endColorProjection real_restriction_is_the_same_endomorphism from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

/-- A locally smooth evaluation of the actual adjoint tensor is extended
only for the original native connection's smooth-section test.  The physical
core a itself is not assumed to be compactly supported or modified. -/
private theorem extend_original_smooth_adjoint_evaluation_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : P) (U : Set P), IsOpen U → q ∈ U → ∀ T : ASDAdjoint.Section E,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x,T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U →
      ∃ Tg : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Tg ∧
        ∀ᶠ x in 𝓝 q, Tg x = T x := by
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro q U hu hq T hT
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hu.mem_nhds hq)
  refine ⟨fun x => χ x • T x,?_,?_⟩
  · change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x,χ x • T x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
    exact χ.contMDiff.contMDiffOn.smul_section_of_tsupport hu hχ hT
  · filter_upwards [χ.eventuallyEq_one] with x hx
    have hx' : χ x = 1 := hx
    simp only [hx',one_smul]

/-- The already verified original adjoint fiber read is smooth at the
same outgoing product point, in the same Hilbert color and normalization. -/
private theorem original_hilbert_colored_end_value_is_smooth_at_actual_point
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      let I := AdjointModelIdentification.modelIdentification.val
      let f := fun p : UnitS3 × Completion.PositiveTime =>
        I (originalModelAdjointCoefficientRetraction
           ((originalActualAdjointEndSection E true T p).restrictScalars ℝ))
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (_hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk)),
        ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f p := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro T hT p hp
  let I := AdjointModelIdentification.modelIdentification.val
  let f := fun p : UnitS3 × Completion.PositiveTime =>
    I (originalModelAdjointCoefficientRetraction
       ((originalActualAdjointEndSection E true T p).restrictScalars ℝ))
  let W := originalActualAdjointEndSection E true T
  have hW := original_actual_adjoint_endSection_smooth E J true T hT p hp
  have hf : f = endColorProjection ∘ W := by
    funext q
    change I (originalModelAdjointCoefficientRetraction ((W q).restrictScalars ℝ)) =
      I (originalModelAdjointCoefficientRetraction (W q))
    rw [real_restriction_is_the_same_endomorphism]
  change ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f p
  rw [hf]
  exact endColorProjection.contDiff.contMDiff.contMDiffAt.comp p hW

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u

open private liftTime from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- The actual original adjoint covariant derivative in the native axial
direction is the strong Hilbert derivative of the exact native end color.
The branch of liftTime at nonpositive times is irrelevant to this germ. -/
private theorem original_pure_axial_native_connection_gives_actual_strong_color_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      let I := AdjointModelIdentification.modelIdentification.val
      let f := fun p : UnitS3 × Completion.PositiveTime =>
        I (originalModelAdjointCoefficientRetraction
           ((originalActualAdjointEndSection E true T p).restrictScalars ℝ))
      ∀ (y : UnitS3) (r : Completion.PositiveTime) (_hr : 1 < r.val)
        (hp : ASDGeometry.openEndMap (d := disk) true (y,r) ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G true (y,r) hp
        let ax := ASDGeometry.endVector G true (y,r) hp (0,1)
        HasDerivAt (fun t => f (y,liftTime r t))
          (I (originalActualAdjointEndCoefficient E true q (S.nativeAdjoint.val T q ax))) r.val := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro T hT y r hr hp
  let I := AdjointModelIdentification.modelIdentification.val
  let f := fun p : UnitS3 × Completion.PositiveTime =>
    I (originalModelAdjointCoefficientRetraction
       ((originalActualAdjointEndSection E true T p).restrictScalars ℝ))
  let q := ASDGeometry.endPoint G true (y,r) hp
  let ax := ASDGeometry.endVector G true (y,r) hp (0,1)
  have hC : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f (y,r) :=
    original_hilbert_colored_end_value_is_smooth_at_actual_point S T hT (y,r) hp
  have hDer := original_actual_end_colored_ray_has_ordinary_derivative y r f hC
  have hNative := (actual_adjoint_colored_axial_is_ordinary S hGeom T hT (y,r) hr hp).2
  change I (originalActualAdjointEndCoefficient E true q (S.nativeAdjoint.val T q ax)) =
    mvfderiv Completion.ambientEndModel f (y,r) (0,1) at hNative
  rwa [hNative]

/-- The next coefficient uses the same spatial column; the leading slot is
indeed the outgoing axial field, and the tail is the unchanged old tuple. -/
private def actual_body_axial_slot (k : ℕ) (i : Fin 3)
    (j : Fin (CovariantSobolev.tensorRank 1 k)) : Fin 4 :=
  if j.val < k then 0 else i.succ

private theorem actual_body_axial_slot_tail (k : ℕ) (i : Fin 3)
    (j : Fin (CovariantSobolev.tensorRank 1 k)) :
    actual_body_axial_slot (k+1) i j.succ = actual_body_axial_slot k i j := by
  have h : j.succ.val < k + 1 ↔ j.val < k := Nat.succ_lt_succ_iff
  simp only [actual_body_axial_slot,h]

private theorem actual_body_axial_slot_first (k : ℕ) (i : Fin 3) :
    actual_body_axial_slot (k+1) i
      (show Fin (CovariantSobolev.tensorRank 1 (k+1)) from
        (0 : Fin (CovariantSobolev.tensorRank 1 k + 1))) = 0 := by
  simp [actual_body_axial_slot]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
open KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open private liftTime liftTime_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private liftedEnd liftedEnd_eq liftedEnd_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

/-- Strong real derivative of the exact native core slot in direction +r. -/
private theorem actual_body_native_axial_slot_has_genuine_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk)),
      ∀ (k : ℕ) (hk : k < 2) (r : Completion.PositiveTime) (_hr : 1 < r.val) (y : B) (i : Fin 3),
        HasDerivAt (fun t => sameCoreAxialCoefficient S a off ⟨k,by omega⟩ t y i)
          (sameCoreAxialCoefficient S a off ⟨k+1,by omega⟩ r.val y i) r.val := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro a off k hk r hr y i
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let T := a.val.val
  let hT := a.val.property.1
  let I := AdjointModelIdentification.modelIdentification.val
  let q (t : Completion.PositiveTime) := ASDGeometry.endPoint G true (y.val,t) (off y t)
  let R (t : Completion.PositiveTime) := actualEndMetricFrame S true (y.val,t) (off y t) 1
  let read (t : Completion.PositiveTime) (b : ASDAdjoint.Fiber E (q t)) :=
    I (originalActualAdjointEndCoefficient E true (q t) b)
  let j₀ : Fin 3 := ⟨k,by omega⟩
  let j₁ : Fin 3 := ⟨k+1,by omega⟩
  let b₀ : Fin (CovariantSobolev.tensorRank 1 (k+1)) := (0 : Fin (CovariantSobolev.tensorRank 1 k + 1))
  let Tk := smoothJetTensor E J g A D T hT k
  obtain ⟨U,X,hOpen,hq,hSmooth,hRay,hLC⟩ :=
    original_physical_axial_and_spatial_cone_slots_are_parallel_at_the_same_germ S hGeom y r hr (off y)
  let Y (l : Fin (CovariantSobolev.tensorRank 1 (k+1))) := X (actual_body_axial_slot (k+1) i l)
  let Tloc : ASDAdjoint.Section E := fun p => Tk p (fun l => Y l.succ p)
  have hSmoothT := tensorEvaluation_contMDiffOn E J Tk (smoothJetTensor_smooth E J g A D T hT k)
    U hOpen (fun l => Y l.succ) (fun l => hSmooth _)
  obtain ⟨Tg,hTg,hNear⟩ :=
    extend_original_smooth_adjoint_evaluation_germ E J (q r) U hOpen hq Tloc hSmoothT
  have hgMD : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel))
      (fun p => (⟨p,Tg p⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (q r) :=
    hTg.contMDiffAt.mdifferentiableAt (by simp)
  have hlMD := ((hSmoothT (q r) hq).contMDiffAt (hOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hCov := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hgMD hlMD
    (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 (q r)) hNear
  have hFirst : actual_body_axial_slot (k+1) i b₀ = 0 := actual_body_axial_slot_first k i
  have hSteps (l : Fin (CovariantSobolev.tensorRank 1 k)) :
      CovariantSobolev.leviCivitaFormula g (Y l.succ) (Y b₀) (q r) = 0 := by
    change CovariantSobolev.leviCivitaFormula g (X (actual_body_axial_slot (k+1) i l.succ))
      (X (actual_body_axial_slot (k+1) i b₀)) (q r) = 0
    rw [hFirst]
    exact hLC _
  have hYN (l : Fin (CovariantSobolev.tensorRank 1 (k+1))) :
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,Y l x⟩ : TangentBundle (𝓡 4) M)) (q r) :=
    (((hSmooth (actual_body_axial_slot (k+1) i l)) (q r) hq).contMDiffAt
      (hOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hNative := actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots
    E J g A D T hT k (q r) Y hYN hSteps
  have hAt := hRay.self_of_nhds.2
  have hAx : Y b₀ (q r) = ASDGeometry.endVector G true (y.val,r) (off y r) (0,1) := by
    change X (actual_body_axial_slot (k+1) i b₀) (q r) = _
    rw [hFirst,hAt]
    rfl
  have hNext : D.val Tg (q r) (ASDGeometry.endVector G true (y.val,r) (off y r) (0,1)) =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (k+1) (q r)
        (fun l => R r (actual_body_axial_slot (k+1) i l)) := by
    rw [← hAx]
    have he : D.val Tg (q r) (Y b₀ (q r)) = D.val Tloc (q r) (Y b₀ (q r)) := by rw [hCov]
    exact he.trans (hNative.trans (congrArg _ (funext fun l => hAt _)))
  let f := fun p : UnitS3 × Completion.PositiveTime =>
    I (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection E true Tg p).restrictScalars ℝ))
  have hDer := original_pure_axial_native_connection_gives_actual_strong_color_derivative S hGeom
    Tg hTg y.val r hr (off y r)
  have hLt : liftTime r r.val = r := by
    unfold liftTime
    rw [dite_eq_left (show (0 : ℝ) < r.val from r.property)]
  have hlift : Tendsto (liftTime r) (𝓝 r.val) (𝓝 r) := by
    have h := (liftTime_smooth r r.property).continuousAt.tendsto
    simpa only [hLt] using h
  have hQR : Tendsto q (𝓝 r) (𝓝 (q r)) := by
    let e := liftedEnd G true (q r)
    let p (t : Completion.PositiveTime) : UnitS3 × Completion.PositiveTime := (y.val,t)
    have hp : Continuous p := continuous_const.prodMk continuous_id
    have he : ContinuousAt e (p r) :=
      (liftedEnd_smooth G true (q r) (y.val,r) (off y r)).continuousAt
    have hh : Tendsto (e ∘ p) (𝓝 r) (𝓝 (e (p r))) := (he.comp hp.continuousAt).tendsto
    have hq' : e (p r) = q r := liftedEnd_eq G true (q r) (y.val,r) (off y r)
    rw [hq'] at hh
    exact hh.congr' (Eventually.of_forall fun t => liftedEnd_eq G true (q r) (y.val,t) (off y t))
  have hReal : (fun t => sameCoreAxialCoefficient S a off j₀ t y i)
      =ᶠ[𝓝 r.val] (fun t => f (y.val,liftTime r t)) := by
    filter_upwards [Ioi_mem_nhds hr,hlift.eventually hRay,(hQR.comp hlift).eventually hNear]
      with t ht hField hTgEq
    let tPos := liftTime r t
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans (show 1 < t from ht)
    have htPos : t ∈ Completion.PositiveTime := by
      change (0 : ℝ) < t
      exact ht0
    have hTPos : tPos = (⟨t,htPos⟩ : Completion.PositiveTime) := by
      unfold tPos liftTime
      rw [dite_eq_left ht0]
    have hrPos : 1 < tPos.val := by rw [hTPos]; exact ht
    have hread := (actual_adjoint_colored_axial_is_ordinary S hGeom Tg hTg (y.val,tPos) hrPos (off y tPos)).1
    change f (y.val,tPos) = read tPos (Tg (q tPos)) at hread
    change Tg (q tPos) = Tloc (q tPos) at hTgEq
    have hJ := congrFun (smoothJetTensor_full_value E J g A D T hT k (q tPos))
      (fun l => R tPos (actual_body_axial_slot k i l))
    have hslots : (fun l : Fin (CovariantSobolev.tensorRank 1 k) => Y l.succ (q tPos)) =
        fun l => R tPos (actual_body_axial_slot k i l) := by
      funext l
      change X (actual_body_axial_slot (k+1) i l.succ) (q tPos) = _
      rw [actual_body_axial_slot_tail]
      exact hField.2 _
    have htime : tPos.val = t := congrArg Subtype.val hTPos
    have hReadLit := sameCoreAxialCoefficient_positive_literal S a off j₀ tPos hrPos y i
    change sameCoreAxialCoefficient S a off j₀ tPos.val y i =
      read tPos (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T k (q tPos)
        (fun l => if l.val < k then R tPos 0 else R tPos i.succ)) at hReadLit
    rw [htime] at hReadLit
    have htag : (fun l : Fin (CovariantSobolev.tensorRank 1 k) =>
        if l.val < k then R tPos 0 else R tPos i.succ) =
        fun l => R tPos (actual_body_axial_slot k i l) := by
      funext l
      by_cases h : l.val < k
      · simp only [actual_body_axial_slot,ite_eq_left h]
      · simp only [actual_body_axial_slot,ite_eq_right h]
    rw [hReadLit,hread,hTgEq]
    unfold Tloc
    rw [hslots,htag]
    exact congrArg (read tPos) hJ.symm
  have hLast : read r (D.val Tg (q r) (ASDGeometry.endVector G true (y.val,r) (off y r) (0,1))) =
      sameCoreAxialCoefficient S a off j₁ r.val y i := by
    have hLit := sameCoreAxialCoefficient_positive_literal S a off j₁ r hr y i
    change sameCoreAxialCoefficient S a off j₁ r.val y i =
      read r (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (k+1) (q r)
        (fun l => if l.val < k+1 then R r 0 else R r i.succ)) at hLit
    rw [hNext,hLit]
    apply congrArg (read r)
    apply congrArg (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (k+1) (q r))
    funext l
    by_cases h : l.val < k+1
    · simp only [actual_body_axial_slot,ite_eq_left h]
    · simp only [actual_body_axial_slot,ite_eq_right h]
  change HasDerivAt (fun t => f (y.val,liftTime r t))
    (read r (D.val Tg (q r) (ASDGeometry.endVector G true (y.val,r) (off y r) (0,1)))) r.val at hDer
  rw [hLast] at hDer
  exact hDer.congr_of_eventuallyEq hReal

private theorem actual_body_native_axial_has_genuine_vector_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk)),
      ∀ (k : ℕ) (hk : k < 2) (r : Completion.PositiveTime) (_hr : 1 < r.val) (y : B),
        HasDerivAt (fun t => sameCoreAxialCoefficient S a off ⟨k,by omega⟩ t y)
          (sameCoreAxialCoefficient S a off ⟨k+1,by omega⟩ r.val y) r.val := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro a off k hk r hr y
  let F (j : Fin 3) (t : ℝ) := sameCoreAxialCoefficient S a off j t y
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).symm
  have h : HasDerivAt (fun t i => F ⟨k,by omega⟩ t i)
      (fun i => F ⟨k+1,by omega⟩ r.val i) r.val :=
    hasDerivAt_pi.mpr (fun i => actual_body_native_axial_slot_has_genuine_derivative S hGeom a off k hk r hr y i)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r.val h

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u v₁ v₂

/-- Domination after the original B2481 ambient-to-cylinder measure read.
This is the analytic transfer lemma, used below with the verified original
core and its same native cone coefficient norm. -/
private theorem same_physical_outgoing_cylinder_domination_supplies_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    {N : Type v₁} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {E : Type v₂} [NormedAddCommGroup E] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    let μ := patchedConeMeasure Y (ν : ℝ)
    let σ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let m := σ.prod μ
    ∀ (off : ∀ (y : B) (t : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk)),
      ∀ (major : P → N) (f : ℝ × B → E),
        let row (z : ℝ × B) := if ht : (1 : ℝ) < z.1 then
          let t : Completion.PositiveTime := ⟨z.1,by
            change (0 : ℝ) < z.1
            exact zero_lt_one.trans (show (1 : ℝ) < z.1 from ht)⟩
          major (ASDGeometry.endPoint G true (z.2.val,t) (off z.2 t))
          else 0
        MemLp major 2 S.measure → AEStronglyMeasurable f m →
        (∀ z, ‖f z‖ ≤ 3 * ‖row z‖) → MemLp f 2 m := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI : MeasurableSpace P := borel P
  dsimp only
  intro off major f hMaj hF hDom
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let μ := patchedConeMeasure Y (ν : ℝ)
  let σ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  let row (z : ℝ × B) := if ht : (1 : ℝ) < z.1 then
    let t : Completion.PositiveTime := ⟨z.1,by
      change (0 : ℝ) < z.1
      exact zero_lt_one.trans (show (1 : ℝ) < z.1 from ht)⟩
    major (ASDGeometry.endPoint G true (z.2.val,t) (off z.2 t))
    else 0
  have hRow : MemLp row 2 (σ.prod μ) :=
    actual_outgoing_body_product_memLp S hGeom 2 off major hMaj
  have hM : MemLp (fun z => (3 : ℝ) • row z) 2 (σ.prod μ) := hRow.const_smul (3 : ℝ)
  apply hM.mono hF
  exact Eventually.of_forall fun z => by
    change ‖f z‖ ≤ ‖(3 : ℝ) • row z‖
    rw [norm_smul,Real.norm_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    exact hDom z

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u
private theorem original_body_actual_jet_rows_are_MemLp_in_the_same_cylinder
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (j : Fin 3),
      MemLp (fun z : ℝ × B => sameCoreAxialCoefficient S a off j z.1 z.2) 2
        (((volume : Measure ℝ).restrict (Ioi 1)).prod
          (patchedConeMeasure (ASDGeometry.endKnot (K := K) true) (ν : ℝ))) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))

  dsimp only
  intro a off j
  let B := Complement (ASDGeometry.endKnot (K := K) true)
  let σ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  let μ := patchedConeMeasure (ASDGeometry.endKnot (K := K) true) (ν : ℝ)
  letI : MeasurableSpace M := borel M
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let W := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val
  let f (z : ℝ × B) := sameCoreAxialCoefficient S a off j z.1 z.2
  let row (z : ℝ × B) := if ht : (1 : ℝ) < z.1 then
    let t : Completion.PositiveTime := ⟨z.1,by change (0 : ℝ) < z.1; exact zero_lt_one.trans (show (1 : ℝ) < z.1 from ht)⟩
    W (ASDGeometry.endPoint G true (z.2.val,t) (off z.2 t))
    else 0
  have hW := true_original_core_already_has_its_three_unweighted_native_jets S hGeom a j
  have hf := (actual_body_axial_rows_have_same_joint_measurable_representatives S hGeom a off j).1
  have hDom (z : ℝ × B) : ‖f z‖ ≤ (3 : ℝ) * ‖row z‖ := by
    by_cases hz : (1 : ℝ) < z.1
    · let t : Completion.PositiveTime := ⟨z.1,by
        change (0 : ℝ) < z.1
        exact zero_lt_one.trans (show (1 : ℝ) < z.1 from hz)⟩
      have hnz : 1 < t.val := hz
      have hb := actual_body_axial_cone_coefficients_bounded_by_the_original_native_jet
        S hGeom a off j t hnz z.2
      simpa only [row,dite_eq_left hz] using hb
    · have hf0 : f z = 0 := by
        unfold f sameCoreAxialCoefficient
        simp only [id_eq,dite_eq_right hz]
      simp only [hf0,row,dite_eq_right hz,norm_zero,mul_zero,le_refl]
  exact same_physical_outgoing_cylinder_domination_supplies_memLp S hGeom off W f
    hW hf.aestronglyMeasurable hDom

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreConsumesItsActualZeroTrace
universe u

/-- Real output uniqueness identifies the same outgoing fiber value and its
literal normalized native expansion. It never identifies existential
restriction packages or compares distinct original cores. -/
theorem same_core_outgoing_normalized_slice_is_independent_of_original_restriction_output
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (a : CobordismPerturbations.ConnectionCore S)
    (R R' : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (r : Completion.PositiveTime) (hr : 1 < r.val) :
    R'.connection true r hr = R.connection true r hr ∧
      normalizedNativeBodySlice S a R r hr = normalizedNativeBodySlice S a R' r hr := by
  have h : R'.connection true r hr = R.connection true r hr :=
    R.unique true r hr (R'.connection true r hr) (R'.equation true r hr)
  refine ⟨h,?_⟩
  funext y
  apply PiLp.ext
  intro i
  simp only [normalizedNativeBodySlice,PiLp.toLp_apply]
  apply congrArg SU2HilbertTrace.toActual.symm
  apply Subtype.ext
  dsimp only
  rw [h]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreConsumesItsActualZeroTrace

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
universe u

open FloerPerturbations FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
open Pro002Resume.OriginalEndSmoothMap
open private cutoffAt from
  KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet


open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

/-- Prospective literal: same physical outgoing connection core and the exact
three ambient axial reads. There are no assumed Hilbert curves, derivative
hypotheses, transferred jet integrability hypotheses or new core restrictions. -/
def ExpectedWholeB2775 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    let μ := patchedConeMeasure Y (ν : ℝ)
    let σ (entry : ℝ) := (volume : Measure ℝ).restrict (Ioi entry)
    let H := Lp NativeBodySliceFiber 2 μ
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y) (c : Core Y ν ell hn A k),
      coreConnection A c.val = S.boundary true →
      ∀ a : CobordismPerturbations.ConnectionCore S,
        ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
            (CobordismPerturbations.coreConnection S a))
          (off : ∀ (y : B) (t : Completion.PositiveTime),
            ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
          (F : Fin 3 → ℝ → B → NativeBodySliceFiber),
          (∀ (j : Fin 3) (t : Completion.PositiveTime), 1 < t.val →
            ∀ (y : B) (i : Fin 3),
              let p : UnitS3 × Completion.PositiveTime := (y.val,t)
              let q := ASDGeometry.endPoint G true p (off y t)
              let fr := actualEndMetricFrame S true p (off y t) 1
              (F j t.val y) i =
                AdjointModelIdentification.modelIdentification.val
                  (originalActualAdjointEndCoefficientLinear S.bundle true q
                    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                      S.nativeAdjoint.val a.val.val j.val q
                        (fun l : Fin (CovariantSobolev.tensorRank 1 j.val) =>
                          if l.val < j.val then fr 0 else fr i.succ)))) ∧
          (∀ (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B),
            F 0 t.val y = normalizedNativeBodySlice S a Rbody t ht y) ∧
          (∀ (t : ℝ), 1 < t → ∀ (y : B),
            HasDerivAt (fun r => F 0 r y) (F 1 t y) t ∧
            HasDerivAt (fun r => F 1 r y) (F 2 t y) t) ∧
          (∀ j : Fin 3, MemLp (fun p : ℝ × B => F j p.1 p.2) 2 ((σ 1).prod μ)) ∧
          ∀ (entry : ℝ), 1 ≤ entry →
            let X₀ := Configuration Y ν ell hn A 0
            let J₀ := @nativeStrongBoundaryZeroJet Y ν ell 0 hn A
            let c₀ : X₀ := forgetPositiveCoreJets c
            let Lift := liftNativeSpatialTape Y (ν : ℝ)
            ∃ (P DP : ℝ → H) (U : Bool → Lp H 2 (σ entry)),
              Continuous P ∧ Continuous DP ∧
              (∀ t, entry < t →
                (fun y => P t y) =ᵐ[μ] F 0 t ∧
                (fun y => DP t y) =ᵐ[μ] F 1 t ∧
                HasDerivAt P (DP t) t) ∧
              (fun t => U false t) =ᵐ[σ entry] P ∧ (fun t => U true t) =ᵐ[σ entry] DP ∧
              ∃ out : ℝ → X₀,
                ContinuousOn out (Ioi entry) ∧ Tendsto out atTop (𝓝 c₀) ∧
                (∀ t, entry < t →
                  J₀ (out t) - J₀ c₀ = Lift (P t) ∧
                  dist (out t) c₀ ^ 2 ≤ ∫ s in Ioi t, (‖P s‖ ^ 2 + ‖DP s‖ ^ 2)) ∧
                ∀ (r : Completion.PositiveTime) (hr : 1 < r.val), entry < r.val →
                  ∃ q : ℕ → Core Y ν ell hn A 0,
                    (∀ j y v, (coreConnection A (q j).val).val y v =
                      (S.boundary true).val y v + cutoffAt Y j y •
                        ((Rbody.connection true r hr).val y v - (S.boundary true).val y v)) ∧
                    Tendsto (fun j => (q j : X₀)) atTop (𝓝 (out r.val))


set_option maxHeartbeats 7000000 in
theorem the_same_original_body_core_supplies_its_actual_axial_L2_trace :
    ExpectedWholeB2775.{u} := by
  unfold ExpectedWholeB2775
  intro K disk ν omega S hGeom
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  dsimp only
  intro ell k hn A c hCenter a
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let μ := patchedConeMeasure Y (ν : ℝ)
  let σ (b : ℝ) := (volume : Measure ℝ).restrict (Ioi b)
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Y hν
  let off (y : B) (r : Completion.PositiveTime) :
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk) :=
    actual_boundary_cylinder_is_off_surface G true (y,r)
  let F := sameCoreAxialCoefficient S a off
  obtain ⟨R₀,hZero₀⟩ := same_native_core_zeroth_slot_is_original_normalized_B1754_slice S hGeom a off
  obtain ⟨R,hUse⟩ := the_same_physical_body_cuts_complete_in_their_actual_zero_order_trace
    S hGeom ell k hn A c hCenter a
  have hZero (r : Completion.PositiveTime) (hr : 1 < r.val) (y : B) :
      F 0 r.val y = normalizedNativeBodySlice S a R r hr y :=
    (hZero₀ r hr y).trans ((congrFun (SameOriginalBodyCoreConsumesItsActualZeroTrace.same_core_outgoing_normalized_slice_is_independent_of_original_restriction_output S a R₀ R r hr).2 y))
  have hDer (t : ℝ) (ht : 1 < t) (y : B) :
      HasDerivAt (fun r => F 0 r y) (F 1 t y) t ∧
      HasDerivAt (fun r => F 1 r y) (F 2 t y) t := by
    let r : Completion.PositiveTime := ⟨t,zero_lt_one.trans ht⟩
    exact ⟨actual_body_native_axial_has_genuine_vector_derivative S hGeom a off 0 (by decide) r ht y,
      actual_body_native_axial_has_genuine_vector_derivative S hGeom a off 1 (by decide) r ht y⟩
  have hMP (j : Fin 3) : MemLp (fun z : ℝ × B => F j z.1 z.2) 2 ((σ 1).prod μ) :=
    original_body_actual_jet_rows_are_MemLp_in_the_same_cylinder S hGeom a off j
  refine ⟨R,off,F,?_,hZero,hDer,hMP,?_⟩
  · intro j t ht y i
    exact sameCoreAxialCoefficient_positive_literal S a off j t ht y i
  intro entry he
  let H := Lp NativeBodySliceFiber 2 μ
  have hm (j : Fin 3) : Measurable (fun z : ℝ × B => F j z.1 z.2) :=
    (actual_body_axial_rows_have_same_joint_measurable_representatives S hGeom a off j).1
  have hTailSubset : Ioi entry ⊆ Ioi (1 : ℝ) := by
    intro t ht
    exact he.trans_lt ht
  have hMC (j : Fin 3) : MemLp (fun z : B × ℝ => F j z.2 z.1) 2 (μ.prod (σ entry)) := by
    have hle : σ entry ≤ σ 1 := Measure.restrict_mono_set _ hTailSubset
    have h0 := (hMP j).mono_measure (Measure.prod_mono hle le_rfl)
    have hswap : MeasurePreserving (Prod.swap : B × ℝ → ℝ × B) (μ.prod (σ entry)) ((σ entry).prod μ) :=
      ⟨measurable_swap,Measure.prod_swap⟩
    exact h0.comp_measurePreserving hswap
  have hMeas (t : ℝ) (_ht : entry < t) :
      AEStronglyMeasurable (F 0 t) μ ∧ AEStronglyMeasurable (F 1 t) μ :=
    ⟨((hm 0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
     ((hm 1).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable⟩
  have hCont (y : B) : ContinuousOn (fun t => F 2 t y) (Ioi entry) :=
    ((actual_body_axial_rows_have_same_joint_measurable_representatives S hGeom a off 2).2 y).mono
      hTailSubset
  obtain ⟨P,DP,U,hPC,hDPC,hRows,hU,hDU⟩ :=
    OriginalBodyTemporalSobolevTraceAuthoring.actual_product_H2_supplies_native_strong_L2_trace
      (μ := μ) entry (F 0) (F 1) (F 2) (hMC 0) (hMC 1) (hMC 2) hMeas
        (fun t ht y => hDer t (he.trans_lt ht) y) hCont
  have hP (r : Completion.PositiveTime) (hr : 1 < r.val) (ht : entry < r.val) :
      (fun y => P r.val y) =ᵐ[μ] normalizedNativeBodySlice S a R r hr :=
    (hRows r.val ht).1.trans (Eventually.of_forall (hZero r hr))
  refine ⟨P,DP,U,hPC,hDPC,hRows,hU,hDU,?_⟩
  exact hUse entry he P DP U hP hPC hDPC (fun t ht => (hRows t ht).2.2) hU hDU

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


-- Original strict literal scope (not a proof or a change in the original declaration).
open FloerPerturbations FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyTraceReadsTheSameStrongRightCenter
open Pro002Resume.OriginalEndSmoothMap
open private cutoffAt from
  KnotHolonomy.ProofExecution20261113.OriginalEndBoundedCurlDivSlicesRecoverTheirActualFullJet


open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
