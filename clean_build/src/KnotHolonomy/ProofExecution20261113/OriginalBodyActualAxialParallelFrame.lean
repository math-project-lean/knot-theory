import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms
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

open private derivative_matrix_isUnit from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- Preserve the exact B2355 coordinate selected by the verified zero-row
provider.  Its existing true inverse germ certifies the original Jacobian,
and an actual open partial inverse can then be used on an entire smaller
open domain.  No independent coordinate or frame is selected. -/
private theorem original_selected_coordinate_opens_as_same_partial_chart
    (f inv : Model 4 → Model 4) (x : Model 4)
    (hf : ContDiffAt ℝ ∞ f x) (hi : ContDiffAt ℝ ∞ inv (f x))
    (hLeft : inv ∘ f =ᶠ[𝓝 x] id) :
    (IsUnit (Matrix.of (fun r j : Fin 4 =>
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j) r)).det) ∧
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      (e : Model 4 → Model 4) = f ∧ x ∈ e.source := by
  let L := fderiv ℝ f x
  have hD := hf.differentiableAt (by simp)
  have hI := hi.differentiableAt (by simp)
  have hComp := fderiv_comp x hI hD
  rw [hLeft.fderiv_eq, fderiv_id] at hComp
  have hInj : Function.Injective L :=
    (show Function.LeftInverse (fderiv ℝ inv (f x)) L from fun v =>
      (DFunLike.congr_fun hComp v).symm).injective
  refine ⟨derivative_matrix_isUnit L hInj,?_⟩
  let E : Model 4 ≃L[ℝ] Model 4 :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hInj rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt f (E : Model 4 →L[ℝ] Model 4) x := hD.hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph f hd (by simp),rfl,hf.mem_toOpenPartialHomeomorph_source hd (by simp)⟩

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

/-- Actual C∞ of the SAME chosen chart inverse at every nearby point,
from local smooth invertibility at that point.  No inference from
'ContDiffAt ∞' at a single center to C∞ on a neighborhood is used. -/
private theorem actual_original_open_partial_inverse_smooth_at_each_native_point
    (f : Model 4 → Model 4) (e : OpenPartialHomeomorph (Model 4) (Model 4))
    (he : (e : Model 4 → Model 4) = f) (z : Model 4) (hz : z ∈ e.source)
    (hf : ContDiffAt ℝ ∞ f z)
    (hdet : IsUnit (Matrix.of (fun r j : Fin 4 =>
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ j) r)).det) :
    ContDiffAt ℝ ∞ e.symm (f z) := by
  obtain ⟨i, hi, hLeft, hRight⟩ := local_inverse_for_b2355_coordinate_itself f z hf hdet
  have hz' : i (f z) = z := hLeft.self_of_nhds
  have hNear : ∀ᶠ w in 𝓝 (f z), i w ∈ e.source :=
    hi.continuousAt.tendsto.eventually (hz'.symm ▸ e.open_source.mem_nhds hz)
  have hEq : e.symm =ᶠ[𝓝 (f z)] i := by
    filter_upwards [hNear,hRight] with w hw hww
    change f (i w) = w at hww
    have hE : e (i w) = w := (congrFun he (i w)).trans hww
    calc
      e.symm w = e.symm (e (i w)) := congrArg e.symm hE.symm
      _ = i w := e.left_inv hw
  exact hi.congr_of_eventuallyEq hEq

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

/-- Native rank persists on a neighborhood for the same original ambient
column matrix. It is just the continuity of its determinant, not a new
assumption on every neck point. -/
private theorem actual_native_coordinate_matrix_stays_invertible_near_center
    (f : Model 4 → Model 4) (x : Model 4) (hf : ContDiffAt ℝ ∞ f x) :
    let J (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun r j =>
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ j) r)
    IsUnit (J x).det → ∀ᶠ z in 𝓝 x, IsUnit (J z).det := by
  intro J h
  have hC : ContinuousAt (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).continuousAt
  have hJ : ContinuousAt J x := by
    apply continuousAt_pi.mpr
    intro r
    apply continuousAt_pi.mpr
    intro j
    let P := (EuclideanSpace.proj (𝕜 := ℝ) r).comp
      (ContinuousLinearMap.apply ℝ (Model 4) (EuclideanSpace.basisFun (Fin 4) ℝ j))
    exact P.continuous.continuousAt.comp hC
  have hDetMap : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) := by fun_prop
  have hDet : ContinuousAt (fun z => (J z).det) x :=
    hDetMap.continuousAt.comp hJ
  have hs : ({0}ᶜ : Set ℝ) ∈ 𝓝 (J x).det :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa only [mem_compl_iff,mem_singleton_iff] using isUnit_iff_ne_zero.mp h)
  filter_upwards [hDet.tendsto.eventually hs] with z hz
  exact isUnit_iff_ne_zero.mpr hz

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open private spatialRead timeRead endParameter parameter_smooth parameter_derivative liftTime inverseFrameMap
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private liftedEnd liftedEnd_eq liftedEnd_smooth liftedEnd_derivative
  from KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

/-- The selected original coordinate is locally C∞ at *every* nearby point
because it is the physical lifted open-end map there.  The column formula
holds on that same neighborhood and uses the original endVector. -/
private theorem selected_original_end_coordinates_smooth_on_actual_physical_germ
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let End := UnitS3 × Completion.PositiveTime
    ∀ (p : End) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk))
      (F : End → P),
      let q := ASDGeometry.endPoint G true p hp
      let b := ASDGeometry.endBoundaryPoint G true p hp
      let s := extChartAt (𝓡 3) b
      let e := extChartAt (𝓡 4) q
      let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
      let par := endParameter b p.2
      let f := F ∘ par
      F p = q →
      (∀ᶠ z in 𝓝 p,
        ∃ hz : ASDGeometry.openEndMap (d := disk) true z ∉ range (Completion.surfaceMap disk),
          F z = ASDGeometry.endPoint G true z hz) →
      ∀ᶠ z in 𝓝 x,
        spatialRead z ∈ s.target ∧ 1 < timeRead z ∧ f z ∈ e.source ∧
        ContDiffAt ℝ ∞ (e ∘ f) z ∧
        ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧
        ∃ hz : ASDGeometry.openEndMap (d := disk) true (par z) ∉ range (Completion.surfaceMap disk),
          f z = ASDGeometry.endPoint G true (par z) hz ∧
          ∀ v : Model 4,
            mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f z v =
              ASDGeometry.endVector G true (par z) hz
                (inverseFrameMap b (spatialRead z) (spatialRead v),timeRead v) := by
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p ht hp F
  let q := ASDGeometry.endPoint G true p hp
  let b := ASDGeometry.endBoundaryPoint G true p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let par := endParameter b p.2
  let f := F ∘ par
  intro hF0 hFnear
  have hSpatial : spatialRead x = s b := by ext i; rfl
  have hTime : timeRead x = p.2.val := rfl
  have hSource : spatialRead x ∈ s.target := by
    rw [hSpatial]
    exact mem_extChartAt_target b
  have hPositive : 0 < timeRead x := hTime.symm ▸ zero_lt_one.trans ht
  have hPar0 : par x = p := by
    apply Prod.ext
    · change (s.symm (spatialRead x)).val = p.1
      rw [hSpatial,s.left_inv (mem_extChartAt_source b)]
      rfl
    · change liftTime p.2 (timeRead x) = p.2
      rw [hTime]
      unfold liftTime
      rw [dite_eq_left (show (0 : ℝ) < p.2.val from zero_lt_one.trans ht)]
  have hPar : ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞ par x :=
    parameter_smooth b p.2 hSource hPositive
  have hParNear : Tendsto par (𝓝 x) (𝓝 p) := hPar0 ▸ hPar.continuousAt.tendsto
  have hLift : F =ᶠ[𝓝 p] liftedEnd G true q :=
    hFnear.mono fun t ⟨hsafe,heq⟩ => heq.trans (liftedEnd_eq G true q t hsafe).symm
  have hActualSmooth : ∀ᶠ v in 𝓝 p,
      ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ F v := by
    filter_upwards [hLift.eventuallyEq_nhds,hFnear] with v hv ⟨hsafe,_⟩
    exact (liftedEnd_smooth G true q v hsafe).congr_of_eventuallyEq hv
  have hfChart0 : F p ∈ e.source := hF0.symm ▸ mem_extChartAt_source q
  have hfChart : ∀ᶠ v in 𝓝 p, F v ∈ e.source :=
    hActualSmooth.self_of_nhds.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hfChart0)
  have hSpaceNear : ∀ᶠ z in 𝓝 x, spatialRead z ∈ s.target :=
    spatialRead.continuous.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_target (I := 𝓡 3) b).mem_nhds hSource)
  have hTimeNear : ∀ᶠ z in 𝓝 x, 1 < timeRead z :=
    timeRead.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds (hTime.symm ▸ ht))
  filter_upwards [hSpaceNear,hTimeNear,hParNear.eventually hFnear,
    hParNear.eventually hLift.eventuallyEq_nhds,hParNear.eventually hActualSmooth,hParNear.eventually hfChart]
    with z hzS hzT ⟨hsafe,hF⟩ hLocal hSmoothF hzChart
  have hParam := parameter_smooth b p.2 hzS (zero_lt_one.trans hzT)
  have hSm : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f z := hSmoothF.comp z hParam
  change f z ∈ e.source at hzChart
  have hzChart' : f z ∈ (chartAt (Model 4) q).source := by
    simpa only [e,extChartAt_source] using hzChart
  have hSC : ContDiffAt ℝ ∞ (e ∘ f) z :=
    ((contMDiffAt_extChartAt' (I := 𝓡 4) hzChart').comp z hSm).contDiffAt
  refine ⟨hzS,hzT,hzChart,hSC,hSm,hsafe,hF,?_⟩
  intro v
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (F ∘ par) z v = _
  rw [mfderiv_comp_apply z (hSmoothF.mdifferentiableAt (by simp))
      (hParam.mdifferentiableAt (by simp)),
      show mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel par z v = _ from
        parameter_derivative b p.2 hzS (zero_lt_one.trans hzT) v,
      hLocal.mfderiv_eq]
  exact liftedEnd_derivative G true q (par z) hsafe _

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

open private chart_coordinate_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

/-- Push fixed native product columns to smooth sections of the *actual*
ambient tangent bundle on an open neighborhood. The ordinary chart Hessian
and Christoffel term are kept until the verified original row cancels. -/
private theorem actual_native_pushes_have_same_values_and_covariant_axial_zero
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) :
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : M) (f : Model 4 → M) (x : Model 4) (v : Fin 4 → Model 4),
      let e := extChartAt (𝓡 4) q
      let C := e ∘ f
      ∀ inv : Model 4 → Model 4,
        f x = q → ContDiffAt ℝ ∞ C x → ContDiffAt ℝ ∞ inv (C x) →
        inv ∘ C =ᶠ[𝓝 x] id →
        (∀ᶠ w in 𝓝 x, ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧ f w ∈ e.source ∧
            ContDiffAt ℝ ∞ C w) →
        (∀ i r : Fin 4,
          (fderiv ℝ (fun w => fderiv ℝ C w (v i)) x (v 0)) r +
            ∑ a : Fin 4, ∑ b : Fin 4, CovariantSobolev.christoffel g q (C x) r a b *
              (fderiv ℝ C x (v 0)) a * (fderiv ℝ C x (v i)) b = 0) →
        ∃ (U : Set M) (X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := M)),
          IsOpen U ∧ q ∈ U ∧
          (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun z => (⟨z,X i z⟩ : TangentBundle (𝓡 4) M)) U) ∧
          (∀ᶠ w in 𝓝 x, f w ∈ U ∧ ∀ i,
            X i (f w) = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w (v i)) ∧
          ∀ i, CovariantSobolev.leviCivitaFormula g (X i) (X 0) q = 0 := by
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro q f x v inv
  let e := extChartAt (𝓡 4) q
  let C := e ∘ f
  intro hFx hCx hInv hLeft hFnear hLC
  obtain ⟨hdet,E,hE,hEx⟩ := original_selected_coordinate_opens_as_same_partial_chart C inv x hCx hInv hLeft
  have h0 : C x = e q := congrArg e hFx
  have hET : C x ∈ E.target := by
    rw [← congrFun hE x]
    exact E.map_source hEx
  have hLef : E.symm ∘ C =ᶠ[𝓝 x] id := by
    filter_upwards [E.open_source.mem_nhds hEx] with z hz
    change E.symm (C z) = z
    rw [← congrFun hE z,E.left_inv hz]
  have hinv0 : E.symm (C x) = x := hLef.self_of_nhds
  have hIT : Tendsto E.symm (𝓝 (C x)) (𝓝 x) := by
    have h := (E.symm.continuousOn.continuousAt (E.open_target.mem_nhds hET)).tendsto
    simpa only [hinv0] using h
  have hDetNear := actual_native_coordinate_matrix_stays_invertible_near_center C x hCx hdet
  have hInvSmoothAt (z : Model 4)
      (hz : z ∈ E.target)
      (hf : ContDiffAt ℝ ∞ C (E.symm z))
      (hd : IsUnit (Matrix.of (fun r j : Fin 4 =>
        fderiv ℝ C (E.symm z) (EuclideanSpace.basisFun (Fin 4) ℝ j) r)).det) :
      ContDiffAt ℝ ∞ E.symm z := by
    have hm := actual_original_open_partial_inverse_smooth_at_each_native_point
      C E hE (E.symm z) (E.map_target hz) hf hd
    rwa [← congrFun hE (E.symm z),E.right_inv hz] at hm
  let read (i : Fin 4) (z : Model 4) := fderiv ℝ C (E.symm z) (v i)
  have hReadNear : ∀ᶠ z in 𝓝 (e q), ∀ i, ContDiffAt ℝ ∞ (read i) z := by
    rw [← h0]
    filter_upwards [E.open_target.mem_nhds hET,hIT.eventually hFnear,hIT.eventually hDetNear]
      with z hz ⟨_,_,hCZ⟩ hDZ i
    let ev := ContinuousLinearMap.apply ℝ (Model 4) (v i)
    have h0' : ContDiffAt ℝ ∞ (fun w => fderiv ℝ C w (v i)) (E.symm z) :=
      ev.contDiff.contDiffAt.comp _ (hCZ.fderiv_right (m := ∞) (by simp))
    exact h0'.comp z (hInvSmoothAt z hz hCZ hDZ)
  let X (i : Fin 4) := nativeFieldOfChartValues q (read i)
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hecont : ContinuousAt e q := (contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞)
    (by simpa only [e,extChartAt_source] using hq)).continuousAt
  have hLocal : ∀ᶠ m in 𝓝 q, m ∈ e.source ∧
      ∀ i, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun z => (⟨z,X i z⟩ : TangentBundle (𝓡 4) M)) m := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hq,
      hecont.tendsto.eventually hReadNear] with m hm hr
    refine ⟨hm,?_⟩
    intro i
    exact nativeFieldOfChartValues_smoothAt q (read i) hm (hr i)
  obtain ⟨U,hUsub,hU,hqU⟩ := mem_nhds_iff.mp hLocal
  have hfcont : ContinuousAt f x := hFnear.self_of_nhds.1.continuousAt
  have hFU : ∀ᶠ w in 𝓝 x, f w ∈ U :=
    hfcont.tendsto.eventually (hFx.symm ▸ hU.mem_nhds hqU)
  refine ⟨U,X,hU,hqU,?_,?_,?_⟩
  · intro i m hm
    exact ((hUsub hm).2 i).contMDiffWithinAt
  · filter_upwards [hFU,hFnear,E.open_source.mem_nhds hEx] with w hwU ⟨hfw,hwS,_⟩ hwE
    refine ⟨hwU,?_⟩
    intro i
    have hW : C w ∈ e.target := e.map_source hwS
    have hW' : e.symm (C w) = f w := e.left_inv hwS
    have hX := chartVector_nativeFieldOfChartValues q (read i) hW
    have hInvW : E.symm (C w) = w := (congrArg E.symm (congrFun hE w).symm).trans (E.left_inv hwE)
    change CovariantSobolev.chartVector q (X i) (C w) = fderiv ℝ C (E.symm (C w)) (v i) at hX
    rw [hInvW] at hX
    have hDer : fderiv ℝ C w (v i) =
        mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (f w)
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w (v i)) :=
      DFunLike.congr_fun
        (chart_coordinate_derivative q f (hfw.mdifferentiableAt (by simp)) hwS) (v i)
    have hinj := (isInvertible_mfderiv_extChartAt (I := 𝓡 4) hwS).injective
    apply hinj
    change mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (f w) (X i (f w)) = _
    rw [← hDer]
    change mfderiv (𝓡 4) 𝓘(ℝ,Model 4) e (e.symm (C w))
      (X i (e.symm (C w))) = fderiv ℝ C w (v i) at hX
    exact (congrArg (fun p => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) e p (X i p)) hW'.symm).trans hX
  · intro i
    have hTZ : e q ∈ e.target := mem_extChartAt_target q
    have hNearChart (j : Fin 4) :
        CovariantSobolev.chartVector q (X j) =ᶠ[𝓝 (e q)] read j := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hTZ] with z hz
      exact chartVector_nativeFieldOfChartValues q (read j) hz
    have hX0 : CovariantSobolev.chartVector q (X 0) (e q) = fderiv ℝ C x (v 0) := by
      rw [(hNearChart 0).self_of_nhds]
      exact congrArg (fun z => fderiv ℝ C z (v 0)) (h0 ▸ hinv0)
    have hL (r : Fin 4) :
        (fderiv ℝ (fun w => fderiv ℝ C w (v i)) x (v 0)) r +
          ∑ a : Fin 4, ∑ b : Fin 4,
            CovariantSobolev.christoffel g q ((extChartAt (𝓡 4) q) q) r a b *
              (fderiv ℝ C x (v 0)) a * (fderiv ℝ C x (v i)) b = 0 := by
      have h : (fderiv ℝ (fun w => fderiv ℝ C w (v i)) x (v 0)) r +
          ∑ a : Fin 4, ∑ b : Fin 4,
            CovariantSobolev.christoffel g q (C x) r a b *
              (fderiv ℝ C x (v 0)) a * (fderiv ℝ C x (v i)) b = 0 := hLC i r
      simpa only [h0] using h
    exact pushed_columns_have_zero_native_LC_at_axial_product_germ G g q (X 0) (X i)
      C E.symm x (v 0) (v i) h0 hCx ((hInvSmoothAt (C x) hET (hinv0.symm ▸ hCx)
        (hinv0.symm ▸ hdet)).differentiableAt (by simp)) hLef hX0
      (hNearChart i) hL

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u

/-- Exact provision target for the original physical frame. The sharp
Levi–Civita row is at the original point, and the local vector fields agree
with the actual native temporal/cone frame all along the same time germ. -/
private def ExpectedActualParallelFrameGermB2775 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (y : B) (r : Completion.PositiveTime), 1 < r.val →
      ∀ off : ∀ t : Completion.PositiveTime,
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk),
        let q (t : Completion.PositiveTime) := ASDGeometry.endPoint G true (y.val,t) (off t)
        let fr (t : Completion.PositiveTime) :=
          OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S true (y.val,t) (off t) 1
        ∃ (U : Set P) (X : Fin 4 →
            CovariantSobolev.VectorField (n := 4) (M := P)),
          IsOpen U ∧ q r ∈ U ∧
          (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun z => (⟨z,X i z⟩ : TangentBundle (𝓡 4) P)) U) ∧
          (∀ᶠ t in 𝓝 r, q t ∈ U ∧ ∀ i, X i (q t) = fr t i) ∧
          (∀ i, CovariantSobolev.leviCivitaFormula S.metricData.metric (X i) (X 0) (q r) = 0)

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open private spatialRead timeRead endParameter liftTime inverseFrameMap spatialRead_axis_zero timeRead_axis_zero parameter_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private time_shift_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative

private theorem actualEndVector_same_parameter
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (p₁ p₂ : UnitS3 × Completion.PositiveTime) (he : p₁ = p₂)
    (h₁ : ASDGeometry.openEndMap (d := disk) true p₁ ∉ range (Completion.surfaceMap disk))
    (h₂ : ASDGeometry.openEndMap (d := disk) true p₂ ∉ range (Completion.surfaceMap disk))
    (u : Model 3 × ℝ) :
    ASDGeometry.endVector G true p₁ h₁ u = ASDGeometry.endVector G true p₂ h₂ u := by
  subst p₂
  rfl

theorem original_physical_axial_and_spatial_cone_slots_are_parallel_at_the_same_germ :
    ExpectedActualParallelFrameGermB2775.{u} := by
  classical
  intro K disk ν omega S hS
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro y r hr off
  let Q (t : Completion.PositiveTime) := ASDGeometry.endPoint G true (y.val,t) (off t)
  let p : UnitS3 × Completion.PositiveTime := (y.val,r)
  let q := Q r
  let Y := ASDGeometry.endKnot (K := K) true
  let b := ASDGeometry.endBoundaryPoint G true p (off r)
  have hb : b = y := Subtype.ext rfl
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons r.val (s b))
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let par := endParameter b r
  let W (i : Fin 3) := patchedConeFrame Y (ν : ℝ) 1 b i
  let B (i : Fin 3) : Model 3 := mfderiv (𝓡 3) 𝓘(ℝ, Model 3) s b (W i)
  let V : Fin 4 → Model 4 := Fin.cons (a4 0) (fun i => WithLp.toLp 2 (Fin.cons 0 (B i)))
  have hn : (ν : ℝ) ≠ 0 := by
    have hν : 0 < (ν : ℝ) := by exact_mod_cast hS.metric.1
    exact hν.ne'
  obtain ⟨F,inv,hFp,hNear,hC0,hC,hI,hLeft,_hRight,hCancel⟩ :=
    same_original_native_axial_product_coordinates_have_zero_connection_rows S hS hn p hr (off r)
  let f := F ∘ par
  let C := e ∘ f
  have hC' : ContDiffAt ℝ ∞ C x := hC
  have hI' : ContDiffAt ℝ ∞ inv (C x) := hI
  have hLeft' : inv ∘ C =ᶠ[𝓝 x] id := hLeft
  have hfX : f x = q := by
    have hPx : par x = p := by
      have hs : spatialRead x = s b := by ext i; rfl
      apply Prod.ext
      · change (s.symm (spatialRead x)).val = y.val
        rw [hs,s.left_inv (mem_extChartAt_source b),hb]
      · change liftTime r r.val = r
        unfold liftTime
        rw [dite_eq_left (show (0 : ℝ) < r.val from r.property)]
    exact (congrArg F hPx).trans hFp
  have hOpen := selected_original_end_coordinates_smooth_on_actual_physical_germ G p hr (off r) F hFp hNear
  have hFnear : ∀ᶠ z in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧ f z ∈ e.source ∧ ContDiffAt ℝ ∞ C z := by
    filter_upwards [hOpen] with z ⟨_,_,hsrc,hcz,hSm,_⟩
    exact ⟨hSm,hsrc,hcz⟩
  have hFull (i out : Fin 4) :
      (fderiv ℝ (fun w => fderiv ℝ C w (V i)) x (V 0)) out +
        ∑ a : Fin 4, ∑ c : Fin 4, CovariantSobolev.christoffel S.metricData.metric q (C x) out a c *
          (fderiv ℝ C x (V 0)) a * (fderiv ℝ C x (V i)) c = 0 := by
    change (fderiv ℝ (fun w => fderiv ℝ C w (V i)) x (a4 0)) out + _ = 0
    exact original_axial_cancellation_for_fixed_native_column C x (a4 0) hC'
      (CovariantSobolev.christoffel S.metricData.metric q (C x)) hCancel (V i) out
  obtain ⟨U,X,hU,hqU,hX,hPath,hPar⟩ := actual_native_pushes_have_same_values_and_covariant_axial_zero
    G S.metricData.metric q f x V inv hfX hC' hI' hLeft' hFnear hFull
  let xAt (t : Completion.PositiveTime) := x + (t.val-r.val) • a4 0
  have xAt0 : xAt r = x := by simp only [xAt,sub_self,zero_smul,add_zero]
  have hxAt : Tendsto xAt (𝓝 r) (𝓝 x) := by
    have hct : Continuous xAt :=
      continuous_const.add ((continuous_subtype_val.sub continuous_const).smul continuous_const)
    exact xAt0 ▸ hct.continuousAt.tendsto
  have hParameter (t : Completion.PositiveTime) : par (xAt t) = (y.val,t) := by
    have h := actual_native_b2355_line_is_the_same_time_ray b r (t.val-r.val)
    have htime : r.val + (t.val-r.val) = t.val := by ring
    change par (xAt t) = (b.val,liftTime r (r.val + (t.val-r.val))) at h
    rw [htime,hb] at h
    have ht0 : liftTime r t.val = t := by
      unfold liftTime
      rw [dite_eq_left (show (0 : ℝ) < t.val from t.property)]
    rwa [ht0] at h
  have hSpatial (t : Completion.PositiveTime) : spatialRead (xAt t) = s b := by
    have h := (time_shift_coordinates x (t.val-r.val)).1
    exact h.trans (by ext i; rfl)
  have hColumn (t : Completion.PositiveTime) (i : Fin 3) :
      (inverseFrameMap b (spatialRead (xAt t)) (spatialRead (V i.succ)),timeRead (V i.succ)) =
        (W i,0) := by
    have hsp : spatialRead (V i.succ) = B i := by ext j; rfl
    have hti : timeRead (V i.succ) = 0 := rfl
    rw [hSpatial,hsp,hti]
    apply Prod.ext
    · have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓡 3) (x := b) (mem_extChartAt_source b)
      rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
      exact DFunLike.congr_fun h (W i)
    · rfl
  refine ⟨U,X,hU,hqU,hX,?_,hPar⟩
  filter_upwards [hxAt.eventually hPath,hxAt.eventually hOpen] with t ⟨htU,hXt⟩
    ⟨_,_,_,_,_,hOff,hValue,hNative⟩
  have hpar := hParameter t
  have heq0 : f (xAt t) = ASDGeometry.endPoint G true (par (xAt t)) hOff := hValue
  have hQ : f (xAt t) = Q t :=
    heq0.trans (Subtype.ext (congrArg (ASDGeometry.openEndMap (d := disk) true) hpar))
  change Q t ∈ U ∧
    ∀ i, X i (Q t) = actualEndMetricFrame S true (y.val,t) (off t) 1 i
  refine ⟨?_,?_⟩
  · rw [←hQ]
    exact htU
  intro i
  have hSpecial : mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f (xAt t) (V i) =
      ASDGeometry.endVector G true (par (xAt t)) hOff
        (inverseFrameMap b (spatialRead (xAt t)) (spatialRead (V i)),timeRead (V i)) := hNative (V i)
  rw [← hQ,hXt i,hSpecial]
  rw [actualEndVector_same_parameter G (par (xAt t)) (y.val,t) hpar hOff (off t)]
  refine Fin.cases ?_ (fun k => ?_) i
  · have hz : (inverseFrameMap b (spatialRead (xAt t)) (spatialRead (V 0)),timeRead (V 0)) = (0,1) := by
      rw [show spatialRead (V 0) = 0 from spatialRead_axis_zero,
        show timeRead (V 0) = 1 from timeRead_axis_zero,map_zero]
    simp only [hz,actualEndMetricFrame,Fin.cons_zero]
    rfl
  · rw [hColumn,actualEndMetricFrame,Fin.cons_succ]
    have b' : ASDGeometry.endBoundaryPoint G true (y.val,t) (off t) = b := hb.symm
    rw [b']

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
