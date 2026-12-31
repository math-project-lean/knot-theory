import KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction
import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open private local_inverse_for_b2355_coordinate_itself
  from KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
universe u v
theorem same_original_native_spatial_derivative_of_axial_product_column_has_zero_connection_rows
    {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) (hGeom : S.GeometryConditions) (hn : (n : ℝ) ≠ 0) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let End := UnitS3 × Completion.PositiveTime
    let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
    ∀ (p : End) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G true p hp
      let b := ASDGeometry.endBoundaryPoint G true p hp
      let s := extChartAt (𝓡 3) b
      let e := extChartAt (𝓡 4) q
      let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
      let g := S.metricData.metric
      let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
      let parameter : Model 4 → End := fun z =>
        ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
      ∃ (F : End → P) (inv : Model 4 → Model 4),
        F p = q ∧
        (∀ᶠ z in 𝓝 p, ∃ hz : ASDGeometry.openEndMap (d := disk) true z ∉ range (Completion.surfaceMap disk),
          F z = ASDGeometry.endPoint G true z hz) ∧
        let coord := e ∘ F ∘ parameter
        coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ ContDiffAt ℝ ∞ inv (coord x) ∧
        inv ∘ coord =ᶠ[𝓝 x] id ∧ coord ∘ inv =ᶠ[𝓝 (coord x)] id ∧
        ∀ r j : Fin 4, (fderiv ℝ (fun w => fderiv ℝ coord w (a4 0)) x (a4 j)) r +
          ∑ i : Fin 4, ∑ k : Fin 4,
            CovariantSobolev.christoffel g q (coord x) r i k *
              (fderiv ℝ coord x (a4 j)) i * (fderiv ℝ coord x (a4 0)) k = 0 := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p ht hp
  let q := ASDGeometry.endPoint G true p hp
  let b := ASDGeometry.endBoundaryPoint G true p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (WithLp.toLp 2 (fun i : Fin 3 => z i.succ))).val,
      if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
  obtain ⟨F,hFp,hnear,hq,hSmooth,hdet,_hgram,_hDiff,_hOut,_hTime,hRight,_hSpace,hTransfer⟩ :=
    the_original_end_product_christoffel_transfers_its_actual_ambient_connection_rows
      S hGeom hn true p ht hp
  let coord : Model 4 → Model 4 := e ∘ F ∘ parameter
  dsimp only at hq hSmooth hdet hRight hTransfer
  have hSmooth' : ContDiffAt ℝ ∞ coord x := hSmooth
  obtain ⟨inv, hi, hleft, hright⟩ := local_inverse_for_b2355_coordinate_itself coord x hSmooth' hdet
  refine ⟨F,inv,hFp,hnear,hq,hSmooth,hi,hleft,hright,?_⟩
  intro r j
  have hs := hTransfer r j 0
  simp only [hRight,mul_zero,Finset.sum_const_zero] at hs
  let L (w : Model 4) : Model 4 := fderiv ℝ coord w (a4 0)
  let ev := ContinuousLinearMap.apply ℝ (Model 4) (a4 0)
  have hD := (hSmooth'.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ L x := ev.differentiableAt.comp x hD
  let φ : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) r
  have hφ : fderiv ℝ (fun w => L w r) x (a4 j) = (fderiv ℝ L x (a4 j)) r :=
    DFunLike.congr_fun (φ.hasFDerivAt.comp x hd.hasFDerivAt).fderiv (a4 j)
  change (fderiv ℝ L x (a4 j)) r + _ = 0
  rw [← hφ]
  exact hs.symm


/-- Reverse the native adjoint commutator in the mixed Cartan formula. No
matrix or invariant inner-product convention is changed. -/
theorem actual_mixed_cartan_rearranges_in_the_original_adjoint_fiber
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (Jt Js aTime aSpace : ASDAdjoint.AdjointFiber V) :
    (Jt - Js + originalAdjointCommutator V aTime aSpace) +
      (Js + originalAdjointCommutator V aSpace aTime) = Jt := by
  have hflip : originalAdjointCommutator V aTime aSpace =
      -originalAdjointCommutator V aSpace aTime := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    change ASDAdjoint.AdjointFiber.toEnd V (originalAdjointCommutator V aTime aSpace) z =
      -(ASDAdjoint.AdjointFiber.toEnd V (originalAdjointCommutator V aSpace aTime) z)
    rw [original_adjoint_commutator_toEnd_apply, original_adjoint_commutator_toEnd_apply]
    abel
  rw [hflip]
  abel

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open private original_selected_coordinate_opens_as_same_partial_chart
  actual_original_open_partial_inverse_smooth_at_each_native_point
  actual_native_coordinate_matrix_stays_invertible_near_center
  selected_original_end_coordinates_smooth_on_actual_physical_germ actualEndVector_same_parameter
  from KnotHolonomy.ProofExecution20261113.OriginalBodyActualAxialParallelFrame
open private nativeFieldOfChartValues nativeFieldOfChartValues_smoothAt
  chartVector_nativeFieldOfChartValues pushed_columns_have_zero_native_LC_at_axial_product_germ
  from KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms
open private chart_coordinate_derivative spatialRead timeRead endParameter liftTime inverseFrameMap
  spatialRead_axis_zero timeRead_axis_zero parameter_smooth sum_model_basis
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows


/-- Linear extension in the differentiating spatial slot of the actual
reversed B2355 mixed Christoffel row, in its same chart. -/
private theorem original_spatial_cancellation_for_the_fixed_axial_column
    (coord : Model 4 → Model 4) (x u : Model 4)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hb : ∀ out j : Fin 4,
      (fderiv ℝ (fun w => fderiv ℝ coord w u) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) out +
        ∑ i : Fin 4, ∑ k : Fin 4,
          Γ out i k * (fderiv ℝ coord x (EuclideanSpace.basisFun (Fin 4) ℝ j)) i *
            (fderiv ℝ coord x u) k = 0) :
    ∀ v : Model 4, ∀ out : Fin 4,
      (fderiv ℝ (fun w => fderiv ℝ coord w u) x v) out +
        ∑ i : Fin 4, ∑ k : Fin 4,
          Γ out i k * (fderiv ℝ coord x v) i * (fderiv ℝ coord x u) k = 0 := by
  intro v out
  let L := fderiv ℝ coord x
  let H := fderiv ℝ (fun w => fderiv ℝ coord w u) x
  let projR (i : Fin 4) : Model 4 →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 4 => ℝ) (𝕜 := ℝ) i
  let A : Model 4 →L[ℝ] ℝ := (projR out).comp H +
    ∑ i : Fin 4, ∑ k : Fin 4, (Γ out i k * (L u) k) • ((projR i).comp L)
  have hA (z : Model 4) : A z = (H z) out +
      ∑ i : Fin 4, ∑ k : Fin 4, Γ out i k * (L z) i * (L u) k := by
    simp only [A, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, projR, PiLp.proj_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hZero (j : Fin 4) : A (EuclideanSpace.basisFun (Fin 4) ℝ j) = 0 := by
    rw [hA]
    exact hb out j
  have hFinal : A v = 0 := by
    rw [← sum_model_basis v, map_sum]
    simp only [map_smul, hZero, smul_zero, Finset.sum_const_zero]
  rw [hA] at hFinal
  exact hFinal

private theorem actual_native_pushes_have_same_center_and_spatial_derivative_of_axial_zero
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
          (fderiv ℝ (fun w => fderiv ℝ C w (v 0)) x (v i)) r +
            ∑ a : Fin 4, ∑ b : Fin 4, CovariantSobolev.christoffel g q (C x) r a b *
              (fderiv ℝ C x (v i)) a * (fderiv ℝ C x (v 0)) b = 0) →
        ∃ (U : Set M) (X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := M)),
          IsOpen U ∧ q ∈ U ∧
          (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun z => (⟨z,X i z⟩ : TangentBundle (𝓡 4) M)) U) ∧
          (∀ᶠ w in 𝓝 x, f w ∈ U ∧ ∀ i,
            X i (f w) = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w (v i)) ∧
          ∀ i, CovariantSobolev.leviCivitaFormula g (X 0) (X i) q = 0 := by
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
    have hXi : CovariantSobolev.chartVector q (X i) (e q) = fderiv ℝ C x (v i) := by
      rw [(hNearChart i).self_of_nhds]
      exact congrArg (fun z => fderiv ℝ C z (v i)) (h0 ▸ hinv0)
    have hL (r : Fin 4) :
        (fderiv ℝ (fun w => fderiv ℝ C w (v 0)) x (v i)) r +
          ∑ a : Fin 4, ∑ b : Fin 4,
            CovariantSobolev.christoffel g q ((extChartAt (𝓡 4) q) q) r a b *
              (fderiv ℝ C x (v i)) a * (fderiv ℝ C x (v 0)) b = 0 := by
      have h : (fderiv ℝ (fun w => fderiv ℝ C w (v 0)) x (v i)) r +
          ∑ a : Fin 4, ∑ b : Fin 4,
            CovariantSobolev.christoffel g q (C x) r a b *
              (fderiv ℝ C x (v i)) a * (fderiv ℝ C x (v 0)) b = 0 := hLC i r
      simpa only [h0] using h
    exact pushed_columns_have_zero_native_LC_at_axial_product_germ G g q (X i) (X 0)
      C E.symm x (v i) (v 0) h0 hCx ((hInvSmoothAt (C x) hET (hinv0.symm ▸ hCx)
        (hinv0.symm ▸ hdet)).differentiableAt (by simp)) hLef hXi
      (hNearChart 0) hL

/-- The actual positive axial column is one smooth ambient field along the
whole spatial germ of the fixed original outgoing slice, not merely along
the axial line. Its covariant derivative in the actual cone directions is
zero, by the other mixed B2355 slot. -/
private theorem original_axial_column_is_parallel_on_its_actual_spatial_slice_germ
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (r : Completion.PositiveTime), 1 < r.val → ∀ y : B,
      let q (z : B) := ASDGeometry.endPoint G true (z.val,r) (off z r)
      let fr (z : B) := actualEndMetricFrame S true (z.val,r) (off z r) 1
      ∃ (U : Set P)
        (X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := P)),
        IsOpen U ∧ q y ∈ U ∧
        (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun z => (⟨z,X i z⟩ : TangentBundle (𝓡 4) P)) U) ∧
        (∀ᶠ z in 𝓝 y, q z ∈ U ∧ X 0 (q z) = fr z 0) ∧
        (∀ i, X i (q y) = fr y i) ∧
        (∀ i : Fin 3, CovariantSobolev.leviCivitaFormula S.metricData.metric
          (X 0) (X i.succ) (q y) = 0) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro off r hr y
  let Q (z : Complement (ASDGeometry.endKnot (K := K) true)) :=
    ASDGeometry.endPoint G true (z.val,r) (off z r)
  let p : UnitS3 × Completion.PositiveTime := (y.val,r)
  let q := Q y
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let b := ASDGeometry.endBoundaryPoint G true p (off y r)
  have hb : b = y := Subtype.ext rfl
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons r.val (s b))
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let par := endParameter b r
  let W (i : Fin 3) := patchedConeFrame Y (ν : ℝ) 1 b i
  let BC (i : Fin 3) : Model 3 := mfderiv (𝓡 3) 𝓘(ℝ, Model 3) s b (W i)
  let V : Fin 4 → Model 4 := Fin.cons (a4 0) (fun i => WithLp.toLp 2 (Fin.cons 0 (BC i)))
  have hn : (ν : ℝ) ≠ 0 := by
    have hν : 0 < (ν : ℝ) := by exact_mod_cast hS.metric.1
    exact hν.ne'
  obtain ⟨F,inv,hFp,hNear,hC0,hC,hI,hLeft,_hRight,hCancel⟩ :=
    same_original_native_spatial_derivative_of_axial_product_column_has_zero_connection_rows
      S hS hn p hr (off y r)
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
  have hOpen := selected_original_end_coordinates_smooth_on_actual_physical_germ
    G p hr (off y r) F hFp hNear
  have hFnear : ∀ᶠ z in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧ f z ∈ e.source ∧ ContDiffAt ℝ ∞ C z := by
    filter_upwards [hOpen] with z ⟨_,_,hsrc,hcz,hSm,_⟩
    exact ⟨hSm,hsrc,hcz⟩
  have hFull (i out : Fin 4) :
      (fderiv ℝ (fun w => fderiv ℝ C w (V 0)) x (V i)) out +
        ∑ a : Fin 4, ∑ c : Fin 4, CovariantSobolev.christoffel S.metricData.metric q (C x) out a c *
          (fderiv ℝ C x (V i)) a * (fderiv ℝ C x (V 0)) c = 0 := by
    exact original_spatial_cancellation_for_the_fixed_axial_column C x (a4 0)
      (CovariantSobolev.christoffel S.metricData.metric q (C x)) hCancel (V i) out
  obtain ⟨U,X,hU,hqU,hX,hPath,hPar⟩ := actual_native_pushes_have_same_center_and_spatial_derivative_of_axial_zero
    G S.metricData.metric q f x V inv hfX hC' hI' hLeft' hFnear hFull
  let xAt (z : B) : Model 4 := WithLp.toLp 2 (Fin.cons r.val (s z))
  have hx0 : xAt y = x := by rw [←hb]
  have hyS : y ∈ s.source := hb ▸ mem_extChartAt_source b
  have hsc : ContinuousAt s y := (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
    (by simpa only [s,extChartAt_source] using hyS)).continuousAt
  have hCoord : ContinuousAt (fun z : B => (Fin.cons r.val (s z) : Fin 4 → ℝ)) y := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuousAt_const : ContinuousAt (fun _ : B => r.val) y)
    · simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp hsc
  have hxAt : Tendsto xAt (𝓝 y) (𝓝 x) := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    have hc : ContinuousAt xAt y := L.continuous.continuousAt.comp hCoord
    simpa only [hx0] using hc.tendsto
  have hParAt (z : B) (hz : z ∈ s.source) : par (xAt z) = (z.val,r) := by
    have hs : spatialRead (xAt z) = s z := by ext j; rfl
    apply Prod.ext
    · change (s.symm (spatialRead (xAt z))).val = z.val
      rw [hs,s.left_inv hz]
    · change liftTime r r.val = r
      unfold liftTime
      rw [dite_eq_left (show (0 : ℝ) < r.val from r.property)]
  have hZeroAt (z : Model 4) :
      (inverseFrameMap b (spatialRead z) (spatialRead (V 0)),timeRead (V 0)) = (0,1) := by
    rw [show spatialRead (V 0) = 0 from spatialRead_axis_zero,
      show timeRead (V 0) = 1 from timeRead_axis_zero,map_zero]
  have hAxialGerm : ∀ᶠ z in 𝓝 y,
      Q z ∈ U ∧ X 0 (Q z) = actualEndMetricFrame S true (z.val,r) (off z r) 1 0 := by
    filter_upwards [hxAt.eventually hPath,hxAt.eventually hOpen,
      (isOpen_extChartAt_source (I := 𝓡 3) b).mem_nhds hyS]
      with z ⟨hzU,hXZ⟩ ⟨_,_,_,_,_,hOff,hValue,hNative⟩ hz
    have hpar := hParAt z hz
    have hQ : f (xAt z) = Q z :=
      hValue.trans (Subtype.ext (congrArg (ASDGeometry.openEndMap (d := disk) true) hpar))
    refine ⟨hQ ▸ hzU,?_⟩
    have hSpecial := hNative (V 0)
    rw [← hQ,hXZ 0,hSpecial,hZeroAt]
    rw [actualEndVector_same_parameter G (par (xAt z)) (z.val,r) hpar hOff (off z r)]
    rfl
  refine ⟨U,X,hU,hqU,hX,hAxialGerm,?_,fun i => hPar i.succ⟩
  intro i
  refine Fin.cases (hAxialGerm.self_of_nhds.2) (fun j => ?_) i
  have hPath0 := hPath.self_of_nhds.2
  obtain ⟨_,_,_,_,_,hOff,hValue,hNative⟩ := hOpen.self_of_nhds
  have hpar : par x = p := by simpa only [hx0] using hParAt y hyS
  have hCol :
      (inverseFrameMap b (spatialRead x) (spatialRead (V j.succ)),timeRead (V j.succ)) =
        (W j,0) := by
    have hs : spatialRead x = s b := by ext a; rfl
    have hsp : spatialRead (V j.succ) = BC j := by ext a; rfl
    have ht : timeRead (V j.succ) = 0 := rfl
    rw [hs,hsp,ht]
    apply Prod.ext
    · have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓡 3) (x := b) (mem_extChartAt_source b)
      rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
      exact DFunLike.congr_fun h (W j)
    · rfl
  change X j.succ q = actualEndMetricFrame S true p (off y r) 1 j.succ
  rw [← hfX,hPath0 j.succ,hNative (V j.succ),hCol]
  rw [actualEndVector_same_parameter G (par x) p hpar hOff (off y r)]
  rfl

open KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
open KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointNativeDirections
open private liftedEnd liftedEnd_eq liftedEnd_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
open private extend_original_smooth_adjoint_evaluation_germ
  original_hilbert_colored_end_value_is_smooth_at_actual_point
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open private actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots
  from KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms

/-- The physical axial component of the same core in the original end-unitary
normalization. The value on the deleted axis is immaterial; it is used only
to write the derivative in the original sphere model on its open complement. -/
noncomputable def sameOutwardAxialComponent
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (r : Completion.PositiveTime) (z : UnitS3) : SU2HilbertTrace.HilbertSU2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact if hz : z ∈ (complementOpen (ASDGeometry.endKnot (K := K) true) : Set UnitS3) then
    let y : Complement (ASDGeometry.endKnot (K := K) true) := ⟨z,hz⟩
    let q := ASDGeometry.endPoint S.completion true (z,r) (off y r)
    let fr := actualEndMetricFrame S true (z,r) (off y r) 1
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle true q (a.val.val q ![fr 0]))
  else 0

/-- The spatial derivative of the very same axial component is the actual
reversed mixed first native row, after adding the reference commutator.
This is a derivative in the fixed outgoing slice; no temporal gauge is
chosen. -/
private theorem original_spatial_derivative_of_actual_axial_color
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
    letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
    letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
    letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (r : Completion.PositiveTime), 1 < r.val → ∀ (y : B) (i : Fin 3),
      let p : UnitS3 × Completion.PositiveTime := (y.val,r)
      let q := ASDGeometry.endPoint G true p (off y r)
      let fr := actualEndMetricFrame S true p (off y r) 1
      let b := ASDGeometry.endBoundaryPoint G true p (off y r)
      let v := patchedConeFrame Y (ν : ℝ) 1 b i
      let A := (S.boundary true).val
      let hA := (S.boundary true).property.1
      let I := AdjointModelIdentification.modelIdentification.val
      let τ := sameOutwardAxialComponent S a off r
      let dz := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a.val.val 1 q ![fr i.succ,fr 0]
      ContMDiffAt (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ y.val ∧
      I (originalActualAdjointEndCoefficientLinear E true q dz) =
        mvfderiv (𝓡 3) τ y.val v +
          SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA b v) (τ y.val) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  dsimp only
  intro a off r hr y i
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let Aref := S.reference.val.val
  let T := a.val.val
  let hT := a.val.property.1
  let I := AdjointModelIdentification.modelIdentification.val
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let p : UnitS3 × Completion.PositiveTime := (y.val,r)
  let j (z : B) := ASDGeometry.endPoint G true (z.val,r) (off z r)
  let q := j y
  let fr := actualEndMetricFrame S true p (off y r) 1
  let b := ASDGeometry.endBoundaryPoint G true p (off y r)
  let v := patchedConeFrame Y (ν : ℝ) 1 b i
  let w : TangentSpace Completion.ambientEndModel p := (v,0)
  let τ := sameOutwardAxialComponent S a off r
  let U₀ := smoothJetTensor E J g Aref D T hT 0
  obtain ⟨U,X,hU,hqU,hX,hXi,hXq,hLC⟩ :=
    original_axial_column_is_parallel_on_its_actual_spatial_slice_germ S hS off r hr y
  let XX (k : Fin 2) :=
    if k.val = 0 then X i.succ else X 0
  let Tloc : ASDAdjoint.Section E := fun z => U₀ z (fun k => XX k.succ z)
  have hSmoothT := tensorEvaluation_contMDiffOn E J U₀
    (smoothJetTensor_smooth E J g Aref D T hT 0) U hU
    (fun k => XX k.succ) (by
      intro k
      have hTail : XX k.succ = X 0 := ite_eq_right (Nat.succ_ne_zero k.val)
      rw [hTail]
      exact hX 0)
  obtain ⟨Tg,hTg,hNear⟩ :=
    extend_original_smooth_adjoint_evaluation_germ E J q U hU hqU Tloc hSmoothT
  have hgMD : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel))
      (fun z => (⟨z,Tg z⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    hTg.contMDiffAt.mdifferentiableAt (by simp)
  have hlMD := ((hSmoothT q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hCov := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hgMD hlMD
    (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 q) hNear
  have hXX (k : Fin 2) :
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun z => (⟨z,XX k z⟩ : TangentBundle (𝓡 4) M)) q := by
    by_cases hh : k.val = 0
    · simpa only [XX,hh,ite_eq_left] using
        (((hX i.succ) q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
    · simpa only [XX,hh,ite_false] using
        (((hX 0) q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hStep (k : Fin 1) :
      CovariantSobolev.leviCivitaFormula g (XX k.succ) (XX 0) q = 0 := by
    simpa only [XX,Fin.val_succ,Nat.succ_ne_zero,ite_false,Fin.val_zero,ite_true]
      using hLC i
  have hJ := actual_native_next_jet_eq_evaluation_derivative_of_parallel_slots
    E J g Aref D T hT 0 q XX hXX hStep
  have hSlots : (fun k : Fin 2 => XX k q) = ![fr i.succ,fr 0] := by
    funext k
    refine Fin.cases ?_ (fun l : Fin 1 => ?_) k
    · simpa only [XX,Fin.val_zero,ite_true,Matrix.cons_val_zero] using hXq i.succ
    · have hl : l = 0 := Subsingleton.elim _ _
      subst l
      simpa only [XX,Fin.val_succ,Nat.succ_ne_zero,ite_false,Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hXq 0
  have hVec : ASDGeometry.endVector G true p (off y r) w = fr i.succ := by
    rfl
  have hNative : D.val Tg q (ASDGeometry.endVector G true p (off y r) w) =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q ![fr i.succ,fr 0] := by
    have h0 : XX 0 q = fr i.succ := congrFun hSlots (0 : Fin 2)
    rw [hVec,hCov,← hSlots,← h0]
    exact hJ
  let f := fun z : UnitS3 × Completion.PositiveTime =>
    I (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection E true Tg z).restrictScalars ℝ))
  let sel (z : UnitS3) := (z,r)
  have hFS := original_hilbert_colored_end_value_is_smooth_at_actual_point S Tg hTg p (off y r)
  have hSel : ContMDiff (𝓡 3) Completion.ambientEndModel ∞ sel :=
    contMDiff_id.prodMk contMDiff_const
  have hFSlice : ContMDiffAt (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ (f ∘ sel) y.val :=
    hFS.comp y.val hSel.contMDiffAt
  have hJcont : Tendsto j (𝓝 y) (𝓝 q) := by
    let L := liftedEnd G true q
    have hL : ContinuousAt L (y.val,r) := (liftedEnd_smooth G true q p (off y r)).continuousAt
    have hZ : Continuous (fun z : B => (z.val,r)) := continuous_subtype_val.prodMk continuous_const
    have hZ' : ContinuousAt (fun z : B => (z.val,r)) y := hZ.continuousAt
    have hK : Tendsto (L ∘ fun z : B => (z.val,r)) (𝓝 y) (𝓝 (L (y.val,r))) :=
      Filter.Tendsto.comp (f := fun z : B => (z.val,r)) (g := L) hL.tendsto hZ'.tendsto
    have hBase : L (y.val,r) = q := liftedEnd_eq G true q p (off y r)
    rw [hBase] at hK
    exact hK.congr' (Eventually.of_forall fun z => liftedEnd_eq G true q (z.val,r) (off z r))
  have hEqB : (fun z : B => τ z.val) =ᶠ[𝓝 y] (fun z : B => f (sel z.val)) := by
    filter_upwards [hXi,hJcont.eventually hNear] with z ⟨_,hAx⟩ hzEq
    have hColor := (the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hS true Tg hTg (z.val,r) hr (off z r) (0,1)).1
    change f (sel z.val) = I (originalActualAdjointEndCoefficient E true (j z) (Tg (j z))) at hColor
    rw [hColor,hzEq]
    have hz : z.val ∈ (complementOpen Y : Set UnitS3) := z.property
    unfold τ sameOutwardAxialComponent
    rw [dite_eq_left hz]
    change I (originalActualAdjointEndCoefficientLinear E true (j z)
      (a.val.val (j z) ![actualEndMetricFrame S true (z.val,r) (off z r) 1 0])) =
      I (originalActualAdjointEndCoefficient E true (j z) (Tloc (j z)))
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    apply congrArg (I ∘ originalActualAdjointEndCoefficient E true (j z))
    have hzT := congrFun (smoothJetTensor_full_value E J g Aref D T hT 0 (j z))
      (fun k => XX k.succ (j z))
    change a.val.val (j z) ![actualEndMetricFrame S true (z.val,r) (off z r) 1 0] = _
    rw [← hAx]
    have hs : (fun k : Fin 1 => XX k.succ (j z)) = ![X 0 (j z)] := by
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      rfl
    change T (j z) ![X 0 (j z)] = U₀ (j z) (fun k => XX k.succ (j z))
    have hBase := hzT.symm
    simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self] at hBase
    rw [← hs]
    change @Eq (ASDAdjoint.Fiber E (j z))
      ((T (j z)) (fun k : Fin 1 => XX k.succ (j z)))
      ((smoothJetTensor E J g Aref D T hT 0 (j z))
        (fun k : Fin 1 => XX k.succ (j z)))
    exact hBase
  have hEq : τ =ᶠ[𝓝 y.val] f ∘ sel := by
    rw [← (complementOpen Y).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y]
    exact hEqB
  refine ⟨hFSlice.congr_of_eventuallyEq hEq,?_⟩
  have hvel : mfderiv (𝓡 3) Completion.ambientEndModel sel y.val v = w := by
    have hm : MDifferentiableAt (𝓡 3) (𝓡 3) (id : UnitS3 → UnitS3) y.val := mdifferentiableAt_id
    have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun _ : UnitS3 => r) y.val := mdifferentiableAt_const
    have hp := DFunLike.congr_fun (mfderiv_prodMk hm hn) v
    change mfderiv (𝓡 3) Completion.ambientEndModel sel y.val v = _ at hp
    rw [mfderiv_id,mfderiv_const] at hp
    exact hp
  have hComp := mfderiv_comp_apply y.val
    (hFS.mdifferentiableAt (by simp)) (hSel.contMDiffAt.mdifferentiableAt (by simp)) v
  have hSpatial : ASDGeometry.endSpatialVector G true p (off y r) w = v :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G true p (off y r) w
  have h := (the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
    S hS true Tg hTg p hr (off y r) w).2
  dsimp only at h
  rw [hNative,hSpatial] at h
  have hDer : mvfderiv (𝓡 3) τ y.val v = mvfderiv Completion.ambientEndModel f p w := by
    unfold mvfderiv
    rw [hEq.mfderiv_eq]
    change mfderiv (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) (f ∘ sel) y.val v =
      mfderiv Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) f p w
    exact hComp.trans (congrArg
      (fun V : TangentSpace Completion.ambientEndModel p =>
        mfderiv Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) f p V) hvel)
  have hVal : τ y.val = f p := hEq.self_of_nhds
  change I (originalActualAdjointEndCoefficientLinear E true q
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q ![fr i.succ,fr 0])) =
    mvfderiv (𝓡 3) τ y.val v +
      SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) (S.boundary true).val
        (S.boundary true).property.1 b v) (τ y.val)
  rw [original_actual_adjoint_end_coefficient_linear_full_value,hDer,hVal]
  exact h

open private endMatrix endMatrix_realEndInclusion matrixAction
  complex_end_action_from_columns endMatrix_connection_formula hilbert_matrix_injective
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

private theorem model_original_bracket_is_the_same_hilbert_adjoint
    (A X : ASDAdjoint.AdjointModel) :
    AdjointModelIdentification.modelIdentification.val (originalAdjointCommutator SU2Model A X) =
      SU2HilbertTrace.adjoint
        (SU2HilbertTrace.toActual (AdjointModelIdentification.modelIdentification.val A))
        (AdjointModelIdentification.modelIdentification.val X) := by
  let I := AdjointModelIdentification.modelIdentification.val
  let AA := SU2HilbertTrace.toMatrix (I A)
  let W := ASDAdjoint.AdjointFiber.toEnd SU2Model X
  let R := ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (originalAdjointCommutator SU2Model A X)
  have hA (z : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model A z = matrixAction AA z := by
    apply PiLp.ext
    intro i
    have h := complex_end_action_from_columns (ASDAdjoint.AdjointFiber.toEnd SU2Model A) z i
    change ASDAdjoint.AdjointFiber.toEnd SU2Model A z i =
      ∑ j, endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model A) i j * z j at h
    rw [endMatrix_realEndInclusion] at h
    exact h
  have h (z : SU2Model) : R z = (0 : SU2Model →L[ℝ] SU2Model) z +
      matrixAction AA (W z) - W (matrixAction AA z) := by
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (originalAdjointCommutator SU2Model A X) z =
      0 + matrixAction AA (W z) - W (matrixAction AA z)
    simp only [original_adjoint_commutator_toEnd_apply,hA,zero_add,W]
  have hf := endMatrix_connection_formula R 0 W AA h
  apply hilbert_matrix_injective
  rw [SU2HilbertTrace.toMatrix_adjoint]
  change SU2HilbertTrace.toMatrix (I (originalAdjointCommutator SU2Model A X)) =
    AA * SU2HilbertTrace.toMatrix (I X) - SU2HilbertTrace.toMatrix (I X) * AA
  change endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
      (originalAdjointCommutator SU2Model A X)) =
      endMatrix 0 + (AA * endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model X) -
        endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model X) * AA) at hf
  simpa only [endMatrix_realEndInclusion,map_zero,zero_add] using hf

private theorem original_framed_spatial_bracket_reads_the_same_hilbert_adjoint
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G true p hp
      let C := originalActualAdjointEndCoefficientLinear E true q
      let I := AdjointModelIdentification.modelIdentification.val
      ∀ (a b : ASDAdjoint.Fiber E q),
        I (C (originalAdjointCommutator (E.Fiber q) a b)) =
          SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (I (C a))) (I (C b)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p hp a b
  let q := ASDGeometry.endPoint G true p hp
  let C := originalActualAdjointEndCoefficientLinear E true q
  let I := AdjointModelIdentification.modelIdentification.val
  have hb : q.val ∈ E.outer.baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E true p hp
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E true p hp
  have hCV (c : ASDAdjoint.Fiber E q) : C c = V c := by
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change originalModelAdjointCoefficientRetraction
      ((originalActualEndomorphismCoefficient E true q c).restrictScalars ℝ) = V c
    have hConj : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V c) =
        (originalActualEndomorphismCoefficient E true q c).restrictScalars ℝ := by
      change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V c)).restrictScalars ℝ = _
      rw [hV c]
    rw [← hConj, original_model_adjoint_coefficient_retraction_full_value]
  have hEnd (c : ASDAdjoint.Fiber E q) (z : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (C c) z =
        U (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) c (U.symm z)) := by
    let w := U.symm z
    have hRead : ASDReference.endCoefficient E true q w = z :=
      (hU w).symm.trans (U.apply_symm_apply z)
    have hw : E.outer.symmL ℂ q.val z = w := by
      have hr := original_actual_end_framing_inverse_value E true q hb w
      rw [hRead] at hr
      exact hr
    rw [hCV c]
    have hv := DFunLike.congr_fun (hV c) z
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (V c) z =
      originalActualEndomorphismCoefficient E true q c z at hv
    rw [hv]
    have h := original_actual_endomorphism_coefficient_full_value E true q hb c z
    change originalActualEndomorphismCoefficient E true q c z =
      ASDReference.endCoefficient E true q (ASDAdjoint.AdjointFiber.toEnd _ c (E.outer.symmL ℂ q.val z)) at h
    rw [h,hw,hU]
  have hComm : C (originalAdjointCommutator (E.Fiber q) a b) =
      originalAdjointCommutator SU2Model (C a) (C b) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (C (originalAdjointCommutator (E.Fiber q) a b)) z =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (originalAdjointCommutator SU2Model (C a) (C b)) z
    rw [hEnd,original_adjoint_commutator_toEnd_apply, map_sub,original_adjoint_commutator_toEnd_apply]
    simp only [hEnd,LinearIsometryEquiv.symm_apply_apply]
  rw [hComm]
  exact model_original_bracket_is_the_same_hilbert_adjoint (C a) (C b)

private theorem original_hilbert_adjoint_is_additive_in_the_connection_value
    (A B : su2) (x : SU2HilbertTrace.HilbertSU2) :
    SU2HilbertTrace.adjoint (A+B) x =
      SU2HilbertTrace.adjoint A x + SU2HilbertTrace.adjoint B x := by
  apply hilbert_matrix_injective
  rw [map_add,SU2HilbertTrace.toMatrix_adjoint,
    SU2HilbertTrace.toMatrix_adjoint,SU2HilbertTrace.toMatrix_adjoint]
  change ((A : Matrix2) + (B : Matrix2)) * SU2HilbertTrace.toMatrix x -
     SU2HilbertTrace.toMatrix x * ((A : Matrix2) + (B : Matrix2)) = _
  rw [add_mul,mul_add]
  abel

open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace

/-- The outgoing curvature increment with the original ordered time-space
slot. B2510 has zero reference curvature in precisely this slot, so the
read is also that of the full same original Cartan curvature once the
original smooth core has been consumed by the physical curvature provider. -/
noncomputable def sameOriginalMixedCurvatureColor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (r : Completion.PositiveTime) (y : Complement (ASDGeometry.endKnot (K := K) true)) (i : Fin 3) :
    SU2HilbertTrace.HilbertSU2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := ASDGeometry.endPoint S.completion true (y.val,r) (off y r)
  let fr := actualEndMetricFrame S true (y.val,r) (off y r) 1
  letI : ∀ z : ASDGeometry.Complement S.completion, NormedAddCommGroup (S.bundle.Fiber z) := fun z => S.bundle.normedFiber z
  letI : ∀ z : ASDGeometry.Complement S.completion, InnerProductSpace ℂ (S.bundle.Fiber z) := fun z => S.bundle.hermitianFiber z
  letI : ∀ z : ASDGeometry.Complement S.completion, FiniteDimensional ℂ (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberFiniteDimensional S.bundle z
  letI : ∀ z : ASDGeometry.Complement S.completion, CompleteSpace (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberCompleteSpace S.bundle z
  let Jt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val a.val.val 1 q
  exact AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficientLinear S.bundle true q
      (Jt ![fr 0,fr i.succ] - Jt ![fr i.succ,fr 0] +
        originalAdjointCommutator (S.bundle.Fiber q) (a.val.val q ![fr 0]) (a.val.val q ![fr i.succ])))

/-- The spatial covariant derivative of the same actual axial component,
in the same actual connection R, through the original sphere metric
model and the original Hilbert color. -/
noncomputable def sameOriginalSliceCovariantAxialColor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (r : Completion.PositiveTime) (hr : 1 < r.val)
    (y : Complement (ASDGeometry.endKnot (K := K) true)) (i : Fin 3) :
    SU2HilbertTrace.HilbertSU2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let b := ASDGeometry.endBoundaryPoint S.completion true (y.val,r) (off y r)
  let v := patchedConeFrame (ASDGeometry.endKnot (K := K) true) (ν : ℝ) 1 b i
  let τ := sameOutwardAxialComponent S a off r
  let A := R.connection true r hr
  exact mvfderiv (𝓡 3) τ y.val v +
    SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A.val A.property.1 b v) (τ y.val)

theorem same_original_mixed_curvature_and_true_slice_axial_covariant_derivative_equal_time_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ z : ASDGeometry.Complement S.completion, NormedAddCommGroup (S.bundle.Fiber z) := fun z => S.bundle.normedFiber z
    letI : ∀ z : ASDGeometry.Complement S.completion, InnerProductSpace ℂ (S.bundle.Fiber z) := fun z => S.bundle.hermitianFiber z
    letI : ∀ z : ASDGeometry.Complement S.completion, FiniteDimensional ℂ (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberFiniteDimensional S.bundle z
    letI : ∀ z : ASDGeometry.Complement S.completion, CompleteSpace (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberCompleteSpace S.bundle z
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
      (off : ∀ (y : B) (r : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
      (r : Completion.PositiveTime) (hr : 1 < r.val) (y : B) (i : Fin 3),
      let q := ASDGeometry.endPoint G true (y.val,r) (off y r)
      let fr := actualEndMetricFrame S true (y.val,r) (off y r) 1
      let C := originalActualAdjointEndCoefficientLinear E true q
      let I := AdjointModelIdentification.modelIdentification.val
      I (C (a.val.val q ![fr i.succ])) = (normalizedNativeBodySlice S a R r hr y) i →
      sameOriginalMixedCurvatureColor S a off r y i + sameOriginalSliceCovariantAxialColor S a R off r hr y i =
        I (C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 q ![fr 0,fr i.succ])) := by
  classical
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ z : ASDGeometry.Complement S.completion, NormedAddCommGroup (S.bundle.Fiber z) := fun z => S.bundle.normedFiber z
  letI : ∀ z : ASDGeometry.Complement S.completion, InnerProductSpace ℂ (S.bundle.Fiber z) := fun z => S.bundle.hermitianFiber z
  letI : ∀ z : ASDGeometry.Complement S.completion, FiniteDimensional ℂ (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberFiniteDimensional S.bundle z
  letI : ∀ z : ASDGeometry.Complement S.completion, CompleteSpace (S.bundle.Fiber z) := fun z => ASDAdjoint.fiberCompleteSpace S.bundle z
  dsimp only
  intro a R off r hr y i hsRead
  let Y := ASDGeometry.endKnot (K := K) true
  let p : UnitS3 × Completion.PositiveTime := (y.val,r)
  let q := ASDGeometry.endPoint G true p (off y r)
  let fr := actualEndMetricFrame S true p (off y r) 1
  let b := ASDGeometry.endBoundaryPoint G true p (off y r)
  let v := patchedConeFrame Y (ν : ℝ) 1 b i
  let C := originalActualAdjointEndCoefficientLinear E true q
  let I := AdjointModelIdentification.modelIdentification.val
  let Z := a.val.val q ![fr 0]
  let W := a.val.val q ![fr i.succ]
  let τ := sameOutwardAxialComponent S a off r
  let D := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val a.val.val 1 q
  let Jt := D ![fr 0,fr i.succ]
  let Js := D ![fr i.succ,fr 0]
  let Ar := R.connection true r hr
  let Ab := S.boundary true
  let M := originalAdjointCommutator (E.Fiber q)
  let Aᵦ := tangentFormToSU2 (𝓡 3) Ab.val Ab.property.1 b v
  let Aᵣ := tangentFormToSU2 (𝓡 3) Ar.val Ar.property.1 b v
  let Delta := SU2HilbertTrace.toActual (I (C W))
  have hb : b = y := Subtype.ext rfl
  have hZ : τ y.val = I (C Z) := by
    have hy : y.val ∈ (complementOpen Y : Set UnitS3) := y.property
    unfold τ sameOutwardAxialComponent
    rw [dite_eq_left hy]
  have hDelta : Aᵣ = Aᵦ + Delta := by
    apply Subtype.ext
    have hs' : (Delta : Matrix2) = Ar.val b v - Ab.val b v := by
      have hread : I (C W) = (normalizedNativeBodySlice S a R r hr y) i := hsRead
      unfold Delta
      rw [hread]
      simp only [normalizedNativeBodySlice,PiLp.toLp_apply]
      rw [SU2HilbertTrace.toActual.apply_symm_apply]
      change _ = Ar.val b (patchedConeFrame Y (ν : ℝ) 1 b i) -
        Ab.val b (patchedConeFrame Y (ν : ℝ) 1 b i)
      rw [hb]
    change (Ar.val b v) = (Aᵦ : Matrix2) + (Delta : Matrix2)
    rw [show (Aᵦ : Matrix2) = Ab.val b v from tangentFormToSU2_coe .., hs']
    abel
  have hSp : I (C Js) = mvfderiv (𝓡 3) τ y.val v + SU2HilbertTrace.adjoint Aᵦ (τ y.val) :=
    (original_spatial_derivative_of_actual_axial_color S hS a off r hr y i).2
  have hBr : I (C (M W Z)) = SU2HilbertTrace.adjoint Delta (τ y.val) := by
    rw [hZ]
    exact original_framed_spatial_bracket_reads_the_same_hilbert_adjoint E p (off y r) W Z
  have hSgn : (Jt - Js + M Z W) + (Js + M W Z) = Jt :=
    actual_mixed_cartan_rearranges_in_the_original_adjoint_fiber (E.Fiber q) Jt Js Z W
  have hColor := congrArg (fun m => I (C m)) hSgn
  simp only [map_add] at hColor
  change I (C (Jt - Js + M Z W)) +
      (mvfderiv (𝓡 3) τ y.val v + SU2HilbertTrace.adjoint Aᵣ (τ y.val)) = I (C Jt)
  rw [hDelta,original_hilbert_adjoint_is_additive_in_the_connection_value]
  rw [← add_assoc (mvfderiv (𝓡 3) τ y.val v) (SU2HilbertTrace.adjoint Aᵦ (τ y.val))
    (SU2HilbertTrace.adjoint Delta (τ y.val)),← hSp,← hBr]
  simpa only [map_add] using hColor

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
open Lean in
run_cmd do
 let a0 := ``same_original_native_spatial_derivative_of_axial_product_column_has_zero_connection_rows
 let a1 := ``actual_mixed_cartan_rearranges_in_the_original_adjoint_fiber
 let a2 := ``original_axial_column_is_parallel_on_its_actual_spatial_slice_germ
 let a3 := ``original_spatial_derivative_of_actual_axial_color
 let a4 := ``original_framed_spatial_bracket_reads_the_same_hilbert_adjoint
 let a5 := ``original_hilbert_adjoint_is_additive_in_the_connection_value
 let a6 := ``same_original_mixed_curvature_and_true_slice_axial_covariant_derivative_equal_time_jet
 for n in #[a0,a1,a2,a3,a4,a5,a6] do
  let some c := (← getEnv).find? n | throwError "missing B2790 reversed spatial proof"
  let some b := c.value? (allowOpaque := true) | throwError "missing native proof body"
  let ac ← collectAxioms n
  let s := #[``Classical.choice,``propext,``Quot.sound]
  unless !c.type.hasSorry && !b.hasSorry && !b.hasMVar && ac.all s.contains do
   throwError m!"B2790 native source still unverified: {n}"
  logInfo m!"B2790_NATIVE_REVERSE_MIXED_GEOMETRY_STD3 {n}"
end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
