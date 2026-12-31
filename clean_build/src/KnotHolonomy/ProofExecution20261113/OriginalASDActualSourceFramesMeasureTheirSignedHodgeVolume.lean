import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
universe u

def ExpectedOriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let T := TangentSpace (𝓡 4) (M := P)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let f := fun q : P => ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
    let sign := fun q : P => if 0 < f q then (1 : ℝ) else -1
    (∀ a : P,
      let tr := trivializationAt (Model 4) T a
      let R := fun q => tr.continuousLinearMapAt ℝ q
      let W := fun q i => tr.symmL ℝ q (e i)
      let coeff := fun q => ASDGeometry.orientationForm G q (W q)
      ContinuousOn coeff tr.baseSet ∧
      ∀ q ∈ tr.baseSet, f q = coeff q *
        e.toBasis.det (fun i => R q (ASDGeometry.tangentFrame G q i))) ∧
    Measurable f ∧ Measurable sign ∧ AEStronglyMeasurable sign S.measure ∧
    (∀ q, sign q = 1 ∨ sign q = -1) ∧
    (∀ q, ASDGeometry.volumeCoefficient G S.metricData.metric q =
      sign q * Real.sqrt (ASDGeometry.metricGram G S.metricData.metric q).det)

open private actual_orientation_evaluation_smoothAt evaluated_top_form_basis_det modelBasisDet_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem actual_chart_orientation_coeff_continuous
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let T := TangentSpace (𝓡 4) (M := P)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ a : P,
      let tr := trivializationAt (Model 4) T a
      ContinuousOn
        (fun q => ASDGeometry.orientationForm G q (fun i => tr.symmL ℝ q (e i))) tr.baseSet := by
  intro P T e a tr q hq
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let s : P → Completion.Ambient disk := Subtype.val
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ s :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  let W : ∀ (y : P), Fin 4 → T y := fun y i => tr.symmL ℝ y (e i)
  have hLift (i : Fin 4) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model 4) y (W y i)) q := by
    have hLocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
        (fun y => Bundle.TotalSpace.mk' (Model 4) y (W y i)) tr.baseSet := by
      apply (tr.contMDiffOn_section_baseSet_iff (IB := 𝓡 4)).2
      refine (contMDiffOn_const (c := e i)).congr (fun y hy => ?_)
      change (tr ⟨y, tr.symmL ℝ y (e i)⟩).2 = e i
      rw [tr.symmL_apply hy, tr.apply_mk_symm hy]
    exact (hLocal q hq).contMDiffAt (tr.open_baseSet.mem_nhds hq)
  have hCompose (i : Fin 4) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model 4) (s y)
        (mfderiv (𝓡 4) (𝓡 4) s y (W y i))) q := by
    exact (hs.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp q (hLift i)
  have hEval := actual_orientation_evaluation_smoothAt G.ambientOrientation s q
    (fun y i => mfderiv (𝓡 4) (𝓡 4) s y (W y i)) hs.contMDiffAt hCompose
  exact hEval.continuousAt.continuousWithinAt

private theorem actual_chart_orientation_coeff_det
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let T := TangentSpace (𝓡 4) (M := P)
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ a : P,
      let tr := trivializationAt (Model 4) T a
      ∀ q ∈ tr.baseSet,
        ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) =
          ASDGeometry.orientationForm G q (fun i => tr.symmL ℝ q (e i)) *
            e.toBasis.det (fun i => tr.continuousLinearMapAt ℝ q (ASDGeometry.tangentFrame G q i)) := by
  intro P T e a tr q hq
  let C := tr.continuousLinearEquivAt ℝ q hq
  let b := e.toBasis.map C.symm.toLinearEquiv
  let v := ASDGeometry.tangentFrame G q
  have hBasis : (b : Fin 4 → T q) = fun i => tr.symmL ℝ q (e i) := by
    funext i
    change C.symm (e i) = tr.symmL ℝ q (e i)
    exact congrFun (tr.symm_continuousLinearEquivAt_eq hq) (e i)
  have hDet : b.det v = e.toBasis.det (fun i => tr.continuousLinearMapAt ℝ q (v i)) := by
    dsimp only [b]
    rw [Module.Basis.det_map]
    congr 1
    funext i
    change C (v i) = tr.continuousLinearMapAt ℝ q (v i)
    exact congrFun (tr.coe_continuousLinearEquivAt_eq hq) (v i)
  simpa only [hBasis, hDet] using
    (evaluated_top_form_basis_det b (ASDGeometry.orientationForm G q) v)

private theorem measurable_of_open_cover
    {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P] {F : P → ℝ}
    (U : P → Set P) (hOpen : ∀ a, IsOpen (U a)) (hCover : ∀ q, q ∈ U q)
    (hMeas : ∀ a, Measurable (fun q : U a => F q.1)) : Measurable F := by
  classical
  have hAll : (univ : Set P) ⊆ ⋃ a, U a := fun q _ => mem_iUnion.mpr ⟨q, hCover q⟩
  obtain ⟨A, hCount, hSub⟩ := (isLindelof_univ : IsLindelof (univ : Set P)).elim_countable_subcover U hOpen hAll
  let _ : Countable A := hCount.to_subtype
  have hCover' : ⋃ a : A, U a.1 = univ := by
    refine Subset.antisymm (subset_univ _) (fun q hq => ?_)
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hSub hq)
    obtain ⟨haA, hqa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, haA⟩, hqa⟩
  let V := fun a : A => U a.1
  let g := fun (a : A) (q : V a) => F q.1
  have hEq : ∀ (i j : A) (x : P) (hi : x ∈ V i) (hj : x ∈ V j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩ :=
    fun _ _ _ _ _ => rfl
  have hFn : liftCover V g hEq hCover' = F := by
    funext q
    have hq : q ∈ ⋃ a : A, V a := by rw [hCover']; exact mem_univ q
    obtain ⟨a, hqa⟩ := mem_iUnion.mp hq
    exact liftCover_of_mem hqa
  rw [← hFn]
  exact measurable_liftCover V (fun a => (hOpen a.1).measurableSet) g (fun a => hMeas a.1) hEq hCover'

private theorem actual_inverse_tangent_transition_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let T := TangentSpace (𝓡 4) (M := P)
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ a : P, Measurable (fun q : P =>
      ((trivializationAt (Model 4) T a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) T q).symmL ℝ q)) := by
  intro G P T hReads a
  exact (hReads a).2.2.2

private theorem actual_orientation_frame_borel
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    Measurable (fun q : P => ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)) := by
  intro G P hReads
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let T := TangentSpace (𝓡 4) (M := P)
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let tr := fun a : P => trivializationAt (Model 4) T a
  let f := fun q : P => ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
  have hLocal (a : P) : Measurable (fun q : (tr a).baseSet => f q.1) := by
    let R := fun q => (tr a).continuousLinearMapAt ℝ q
    let W := fun q i => (tr a).symmL ℝ q (e i)
    let coeff := fun q => ASDGeometry.orientationForm G q (W q)
    let invRead := fun q : P => (R q).comp ((tr q).symmL ℝ q)
    have hi : Measurable invRead := actual_inverse_tangent_transition_measurable S hReads a
    have hCoe : Measurable (fun q : (tr a).baseSet => coeff q.1) :=
      (continuousOn_iff_continuous_domRestrict.mp (actual_chart_orientation_coeff_continuous G a)).measurable
    have hColumn (i : Fin 4) : Measurable fun q => invRead q (e i) :=
      (ContinuousLinearMap.apply ℝ (Model 4) (e i)).continuous.measurable.comp hi
    have hDet : Measurable (fun q => e.toBasis.det (fun i => invRead q (e i))) :=
      (modelBasisDet_contDiff 4).continuous.measurable.comp (Measurable.of_eval hColumn)
    have hProd := hCoe.mul (hDet.comp (measurable_subtype_coe : Measurable (Subtype.val : (tr a).baseSet → P)))
    have hEq : (fun q : (tr a).baseSet => f q.1) =
        fun q => coeff q.1 * e.toBasis.det (fun i => invRead q.1 (e i)) := by
      funext q
      have hData (i : Fin 4) : (tr q.1).symmL ℝ q.1 (e i) = ASDGeometry.tangentFrame G q.1 i := by
        exact (congrFun ((tr q.1).symm_continuousLinearEquivAt_eq
          (mem_baseSet_trivializationAt (Model 4) T q.1)) (e i)).symm
      simpa only [invRead, ContinuousLinearMap.comp_apply, hData] using
        (actual_chart_orientation_coeff_det G a q.1 q.2)
    rw [hEq]
    exact hProd
  exact measurable_of_open_cover (fun a => (tr a).baseSet) (fun a => (tr a).open_baseSet)
    (fun a => mem_baseSet_trivializationAt (Model 4) T a) hLocal

theorem the_actual_source_frames_measure_their_signed_hodge_volume :
    ExpectedOriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume := by
  intro K disk ν omega S G P hReads T e f sign
  let _ : MeasurableSpace P := borel P
  have hf : Measurable f := actual_orientation_frame_borel S hReads
  have hsign : Measurable sign := measurable_const.piecewise (measurableSet_lt measurable_const hf) measurable_const
  refine ⟨fun a => ⟨actual_chart_orientation_coeff_continuous G a, actual_chart_orientation_coeff_det G a⟩,
    hf, hsign, hsign.aestronglyMeasurable, ?_, fun _ => rfl⟩
  intro q
  by_cases h : 0 < f q
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)


end KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
