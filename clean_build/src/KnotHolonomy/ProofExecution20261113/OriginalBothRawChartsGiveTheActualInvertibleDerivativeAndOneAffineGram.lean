import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram

universe u

open private gram_matrix_of_frame_change from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

/-- The extension need only agree on the open regular locus. Both derivatives
below are taken at the point of that locus, independently of the values on
the axis and outside the uniformizing source. -/
private theorem cover_germ
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (q : Model 4 → ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    let C := S.atlas.charts s;
    let D := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart;
    (∀ z : D, q z.val = ASDAdjoint.coverPoint ν C.chart z) →
    ∀ z : D,
      ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ q z.val ∧
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) q z.val).IsInvertible ∧
      ∀ v : Model 4, mfderiv 𝓘(ℝ, Model 4) (𝓡 4) q z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          ASDAdjoint.coverTangent ν C.chart z v := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro C D hq z
  obtain ⟨φ,hz,hpoint,hforward,hback⟩ :=
    original_complement_uniformizing_map_smooth_local_inverse S.completion
      C.positive_order.ne' C.chart z
  have heq : q =ᶠ[𝓝 z.val] φ := by
    filter_upwards [φ.open_source.mem_nhds hz, C.offAxis_open.mem_nhds z.property]
      with x hx ho
    exact (hq ⟨x,ho⟩).trans (hpoint ⟨x,ho⟩ hx).symm
  have hs : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ q z.val :=
    hforward.congr_of_eventuallyEq heq
  have hambient : (Subtype.val ∘ q : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap S.completion ν C.chart := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with x hx
    exact congrArg Subtype.val (hq ⟨x,hx⟩)
  refine ⟨hs,?_,original_complement_cover_mfderiv_eq_native_coverTangent
    S.completion ν C.chart z q hs hambient⟩
  have hrev : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ φ.symm (φ z.val) := by
    rw [hpoint z hz]
    exact hback
  have hi := original_smooth_local_coordinate_mfderiv_invertible φ z.val hz hforward hrev
  rw [heq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)]
  exact ContinuousLinearMap.isInvertible_equiv.comp hi

/-- At an off-axis point use the tangent of the same extension in both
arguments of the original physical metric. -/
private theorem cover_rows
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (q : Model 4 → ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    let C := S.atlas.charts s;
    let D := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart;
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
    let d := fun y => (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) q y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap;
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    (∀ z : D, q z.val = ASDAdjoint.coverPoint ν C.chart z) →
    IsOpen D ∧ ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ q D ∧
    ∀ y ∈ D, (d y).IsInvertible ∧
      ∀ i j, S.metricData.metric.tensor (q y) (d y (e i)) (d y (e j)) =
        CovariantSobolev.metricGram gc y i j := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro C D gc d e hq
  have hgerm := cover_germ S s q hq
  refine ⟨C.offAxis_open,fun y hy => (hgerm ⟨y,hy⟩).1.contMDiffWithinAt,?_⟩
  intro y hy
  let z : D := ⟨y,hy⟩
  obtain ⟨_,hi,ht⟩ := hgerm z
  refine ⟨hi.comp ContinuousLinearMap.isInvertible_equiv,?_⟩
  intro i j
  have hgram :=
    OriginalASDRegularSourcePRO002HigherFullAxisMetricRows.same_actual_full_axis_cover_metric_is_the_literal_native_metric_gram
      S hGeom s z
  have hcol (k : Fin 4) : d y (e k) = ASDAdjoint.coverTangent ν C.chart z (e k) :=
    ht (e k)
  rw [hcol i,hcol j]
  exact (congrArg (fun p : ASDGeometry.Complement S.completion =>
      S.metricData.metric.tensor p (ASDAdjoint.coverTangent ν C.chart z (e i))
        (ASDAdjoint.coverTangent ν C.chart z (e j))) (hq z)).trans
    (congrFun (congrFun hgram i) j)

/-- For an ordinary chart the physical frame is already the derivative
of the inverse chart on the standard axes. -/
private theorem ordinary_rows
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    let c := extChartAt (𝓡 4) a;
    let d := fun y => (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap;
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    IsOpen c.target ∧ ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ c.symm c.target ∧
    ∀ y ∈ c.target, (d y).IsInvertible ∧
      ∀ i j, S.metricData.metric.tensor (c.symm y) (d y (e i)) (d y (e j)) =
        ASDGeometry.chartMetricGram S.completion S.metricData.metric a y i j := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro c d e
  refine ⟨isOpen_extChartAt_target a,contMDiffOn_extChartAt_symm a,?_⟩
  intro y hy
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hy
  rw [(𝓡 4).range_eq_univ,mfderivWithin_univ] at hi
  refine ⟨hi.comp ContinuousLinearMap.isInvertible_equiv,?_⟩
  intro i j
  have hcol (k : Fin 4) : d y (e k) = chartFrame a y k := by
    unfold chartFrame
    rw [EuclideanSpace.basisFun_apply]
    rfl
  exact congrArg₂ (fun v w => S.metricData.metric.tensor (c.symm y) v w)
    (hcol i) (hcol j)

/-- The linear part of the rescaling is invertible in the actual model.
The reverse composition uses the inverse scale before applying the frame. -/
private theorem scaled_invertible (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4) (ht : 0 < t) :
    (t • L.toContinuousLinearMap).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := t⁻¹ • L.symm.toContinuousLinearMap) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro v
    change t • L (t⁻¹ • L.symm v) = v
    rw [map_smul,L.apply_symm_apply,smul_inv_smul₀ ht.ne']
  · apply ContinuousLinearMap.ext
    intro v
    change t⁻¹ • L.symm (t • L v) = v
    rw [map_smul,L.symm_apply_apply,inv_smul_smul₀ ht.ne']

/-- Apply the manifold chain rule before identifying the two model tangent
spaces. The derivative on the right retains its actual physical base point. -/
private theorem affine_chain
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (q : Model 4 → P) (b : Model 4) (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4)
    (z : Model 4) :
    let I := 𝓘(ℝ, Model 4);
    let J := 𝓡 4;
    let α := fun x => b + t • L x;
    ContMDiffAt I J ∞ q (α z) →
    (mfderiv I J (q ∘ α) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap =
      ((mfderiv I J q (α z)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (α z)).symm.toContinuousLinearMap).comp
          (t • L.toContinuousLinearMap) := by
  intro I J α hq
  have hα : HasFDerivAt α (t • L.toContinuousLinearMap) z :=
    (L.toContinuousLinearMap.hasFDerivAt.const_smul t).const_add b
  have hcomp := mfderiv_comp z (hq.mdifferentiableAt (by simp))
    hα.differentiableAt.mdifferentiableAt
  rw [hcomp,mfderiv_eq_fderiv,hα.fderiv]
  rfl

/-- Extract the scale after expanding the changed columns in the same four
physical directions. The matrix records only L, including at nonunit scale. -/
private theorem scaled_columns_and_gram
    {W : Type} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (T : W →L[ℝ] W →L[ℝ] ℝ)
    (d : Model 4 →L[ℝ] W) (g : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) (L : Model 4 ≃L[ℝ] Model 4) :
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let A := Matrix.of (fun i j : Fin 4 => (L (e j)) i);
    let dQ := d.comp (t • L.toContinuousLinearMap);
    (∀ i j, T (d (e i)) (d (e j)) = g i j) →
    (∀ i, dQ (e i) = t • ∑ k, A k i • d (e k)) ∧
    ∀ i j, T (dQ (e i)) (dQ (e j)) = t ^ 2 * (Aᵀ * g * A) i j := by
  intro e A dQ hg
  let ea := fun k => d (e k)
  let eb := fun i => d (L (e i))
  have hcol (i : Fin 4) : eb i = ∑ k, A k i • ea k := by
    have hrep : (∑ k, A k i • e k) = L (e i) := by
      simpa only [A,Matrix.of_apply,e,EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L (e i))
    have h := congrArg d hrep
    simp only [map_sum,map_smul] at h
    exact h.symm
  have hscaled (i : Fin 4) : dQ (e i) = t • eb i := by
    change d (t • L (e i)) = t • d (L (e i))
    exact map_smul d t _
  have hraw : Matrix.of (fun i j => T (ea i) (ea j)) = g :=
    Matrix.ext hg
  have hframe := gram_matrix_of_frame_change T ea eb A hcol
  rw [hraw] at hframe
  constructor
  · intro i
    rw [hscaled i,hcol i]
  · intro i j
    have hentry : T (eb i) (eb j) = (Aᵀ * g * A) i j :=
      congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j) hframe
    rw [hscaled i,hscaled j,map_smul (T (t • eb i)) t (eb j),map_smul T t (eb i)]
    change t * (t * T (eb i) (eb j)) = t ^ 2 * (Aᵀ * g * A) i j
    rw [hentry,pow_two,mul_assoc t t]

/-- In both original windows a single affine change gives the true derivative,
its four physical columns and the complete rescaled metric matrix. -/
theorem both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    let P := ASDGeometry.Complement S.completion;
    let V := Model 4;
    let I := 𝓘(ℝ, V);
    let J := 𝓡 4;
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (q : V → P) (D : Set V) (g : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g = CovariantSobolev.metricGram gc)) →
      let d := fun y => (mfderiv I J q y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap;
      IsOpen D ∧ ContMDiffOn I J ∞ q D ∧
      (∀ y ∈ D, (d y).IsInvertible ∧
        ∀ i j, S.metricData.metric.tensor (q y) (d y (e i)) (d y (e j)) = g y i j) ∧
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z;
        let Q := q ∘ α;
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (e j)) i);
        let G := fun z => P₀ᵀ * g (α z) * P₀;
        let dQ := fun z => (mfderiv I J Q z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap;
        ContMDiffOn I J ∞ Q (α ⁻¹' D) ∧
        ∀ z ∈ α ⁻¹' D, (dQ z).IsInvertible ∧
          (∀ i, dQ z (e i) = t • ∑ k, P₀ k i • d (α z) (e k)) ∧
          ∀ i j, S.metricData.metric.tensor (Q z) (dQ z (e i)) (dQ z (e j)) =
            t ^ 2 * G z i j := by
  intro Knot disk ν omega S hGeom
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro P V I J e q D g hcase d
  have hraw : IsOpen D ∧ ContMDiffOn I J ∞ q D ∧
      ∀ y ∈ D, (d y).IsInvertible ∧
        ∀ i j, S.metricData.metric.tensor (q y) (d y (e i)) (d y (e j)) = g y i j := by
    rcases hcase with ⟨a,rfl,rfl,rfl⟩ | ⟨s,h⟩
    · exact ordinary_rows S a
    · obtain ⟨hD,hpoint,hg⟩ := h
      subst D g
      exact cover_rows S hGeom s q hpoint
  obtain ⟨hopen,hsmooth,hd⟩ := hraw
  refine ⟨hopen,hsmooth,hd,?_⟩
  intro b t L ht α Q P₀ G dQ
  have hα : ContDiff ℝ ∞ α :=
    contDiff_const.add (L.contDiff.const_smul t)
  refine ⟨hsmooth.comp hα.contMDiff.contMDiffOn (Subset.refl _),?_⟩
  intro z hz
  have hy : α z ∈ D := hz
  have hchain : dQ z = (d (α z)).comp (t • L.toContinuousLinearMap) :=
    affine_chain q b t L z (hsmooth.contMDiffAt (hopen.mem_nhds hy))
  obtain ⟨hinv,hgram⟩ := hd (α z) hy
  rw [hchain]
  exact ⟨hinv.comp (scaled_invertible t L ht),
    scaled_columns_and_gram (S.metricData.metric.tensor (q (α z)))
      (d (α z)) (g (α z)) t L hgram⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    let P := ASDGeometry.Complement S.completion;
    let V := Model 4;
    let I := 𝓘(ℝ, V);
    let J := 𝓡 4;
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (q : V → P) (D : Set V) (g : V → Matrix (Fin 4) (Fin 4) ℝ),
      ((∃ a : P, q = (extChartAt J a).symm ∧ D = (extChartAt J a).target ∧
        g = ASDGeometry.chartMetricGram S.completion S.metricData.metric a) ∨
       (∃ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s);
        D = ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          q z.val = ASDAdjoint.coverPoint ν C.chart z) ∧
        g = CovariantSobolev.metricGram gc)) →
      let d := fun y => (mfderiv I J q y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap;
      IsOpen D ∧ ContMDiffOn I J ∞ q D ∧
      (∀ y ∈ D, (d y).IsInvertible ∧
        ∀ i j, S.metricData.metric.tensor (q y) (d y (e i)) (d y (e j)) = g y i j) ∧
      ∀ (b : V) (t : ℝ) (L : V ≃L[ℝ] V), 0 < t →
        let α := fun z => b + t • L z;
        let Q := q ∘ α;
        let P₀ := Matrix.of (fun i j : Fin 4 => (L (e j)) i);
        let G := fun z => P₀ᵀ * g (α z) * P₀;
        let dQ := fun z => (mfderiv I J Q z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap;
        ContMDiffOn I J ∞ Q (α ⁻¹' D) ∧
        ∀ z ∈ α ⁻¹' D, (dQ z).IsInvertible ∧
          (∀ i, dQ z (e i) = t • ∑ k, P₀ k i • d (α z) (e k)) ∧
          ∀ i j, S.metricData.metric.tensor (Q z) (dQ z (e i)) (dQ z (e j)) =
            t ^ 2 * G z i j := both_raw_charts_give_the_actual_invertible_derivative_and_one_affine_gram.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothRawChartsGiveTheActualInvertibleDerivativeAndOneAffineGram
