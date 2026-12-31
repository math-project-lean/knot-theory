import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

universe u v

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1284:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8876bfb293e8_B1284_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (G : Type v) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G],
  let E := Model 4;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := fun (i : Fin 4) (f : E → F) x => fderiv ℝ f x (d i);
  let DG := fun (i : Fin 4) (f : E → G) x => fderiv ℝ f x (d i);
  let TestF := fun (O : Set E) (f : E → F) =>
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O;
  let TestG := fun (O : Set E) (f : E → G) =>
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O;
  ∀ (e : OpenPartialHomeomorph E E) (W : Set E), IsOpen W →
    IsCompact (closure W) → closure W ⊆ e.source →
    ContDiffOn ℝ ∞ (fun x : E => e x) e.source →
    ContDiffOn ℝ ∞ (fun y : E => e.symm y) e.target →
    ∀ A : E → F →L[ℝ] G, ContDiffOn ℝ ∞ A e.source →
      let V := (e : E → E) '' W;
      let dx := (volume : Measure E).restrict W;
      let dy := (volume : Measure E).restrict V;
      let Jac := fun x : E => |LinearMap.det (fderiv ℝ (fun z : E => e z) x).toLinearMap|;
      IsOpen V ∧ ContDiffOn ℝ ∞ Jac e.source ∧ (∀ x ∈ e.source, 0 < Jac x) ∧
      MeasurePreserving (W.indicator (fun x : E => e x))
        (dx.withDensity (fun x => ENNReal.ofReal (Jac x))) dy ∧
      ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
        ∀ (u : E → F) (du : Fin 4 → E → F), MemLp u 2 dy →
          (∀ i, MemLp (du i) 2 dy) →
          (∀ i v, TestF V v →
            (∫ y : E, inner ℝ (du i y) (v y) ∂dy) =
              -(∫ y : E, inner ℝ (u y) (D i v y) ∂dy)) →
          let q := fun x : E => A x (u (e x));
          let dq := fun (i : Fin 4) (x : E) =>
            fderiv ℝ A x (d i) (u (e x)) +
              A x (∑ j : Fin 4,
                (fderiv ℝ (fun z : E => e z) x (d i)).ofLp j • du j (e x));
          MemLp q 2 dx ∧ (∀ i, MemLp (dq i) 2 dx) ∧
          (eLpNorm q 2 dx + ∑ i : Fin 4, eLpNorm (dq i) 2 dx ≤
            C * (eLpNorm u 2 dy + ∑ i : Fin 4, eLpNorm (du i) 2 dy)) ∧
          ∀ i v, TestG W v →
            Integrable (fun x : E => inner ℝ (dq i x) (v x)) dx ∧
            Integrable (fun x : E => inner ℝ (q x) (DG i v x)) dx ∧
            (∫ x : E, inner ℝ (dq i x) (v x) ∂dx) =
              -(∫ x : E, inner ℝ (q x) (DG i v x) ∂dx)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev E4 := Model 4
private abbrev axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev dcoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (axis i)

private abbrev sourceVolume (U : Set E4) : Measure E4 := volume.restrict U
private abbrev chartImage (e : OpenPartialHomeomorph E4 E4) (W : Set E4) : Set E4 :=
  (e : E4 → E4) '' W
private abbrev chartDerivative (e : OpenPartialHomeomorph E4 E4) (x : E4) :=
  fderiv ℝ (fun y : E4 => e y) x
private abbrev jacobian (e : OpenPartialHomeomorph E4 E4) (x : E4) : ℝ :=
  |LinearMap.det (chartDerivative e x).toLinearMap|
private abbrev chartDensity (e : OpenPartialHomeomorph E4 E4) (W : Set E4) : Measure E4 :=
  (sourceVolume W).withDensity fun x => ENNReal.ofReal (jacobian e x)
private abbrev stretch (e : OpenPartialHomeomorph E4 E4) (i j : Fin 4) (x : E4) : ℝ :=
  ((chartDerivative e x) (axis i)).ofLp j

private theorem chart_deriv_at (e : OpenPartialHomeomorph E4 E4)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source) {x : E4} (hx : x ∈ e.source) :
    HasFDerivAt (fun y : E4 => e y) (chartDerivative e x) x :=
  ((hE.differentiableOn (by simp) x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt

private theorem chart_det_ne_zero (e : OpenPartialHomeomorph E4 E4)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    (hInv : ContDiffOn ℝ ∞ (fun y : E4 => e.symm y) e.target)
    {x : E4} (hx : x ∈ e.source) :
    LinearMap.det (chartDerivative e x).toLinearMap ≠ 0 := by
  have hComp := (chart_deriv_at e.symm hInv (e.mapsTo hx)).comp x (chart_deriv_at e hE hx)
  have he : (fun y : E4 => e.symm (e y)) =ᶠ[𝓝 x] (fun y => y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hId : (chartDerivative e.symm (e x)).comp (chartDerivative e x) =
      ContinuousLinearMap.id ℝ E4 := by
    exact hComp.fderiv.symm.trans (he.fderiv_eq.trans (hasFDerivAt_id x).fderiv)
  have hdet := congrArg (fun T : E4 →L[ℝ] E4 => LinearMap.det T.toLinearMap) hId
  change LinearMap.det ((chartDerivative e.symm (e x)).toLinearMap.comp (chartDerivative e x).toLinearMap)
    = LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro h
  simp only [h, mul_zero, zero_ne_one] at hdet

private theorem chart_stretch_smooth (e : OpenPartialHomeomorph E4 E4)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (stretch e i j) e.source := by
  have hV : ContDiffOn ℝ ∞ (fun x : E4 => chartDerivative e x (axis i)) e.source :=
    (hE.fderiv_of_isOpen e.open_source (by simp)).clm_apply contDiffOn_const
  let ev : E4 →L[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 4) ℝ).repr.toContinuousLinearEquiv.toContinuousLinearMap
    |> fun R => (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)).comp R
  have hEval (z : E4) : ev z = z.ofLp j := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j) ((EuclideanSpace.basisFun (Fin 4) ℝ).repr z) = _
    rw [EuclideanSpace.basisFun_inner]
    rfl
  have hSmooth : ContDiffOn ℝ ∞ (fun x : E4 => ev (chartDerivative e x (axis i))) e.source :=
    ev.contDiff.comp_contDiffOn hV
  simpa only [hEval] using hSmooth

private theorem chart_jac_smooth (e : OpenPartialHomeomorph E4 E4)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    (hInv : ContDiffOn ℝ ∞ (fun y : E4 => e.symm y) e.target) :
    ContDiffOn ℝ ∞ (jacobian e) e.source := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (i j : Fin 4) (x : E4) :
      (LinearMap.toMatrix b b (chartDerivative e x).toLinearMap) i j = stretch e j i x := by
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin 4) ℝ).repr
      ((chartDerivative e x) (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hDet : ContDiffOn ℝ ∞ (fun x : E4 => LinearMap.det (chartDerivative e x).toLinearMap) e.source := by
    simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', hb]
    apply ContDiffOn.sum
    intro σ _
    exact contDiffOn_const.mul (contDiffOn_prod fun i _ => chart_stretch_smooth e hE i (σ i))
  intro x hx
  have hAt := (hDet x hx).contDiffAt (e.open_source.mem_nhds hx)
  have hAbs := (contDiffAt_norm ℝ (chart_det_ne_zero e hE hInv hx)).comp x hAt
  exact (show ContDiffAt ℝ ∞ (jacobian e) x by simpa only [Function.comp_def,Real.norm_eq_abs] using hAbs).contDiffWithinAt

private theorem chart_actual_change (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source) :
    MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W)) := by
  classical
  refine ⟨(hE.continuousOn.mono hWS).measurable_piecewise continuous_zero.continuousOn hW.measurableSet, ?_⟩
  have he : (W.indicator (fun x : E4 => e x)) =ᵐ[chartDensity e W] (fun x => e x) := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
    exact Set.indicator_of_mem hx _
  rw [Measure.map_congr he]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume hW.measurableSet.nullMeasurableSet
    (fun x hx => (chart_deriv_at e hE (hWS hx)).hasFDerivWithinAt) (e.injOn.mono hWS)

private theorem chart_integral (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hJac : ContDiffOn ℝ ∞ (jacobian e) e.source)
    (hMP : MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W)))
    {f : E4 → ℝ} (hf : AEStronglyMeasurable f (sourceVolume (chartImage e W))) :
    (∫ y, f y ∂sourceVolume (chartImage e W)) =
      ∫ x, jacobian e x * f (e x) ∂sourceVolume W := by
  let p := W.indicator (fun x : E4 => e x)
  have hm := ((hJac.continuousOn.mono hWS).aemeasurable hW.measurableSet
    (μ := (volume : Measure E4))).ennreal_ofReal
  have hfin : ∀ᵐ x ∂sourceVolume W, ENNReal.ofReal (jacobian e x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  calc
    _ = ∫ x, f (p x) ∂chartDensity e W := by
      rw [← hMP.map_eq]
      exact integral_map hMP.measurable.aemeasurable (hMP.map_eq ▸ hf)
    _ = ∫ x, (ENNReal.ofReal (jacobian e x)).toReal • f (p x) ∂sourceVolume W :=
      integral_withDensity_eq_integral_toReal_smul₀ hm hfin _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
      change (ENNReal.ofReal (jacobian e x)).toReal • f (W.indicator (fun y : E4 => e y) x) = _
      rw [Set.indicator_of_mem hx, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

run_cmd recordBoundary "LITERAL_JACOBIAN_DENSITY_AND_RESTRICTED_CHANGE"


private abbrev TestOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set E4) (h : E4 → F) : Prop :=
  ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ W

private theorem dcoord_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {h : E4 → F} (hh : TestOn W h) (i : Fin 4) : TestOn W (dcoord i h) :=
  ⟨(hh.1.fderiv_right (by simp)).clm_apply contDiff_const, hh.2.1.fderiv_apply ℝ (axis i),
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hh.2.2⟩

private theorem test_zero_off {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {h : E4 → F} (hh : TestOn W h) {x : E4} (hx : x ∉ W) : h x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hs => hx (hh.2.2 hs))

private theorem test_from_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {h : E4 → F} (hs : ContDiffOn ℝ ∞ h W)
    (hc : HasCompactSupport h) (ht : tsupport h ⊆ W) : TestOn W h := by
  refine ⟨?_,hc,ht⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact (hs x hx).contDiffAt (hW.mem_nhds hx)
  · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hx' => hx (ht hx')))

private theorem scalar_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} (hW : IsOpen W) {h : E4 → F} (hh : TestOn W h)
    {a : E4 → ℝ} (ha : ContDiffOn ℝ ∞ a W) : TestOn W (fun x => a x • h x) := by
  have hs : tsupport (fun x => a x • h x) ⊆ tsupport h := by
    apply closure_minimal _ (isClosed_tsupport h)
    intro x hx
    apply subset_tsupport h
    by_contra hzero
    exact hx (by change a x • h x = 0; rw [Function.notMem_support.mp hzero, smul_zero])
  exact test_from_local hW (ha.smul hh.1.contDiffOn)
    (hh.2.1.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hh.2.2)

private theorem apply_test {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E4} (hW : IsOpen W) {h : E4 → F} (hh : TestOn W h)
    {A : E4 → F →L[ℝ] G} (hA : ContDiffOn ℝ ∞ A W) : TestOn W (fun x => A x (h x)) := by
  have hs : tsupport (fun x => A x (h x)) ⊆ tsupport h := by
    apply closure_minimal _ (isClosed_tsupport h)
    intro x hx
    apply subset_tsupport h
    by_contra hzero
    exact hx (by change A x (h x) = 0; rw [Function.notMem_support.mp hzero, map_zero])
  exact test_from_local hW (hA.clm_apply hh.1.contDiffOn)
    (hh.2.1.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hh.2.2)

private theorem test_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {f g : E4 → F} (hf : TestOn W f) (hg : TestOn W g) : TestOn W (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩

private theorem test_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {f g : E4 → F} (hf : TestOn W f) (hg : TestOn W g) : TestOn W (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (tsupport_sub _ _).trans (union_subset hf.2.2 hg.2.2)⟩

private theorem test_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {ι : Type*} (s : Finset ι) (f : ι → E4 → F)
    (hf : ∀ i, TestOn W (f i)) : TestOn W (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp only [tsupport_zero, empty_subset]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact test_add (hf i) ih

private abbrev pushField {F : Type*} [NormedAddCommGroup F]
    (e : OpenPartialHomeomorph E4 E4) (W : Set E4) (g : E4 → F) : E4 → F :=
  (chartImage e W).indicator (fun y => g (e.symm y))

private theorem push_value {F : Type*} [NormedAddCommGroup F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4} (hWS : W ⊆ e.source) (g : E4 → F)
    {x : E4} (hx : x ∈ W) : pushField e W g (e x) = g x := by
  rw [pushField, Set.indicator_of_mem (mem_image_of_mem e hx), e.left_inv (hWS hx)]

private theorem push_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4} (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hInv : ContDiffOn ℝ ∞ (fun y : E4 => e.symm y) e.target)
    {h : E4 → F} (hh : TestOn W h) : TestOn (chartImage e W) (pushField e W h) := by
  let V := chartImage e W
  have hV : IsOpen V := e.isOpen_image_of_subset_source hW hWS
  have hK : IsCompact (e '' tsupport h) :=
    hh.2.1.image_of_continuousOn (e.continuousOn.mono (hh.2.2.trans hWS))
  have hSup : tsupport (pushField e W h) ⊆ e '' tsupport h := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_cases hv : y ∈ V
    · obtain ⟨x,hx,rfl⟩ := hv
      refine ⟨x,?_,rfl⟩
      by_contra hx'
      exact hy ((push_value e hWS h hx).trans (image_eq_zero_of_notMem_tsupport hx'))
    · exact (hy (Set.indicator_of_notMem hv _)).elim
  have hVTarget : V ⊆ e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.mapsTo (hWS hx)
  have hOn : ContDiffOn ℝ ∞ (pushField e W h) V := by
    have h := hh.1.comp_contDiffOn (hInv.mono hVTarget)
    exact h.congr fun y hy => Set.indicator_of_mem hy _
  exact test_from_local hV hOn (hK.of_isClosed_subset (isClosed_tsupport _) hSup)
    (hSup.trans (image_mono hh.2.2))

private theorem inverse_image_eq (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hWS : W ⊆ e.source) : chartImage e.symm (chartImage e W) = W := by
  ext x
  constructor
  · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
    simpa only [e.left_inv (hWS hw)] using hw
  · intro hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (hWS hx)⟩

private theorem pull_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4} (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    {f : E4 → F} (hf : TestOn (chartImage e W) f) :
    TestOn W (W.indicator (fun x => f (e x))) := by
  have hy : chartImage e W ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.mapsTo (hWS hx)
  have h := push_test e.symm (e.isOpen_image_of_subset_source hW hWS) hy hE hf
  simpa only [pushField, inverse_image_eq e hWS, OpenPartialHomeomorph.symm_symm] using h

private theorem test_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {f : E4 → F} (hf : TestOn W f) (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] :
    MemLp f 2 μ :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

private theorem integrable_inner_fields {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure E4} {f g : E4 → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem test_ordinary_ibp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Set E4} {f g : E4 → F} (hf : TestOn W f) (hg : TestOn W g) (i : Fin 4) :
    (∫ x, inner ℝ (f x) (dcoord i g x) ∂sourceVolume W) =
      -(∫ x, inner ℝ (dcoord i f x) (g x) ∂sourceVolume W) := by
  have hl : (∫ x, inner ℝ (f x) (dcoord i g x) ∂sourceVolume W) =
      ∫ x, inner ℝ (f x) (dcoord i g x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [test_zero_off hf hx, inner_zero_left]
  have hr : (∫ x, inner ℝ (dcoord i f x) (g x) ∂sourceVolume W) =
      ∫ x, inner ℝ (dcoord i f x) (g x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [test_zero_off hg hx, inner_zero_right]
  rw [hl,hr]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (v := axis i) (B := innerSL ℝ)
    (integrable_inner_fields (test_memLp (dcoord_test hf i) volume) (test_memLp hg volume))
    (integrable_inner_fields (test_memLp hf volume) (test_memLp (dcoord_test hg i) volume))
    (integrable_inner_fields (test_memLp hf volume) (test_memLp hg volume))
    (fun x _ => hf.1.differentiable (by simp) x) (fun x _ => hg.1.differentiable (by simp) x)

private theorem chain_direction (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F} (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) {x : E4} (hx : x ∈ W) :
    dcoord i (W.indicator (fun y => f (e y))) x =
      ∑ j : Fin 4, stretch e i j x • dcoord j f (e x) := by
  have he : (W.indicator (fun y => f (e y))) =ᶠ[𝓝 x] (fun y => f (e y)) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact Set.indicator_of_mem hy _
  have hDer := ((hf.differentiable (by simp) (e x)).hasFDerivAt).comp x
    (chart_deriv_at e hE (hWS hx))
  have hb (z : E4) : ∑ j : Fin 4, z.ofLp j • axis j = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr z
  change fderiv ℝ (W.indicator (fun y => f (e y))) x (axis i) = _
  rw [he.fderiv_eq]
  change fderiv ℝ (f ∘ (e : E4 → E4)) x (axis i) = _
  rw [hDer.fderiv, ContinuousLinearMap.comp_apply, ← hb (chartDerivative e x (axis i))]
  simp only [map_sum, map_smul, stretch, dcoord]

run_cmd recordBoundary "COMPACT_PUSH_PULL_CHAIN_AND_ORDINARY_IBP"


private theorem chart_test_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hJac : ContDiffOn ℝ ∞ (jacobian e) e.source) (hPos : ∀ x ∈ e.source, 0 < jacobian e x)
    (hMP : MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W))) (a : E4 → ℝ) (h g : E4 → F)
    (hMeas : AEStronglyMeasurable
      (fun y => inner ℝ (g y) (pushField e W (fun x => (a x * (jacobian e x)⁻¹) • h x) y))
      (sourceVolume (chartImage e W))) :
    (∫ y, inner ℝ (g y) (pushField e W (fun x => (a x * (jacobian e x)⁻¹) • h x) y)
      ∂sourceVolume (chartImage e W)) =
      ∫ x, inner ℝ (a x • g (e x)) (h x) ∂sourceVolume W := by
  rw [chart_integral e hW hWS hJac hMP hMeas]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
  rw [push_value e hWS _ hx, real_inner_smul_right, real_inner_smul_left]
  calc
    _ = a x * (jacobian e x * (jacobian e x)⁻¹) * inner ℝ (g (e x)) (h x) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hPos x (hWS hx)).ne', mul_one]

private abbrev betaField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) (W : Set E4) (i j : Fin 4) (h : E4 → F) : E4 → F :=
  pushField e W (fun x => (stretch e i j x * (jacobian e x)⁻¹) • h x)

private abbrev gammaField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) (W : Set E4) (i : Fin 4) (h : E4 → F) : E4 → F :=
  pushField e W (fun x => (jacobian e x)⁻¹ • dcoord i h x)

private theorem chart_piola {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    (hInv : ContDiffOn ℝ ∞ (fun y : E4 => e.symm y) e.target)
    (hJac : ContDiffOn ℝ ∞ (jacobian e) e.source) (hPos : ∀ x ∈ e.source, 0 < jacobian e x)
    (hMP : MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W))) (i : Fin 4) {h : E4 → F} (hh : TestOn W h) :
    let V := chartImage e W
    let β := fun j => betaField e W i j h
    let γ := gammaField e W i h
    (∀ j, TestOn V (β j)) ∧ TestOn V γ ∧
      (∑ j : Fin 4, dcoord j (β j)) =ᵐ[sourceVolume V] γ := by
  let V := chartImage e W
  let ν := sourceVolume V
  let μ := sourceVolume W
  let β (j : Fin 4) := betaField e W i j h
  let γ := gammaField e W i h
  let divβ : E4 → F := ∑ j : Fin 4, dcoord j (β j)
  have hJInv : ContDiffOn ℝ ∞ (fun x => (jacobian e x)⁻¹) W :=
    (hJac.mono hWS).inv fun x hx => (hPos x (hWS hx)).ne'
  have hβ (j : Fin 4) : TestOn V (β j) :=
    push_test e hW hWS hInv (scalar_test hW hh (((chart_stretch_smooth e hE i j).mono hWS).mul hJInv))
  have hγ : TestOn V γ :=
    push_test e hW hWS hInv (scalar_test hW (dcoord_test hh i) hJInv)
  have hDiv : TestOn V divβ := test_sum Finset.univ _ (fun j => dcoord_test (hβ j) j)
  have hIB (f : E4 → F) (hf : TestOn V f) :
      (∫ y, inner ℝ (f y) (divβ y) ∂ν) = ∫ y, inner ℝ (f y) (γ y) ∂ν := by
    let pull := W.indicator (fun x => f (e x))
    have hpull : TestOn W pull := pull_test e hW hWS hE hf
    let pair (j : Fin 4) (x : E4) := inner ℝ (stretch e i j x • dcoord j f (e x)) (h x)
    have hPairInt (j : Fin 4) : Integrable (pair j) μ := by
      have hPj := pull_test e hW hWS hE (dcoord_test hf j)
      have hj := scalar_test hW hPj ((chart_stretch_smooth e hE i j).mono hWS)
      refine (integrable_inner_fields (test_memLp hj μ) (test_memLp hh μ)).congr ?_
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
      change inner ℝ (stretch e i j x • W.indicator (fun z => dcoord j f (e z)) x) (h x) = _
      rw [Set.indicator_of_mem hx]
    have hChange (j : Fin 4) :
        (∫ y, inner ℝ (dcoord j f y) (β j y) ∂ν) = ∫ x, pair j x ∂μ :=
      chart_test_pair e hW hWS hJac hPos hMP (stretch e i j) h (dcoord j f)
        (integrable_inner_fields (test_memLp (dcoord_test hf j) ν) (test_memLp (hβ j) ν)).aestronglyMeasurable
    have hChain : (∫ x, inner ℝ (dcoord i pull x) (h x) ∂μ) = ∑ j : Fin 4, ∫ x, pair j x ∂μ := by
      calc
        _ = ∫ x, ∑ j : Fin 4, pair j x ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
          change inner ℝ (dcoord i pull x) (h x) = _
          rw [chain_direction e hW hWS hE hf.1 i hx, sum_inner]
        _ = _ := integral_finsetSum _ (fun j _ => hPairInt j)
    have hGamma :
        (∫ y, inner ℝ (f y) (γ y) ∂ν) = ∫ x, inner ℝ (pull x) (dcoord i h x) ∂μ := by
      have he := chart_test_pair e hW hWS hJac hPos hMP (fun _ => (1 : ℝ)) (dcoord i h) f
        (by simpa only [one_mul] using
          (integrable_inner_fields (test_memLp hf ν) (test_memLp hγ ν)).aestronglyMeasurable)
      have hLift : (∫ y, inner ℝ (f y) (γ y) ∂ν) =
          ∫ x, inner ℝ (f (e x)) (dcoord i h x) ∂μ := by
        simpa only [one_mul,one_smul] using he
      refine hLift.trans ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
      change inner ℝ (f (e x)) (dcoord i h x) = inner ℝ (W.indicator (fun z => f (e z)) x) (dcoord i h x)
      rw [Set.indicator_of_mem hx]
    calc
      _ = (∑ j : Fin 4, (∫ y, inner ℝ (f y) (dcoord j (β j) y) ∂ν)) := by
        have hS (y : E4) : inner ℝ (f y) (divβ y) = ∑ j : Fin 4, inner ℝ (f y) (dcoord j (β j) y) := by
          simp only [divβ, Finset.sum_apply, inner_sum]
        simp_rw [hS]
        exact integral_finsetSum _ (fun j _ => integrable_inner_fields (test_memLp hf ν)
          (test_memLp (dcoord_test (hβ j) j) ν))
      _ = -(∑ j : Fin 4, ∫ x, pair j x ∂μ) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact (test_ordinary_ibp hf (hβ j) j).trans (congrArg Neg.neg (hChange j))
      _ = _ := by
        rw [← hChain, ← test_ordinary_ibp hpull hh i, ← hGamma]
  let err := divβ - γ
  have hErr : TestOn V err := test_sub hDiv hγ
  have hInt : Integrable (fun y => inner ℝ (err y) (err y)) ν :=
    integrable_inner_fields (test_memLp hErr ν) (test_memLp hErr ν)
  have hSq : (∫ y, inner ℝ (err y) (err y) ∂ν) = 0 := by
    change (∫ y, inner ℝ (err y) (divβ y - γ y) ∂ν) = 0
    simp_rw [inner_sub_right]
    rw [integral_sub (integrable_inner_fields (test_memLp hErr ν) (test_memLp hDiv ν))
      (integrable_inner_fields (test_memLp hErr ν) (test_memLp hγ ν))]
    exact sub_eq_zero.mpr (hIB err hErr)
  have hAE := (integral_eq_zero_iff_of_nonneg
      (fun _ => real_inner_self_nonneg) hInt).mp hSq
  refine ⟨hβ,hγ,?_⟩
  filter_upwards [hAE] with y hy
  have hz : err y = 0 := inner_self_eq_zero.mp hy
  exact sub_eq_zero.mp hz

run_cmd recordBoundary "PIOLA_FROM_ORDINARY_IBP_AND_SQUARED_DIVERGENCE_TEST"


private theorem plain_weak_transfer {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hWS : W ⊆ e.source)
    (hE : ContDiffOn ℝ ∞ (fun x : E4 => e x) e.source)
    (hInv : ContDiffOn ℝ ∞ (fun y : E4 => e.symm y) e.target)
    (hJac : ContDiffOn ℝ ∞ (jacobian e) e.source) (hPos : ∀ x ∈ e.source, 0 < jacobian e x)
    (hMP : MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W)))
    (u : E4 → F) (du : Fin 4 → E4 → F)
    (hu : MemLp u 2 (sourceVolume (chartImage e W)))
    (hdu : ∀ j, MemLp (du j) 2 (sourceVolume (chartImage e W)))
    (hWeak : ∀ j v, TestOn (chartImage e W) v →
      (∫ y, inner ℝ (du j y) (v y) ∂sourceVolume (chartImage e W)) =
        -(∫ y, inner ℝ (u y) (dcoord j v y) ∂sourceVolume (chartImage e W)))
    (i : Fin 4)
    (hL : ∀ j, MemLp (fun x => stretch e i j x • du j (e x)) 2 (sourceVolume W))
    {h : E4 → F} (hh : TestOn W h) :
    (∫ x, inner ℝ (∑ j : Fin 4, stretch e i j x • du j (e x)) (h x) ∂sourceVolume W) =
      -(∫ x, inner ℝ (u (e x)) (dcoord i h x) ∂sourceVolume W) := by
  let β j := betaField e W i j h
  let γ := gammaField e W i h
  let V := chartImage e W
  let ν := sourceVolume V
  let μ := sourceVolume W
  obtain ⟨hβ,hγ,hPiola⟩ := chart_piola e hW hWS hE hInv hJac hPos hMP i hh
  have hPush (j : Fin 4) :
      (∫ y, inner ℝ (du j y) (β j y) ∂ν) =
        ∫ x, inner ℝ (stretch e i j x • du j (e x)) (h x) ∂μ :=
    chart_test_pair e hW hWS hJac hPos hMP (stretch e i j) h (du j)
      (integrable_inner_fields (hdu j) (test_memLp (hβ j) ν)).aestronglyMeasurable
  have hPush' :
      (∫ y, inner ℝ (u y) (γ y) ∂ν) =
        ∫ x, inner ℝ (u (e x)) (dcoord i h x) ∂μ := by
    have he := chart_test_pair e hW hWS hJac hPos hMP (fun _ => (1 : ℝ)) (dcoord i h) u
      (by simpa only [one_mul] using (integrable_inner_fields hu (test_memLp hγ ν)).aestronglyMeasurable)
    simpa only [one_mul,one_smul] using he
  have hInt (j : Fin 4) : Integrable (fun y => inner ℝ (u y) (dcoord j (β j) y)) ν :=
    integrable_inner_fields hu (test_memLp (dcoord_test (hβ j) j) ν)
  have heSum : (∫ y, ∑ j : Fin 4, inner ℝ (u y) (dcoord j (β j) y) ∂ν) =
      ∫ y, inner ℝ (u y) (γ y) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hPiola] with y hy
    change (∑ j : Fin 4, dcoord j (β j)) y = γ y at hy
    rw [← hy]
    simp only [Finset.sum_apply, inner_sum]
  calc
    _ = ∑ j : Fin 4, ∫ x, inner ℝ (stretch e i j x • du j (e x)) (h x) ∂μ := by
      simp_rw [sum_inner]
      exact integral_finsetSum _ (fun j _ => integrable_inner_fields (hL j) (test_memLp hh μ))
    _ = ∑ j : Fin 4, ∫ y, inner ℝ (du j y) (β j y) ∂ν := by simp_rw [hPush]
    _ = -(∑ j : Fin 4, ∫ y, inner ℝ (u y) (dcoord j (β j) y) ∂ν) := by
      have hEq (j : Fin 4) : (∫ y, inner ℝ (du j y) (β j y) ∂ν) =
          -(∫ y, inner ℝ (u y) (dcoord j (β j) y) ∂ν) := hWeak j (β j) (hβ j)
      simp_rw [hEq, Finset.sum_neg_distrib]
    _ = _ := by rw [← integral_finsetSum _ (fun j _ => hInt j), heSum, hPush']

private theorem pull_memLp_bounds {F : Type*} [NormedAddCommGroup F]
    (e : OpenPartialHomeomorph E4 E4) {W : Set E4}
    (hW : IsOpen W) (hC : IsCompact (closure W)) (hWS : closure W ⊆ e.source)
    (hJac : ContDiffOn ℝ ∞ (jacobian e) e.source) (hPos : ∀ x ∈ e.source, 0 < jacobian e x)
    (hMP : MeasurePreserving (W.indicator (fun x : E4 => e x)) (chartDensity e W)
      (sourceVolume (chartImage e W))) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ f : E4 → F, MemLp f 2 (sourceVolume (chartImage e W)) →
        MemLp (fun x => f (e x)) 2 (sourceVolume W) ∧
          eLpNorm (fun x => f (e x)) 2 (sourceVolume W) ≤ C * eLpNorm f 2 (sourceVolume (chartImage e W)) := by
  have hMin : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure W, m ≤ jacobian e x := by
    by_cases hn : (closure W).Nonempty
    · obtain ⟨x,hx,hm⟩ := hC.exists_isMinOn hn (hJac.continuousOn.mono hWS)
      exact ⟨_,hPos x (hWS hx),hm⟩
    · exact ⟨1,zero_lt_one,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨m,hm,hMin⟩ := hMin
  let a := ENNReal.ofReal m
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have haTop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLo : a • sourceVolume W ≤ chartDensity e W := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
    exact ENNReal.ofReal_le_ofReal (hMin x (subset_closure hx))
  have hDom : sourceVolume W ≤ a⁻¹ • chartDensity e W := by
    intro s
    have hs := hLo s
    simp only [Measure.smul_apply, smul_eq_mul] at hs ⊢
    calc
      _ = a⁻¹ * (a * sourceVolume W s) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha haTop, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs zero_le
  let K := (a⁻¹)^((1 / (2 : ℝ≥0∞)).toReal)
  have hiTop : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hiTop
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (max_lt_iff.mpr ⟨ENNReal.one_lt_top,hK.lt_top⟩).ne, ?_⟩
  intro f hf
  have he : (f ∘ W.indicator (fun x : E4 => e x)) =ᵐ[sourceVolume W] (fun x => f (e x)) := by
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
    exact congrArg f (Set.indicator_of_mem hx _)
  refine ⟨(memLp_congr_ae he).mp ((hf.comp_measurePreserving hMP).of_measure_le_smul hiTop hDom), ?_⟩
  rw [← eLpNorm_congr_ae he]
  calc
    _ ≤ K * eLpNorm (f ∘ W.indicator (fun x : E4 => e x)) 2 (chartDensity e W) :=
      eLpNorm_le_of_measure_le_smul hDom
    _ = K * eLpNorm f 2 (sourceVolume (chartImage e W)) := by
      rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hMP]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le

private theorem multiplier_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E4} (hW : IsOpen W) (hC : IsCompact (closure W))
    {A : E4 → F →L[ℝ] G} (hA : ContinuousOn A (closure W)) {K : ℝ}
    (hK : ∀ x ∈ W, ‖A x‖ ≤ K) {f : E4 → F} (hf : MemLp f 2 (sourceVolume W)) :
    MemLp (fun x => A x (f x)) 2 (sourceVolume W) ∧
      eLpNorm (fun x => A x (f x)) 2 (sourceVolume W) ≤ ENNReal.ofReal K * eLpNorm f 2 (sourceVolume W) := by
  have hm : AEStronglyMeasurable A (sourceVolume W) :=
    (hA.aestronglyMeasurable_of_isCompact hC hC.measurableSet).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hc : Continuous (fun p : (F →L[ℝ] G) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hs : AEStronglyMeasurable (fun x => A x (f x)) (sourceVolume W) :=
    hc.comp_aestronglyMeasurable (hm.prodMk hf.aestronglyMeasurable)
  have hL : ∀ᵐ x ∂sourceVolume W, ‖A x (f x)‖ ≤ K * ‖f x‖ := by
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E4))] with x hx
    exact ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _))
  exact ⟨hf.of_le_mul hs hL, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hs hL 2⟩

private theorem common_coefficient_bound {I F G : Type*} [Fintype I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E4} (hC : IsCompact (closure W)) (A : I → E4 → F →L[ℝ] G)
    (hA : ∀ i, ContinuousOn (A i) (closure W)) :
    ∃ K : ℝ, 0 < K ∧ ∀ i x, x ∈ W → ‖A i x‖ ≤ K := by
  classical
  have hb (i : I) : ∃ c : ℝ, ∀ x ∈ closure W, ‖A i x‖ ≤ c :=
    hC.exists_bound_of_continuousOn (hA i)
  choose c hc using hb
  let K := 1 + ∑ i : I, max 0 (c i)
  have hn : 0 ≤ ∑ i : I, max 0 (c i) := Finset.sum_nonneg fun i _ => le_max_left _ _
  refine ⟨K,by dsimp only [K]; linarith,?_⟩
  intro i x hx
  exact (hc i x (subset_closure hx)).trans ((le_max_right 0 (c i)).trans
    ((Finset.single_le_sum (fun j _ => le_max_left 0 (c j)) (Finset.mem_univ i)).trans (by dsimp only [K]; linarith)))

run_cmd recordBoundary "BOTH_ORIGINAL_L2_MEASURE_BOUNDS_AND_SAME_ROUGH_WEAK_TEST"


private def adjointCLM {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] :
    (F →L[ℝ] G) →L[ℝ] (G →L[ℝ] F) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := G)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem adjoint_frame_jet {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {U : Set E4} (hU : IsOpen U) {A : E4 → F →L[ℝ] G} (hA : ContDiffOn ℝ ∞ A U)
    {v : E4 → G} (hv : ContDiff ℝ ∞ v) (i : Fin 4) {x : E4} (hx : x ∈ U) :
    dcoord i (fun y => (A y).adjoint (v y)) x =
      (A x).adjoint (dcoord i v x) + (dcoord i A x).adjoint (v x) := by
  have hAD := (hA.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hAD' := adjointCLM.hasFDerivAt.comp x hAD.hasFDerivAt
  have hC := hAD'.clm_apply ((hv.differentiable (by simp) x).hasFDerivAt)
  have hDiff : fderiv ℝ (fun y => (A y).adjoint (v y)) x = _ := hC.fderiv
  change fderiv ℝ (fun y => (A y).adjoint (v y)) x (axis i) = _
  rw [hDiff]
  rfl

run_cmd recordBoundary "ACTUAL_MOVING_FRAME_ADJOINT_JET"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets : literalOriginalJudgment.{u,v} := by

  unfold literalOriginalJudgment
  intro F _ _ _ G _ _ _ E d D DG TestF TestG e W hW hCompact hClosure hE hInv A hA V dx dy Jac
  have hWS : W ⊆ e.source := subset_closure.trans hClosure
  have hV : IsOpen V := e.isOpen_image_of_subset_source hW hWS
  have hJac : ContDiffOn ℝ ∞ Jac e.source := chart_jac_smooth e hE hInv
  have hPos (x : E) (hx : x ∈ e.source) : 0 < Jac x := abs_pos.mpr (chart_det_ne_zero e hE hInv hx)
  have hMP : MeasurePreserving (W.indicator (fun x : E => e x))
      (dx.withDensity (fun x => ENNReal.ofReal (Jac x))) dy :=
    chart_actual_change e hW hWS hE
  refine ⟨hV,hJac,hPos,hMP,?_⟩
  obtain ⟨L,hL,hLtop,hPull⟩ := pull_memLp_bounds (F := F) e hW hCompact hClosure hJac hPos hMP
  let DA (i : Fin 4) (x : E) := dcoord i A x
  let BA (i j : Fin 4) (x : E) := stretch e i j x • A x
  have hDA (i : Fin 4) : ContDiffOn ℝ ∞ (DA i) e.source :=
    (hA.fderiv_of_isOpen e.open_source (by simp)).clm_apply contDiffOn_const
  have hBA (i j : Fin 4) : ContDiffOn ℝ ∞ (BA i j) e.source :=
    (chart_stretch_smooth e hE i j).smul hA
  let Fam : Option (Fin 4 ⊕ (Fin 4 × Fin 4)) → E → F →L[ℝ] G
    | none => A
    | some (.inl i) => DA i
    | some (.inr (i,j)) => BA i j
  have hFam (i : Option (Fin 4 ⊕ (Fin 4 × Fin 4))) : ContinuousOn (Fam i) (closure W) := by
    rcases i with _ | (i | ⟨i,j⟩)
    · exact hA.continuousOn.mono hClosure
    · exact (hDA i).continuousOn.mono hClosure
    · exact (hBA i j).continuousOn.mono hClosure
  obtain ⟨K,hK,hBounds⟩ := common_coefficient_bound hCompact Fam hFam
  let B : ℝ≥0∞ := ENNReal.ofReal K * L
  let C : ℝ≥0∞ := 5 * B
  have hBpos : 0 < B := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hK).ne' hL.ne')
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop
  have hCpos : 0 < C := pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hBpos.ne')
  refine ⟨C, hCpos, ENNReal.mul_ne_top (by norm_num) hBtop,?_⟩
  intro u du hu hdu hWeak q dq
  have hPU := hPull u hu
  have hPD (j : Fin 4) := hPull (du j) (hdu j)
  let dPlain (i : Fin 4) (x : E) := ∑ j : Fin 4, stretch e i j x • du j (e x)
  let dAField (i : Fin 4) (x : E) := DA i x (u (e x))
  let terms (i j : Fin 4) (x : E) := BA i j x (du j (e x))
  have hdq (i : Fin 4) : dq i = dAField i + ∑ j : Fin 4, terms i j := by
    funext x
    change DA i x (u (e x)) + A x (dPlain i x) = _
    simp only [Pi.add_apply, Finset.sum_apply, dPlain, dAField, terms, BA, map_sum, map_smul, smul_apply]
  have hq := multiplier_bound hW hCompact (hFam none) (hBounds none) hPU.1
  have h1 (i : Fin 4) :=
    multiplier_bound hW hCompact (hFam (some (.inl i))) (hBounds (some (.inl i))) hPU.1
  have h2 (i j : Fin 4) :=
    multiplier_bound hW hCompact (hFam (some (.inr (i,j)))) (hBounds (some (.inr (i,j)))) (hPD j).1
  have hQmem : MemLp q 2 dx := hq.1
  have hSumMem (i : Fin 4) : MemLp (∑ j : Fin 4, terms i j) 2 dx :=
    memLp_finsetSum Finset.univ fun j _ => (h2 i j).1
  have hDmem (i : Fin 4) : MemLp (dq i) 2 dx := by
    rw [hdq]
    exact (h1 i).1.add (hSumMem i)
  refine ⟨hQmem,hDmem,?_,?_⟩
  · let Total := eLpNorm u 2 dy + ∑ i : Fin 4, eLpNorm (du i) 2 dy
    have hqEst : eLpNorm q 2 dx ≤ B * Total := by
      calc
        _ ≤ ENNReal.ofReal K * (L * eLpNorm u 2 dy) :=
          hq.2.trans (mul_le_mul_of_nonneg_left hPU.2 zero_le)
        _ = B * eLpNorm u 2 dy := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le
    have hdEst (i : Fin 4) : eLpNorm (dq i) 2 dx ≤ B * Total := by
      rw [hdq]
      calc
        _ ≤ eLpNorm (dAField i) 2 dx + eLpNorm (∑ j : Fin 4, terms i j) 2 dx :=
          eLpNorm_add_le (by norm_num)
        _ ≤ B * eLpNorm u 2 dy + ∑ j : Fin 4, B * eLpNorm (du j) 2 dy := by
          apply add_le_add
          · exact (h1 i).2.trans ((mul_le_mul_of_nonneg_left hPU.2 zero_le).trans_eq (mul_assoc _ _ _).symm)
          · apply (eLpNorm_sum_le (by norm_num)).trans
            apply Finset.sum_le_sum
            intro j _
            exact (h2 i j).2.trans ((mul_le_mul_of_nonneg_left (hPD j).2 zero_le).trans_eq (mul_assoc _ _ _).symm)
        _ = _ := by simp only [Total, mul_add, Finset.mul_sum]
    calc
      _ ≤ B * Total + ∑ _ : Fin 4, B * Total := add_le_add hqEst (Finset.sum_le_sum fun i _ => hdEst i)
      _ = C * Total := by simp [C,Finset.sum_const,nsmul_eq_mul]; ring
  · run_tac liftM (recordBoundary "ACTUAL_UNIFORM_PULL_AND_FRAME_MEASURED_NORM")
    intro i v hv
    have hv' : TestOn W v := hv
    have hVd := dcoord_test hv' i
    refine ⟨integrable_inner_fields (hDmem i) (test_memLp hv' dx),
      integrable_inner_fields hQmem (test_memLp hVd dx),?_⟩
    let testA (x : E) := (A x).adjoint (v x)
    have hadj : ContDiffOn ℝ ∞ (fun x : E => (A x).adjoint) W := by
      change ContDiffOn ℝ ∞ ((adjointCLM (F := F) (G := G)) ∘ A) W
      exact (adjointCLM.contDiff.comp_contDiffOn hA).mono hWS
    have hTestA : TestOn W testA := apply_test hW hv' hadj
    have hStretch (j : Fin 4) :
        MemLp (fun x => stretch e i j x • du j (e x)) 2 dx := by
      let D (x : E) : F →L[ℝ] F := stretch e i j x • ContinuousLinearMap.id ℝ F
      have hSmoothD : ContDiffOn ℝ ∞ D e.source :=
        (chart_stretch_smooth e hE i j).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ F))
      have hD : ContinuousOn D (closure W) := hSmoothD.continuousOn.mono hClosure
      obtain ⟨M,hM⟩ := hCompact.exists_bound_of_continuousOn hD
      exact (multiplier_bound hW hCompact hD (fun x hx => hM x (subset_closure hx)) (hPD j).1).1
    have hPlain := plain_weak_transfer e hW hWS hE hInv hJac hPos hMP u du hu hdu hWeak i hStretch hTestA
    have hPlainM : MemLp (dPlain i) 2 dx := by
      have hsum := memLp_finsetSum Finset.univ (fun j _ => hStretch j)
      simpa only [dPlain,Finset.sum_apply] using hsum
    have hIntA := integrable_inner_fields (h1 i).1 (test_memLp hv' dx)
    have hIntQ := integrable_inner_fields hQmem (test_memLp hVd dx)
    have hIntP := integrable_inner_fields hPlainM (test_memLp hTestA dx)
    have hLeft :
        (∫ x, inner ℝ (dq i x) (v x) ∂dx) =
          (∫ x, inner ℝ (dAField i x) (v x) ∂dx) + (∫ x, inner ℝ (dPlain i x) (testA x) ∂dx) := by
      rw [← integral_add hIntA hIntP]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change inner ℝ (DA i x (u (e x)) + A x (dPlain i x)) (v x) =
        inner ℝ (DA i x (u (e x))) (v x) + inner ℝ (dPlain i x) ((A x).adjoint (v x))
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_right]
    have hRight :
        (∫ x, inner ℝ (u (e x)) (dcoord i testA x) ∂dx) =
          (∫ x, inner ℝ (q x) (dcoord i v x) ∂dx) + (∫ x, inner ℝ (dAField i x) (v x) ∂dx) := by
      rw [← integral_add hIntQ hIntA]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E))] with x hx
      change inner ℝ (u (e x)) (dcoord i (fun y => (A y).adjoint (v y)) x) =
        inner ℝ (A x (u (e x))) (dcoord i v x) + inner ℝ (DA i x (u (e x))) (v x)
      rw [adjoint_frame_jet e.open_source hA hv'.1 i (hWS hx),
        inner_add_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rw [hRight] at hPlain
    rw [hLeft]
    linarith

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
