import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe uB2898C

-- B2898: all-directions CLM representative of the original angular form.
private def b2898_coordinate (i : Fin 4) : Model 4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private def b2898_baseCLM : Model 4 →L[ℝ] Model 2 :=
  (b2898_coordinate 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (b2898_coordinate 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem b2898_baseCLM_apply (z : Model 4) :
    b2898_baseCLM z = ASDGeometry.baseCoordinates z := by
  rfl

private def b2898_nativeEtaCoefficient (χ : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  χ (ASDGeometry.normalRadius z) •
    (((z 2)^2 + (z 3)^2)⁻¹ • (z 2 • b2898_coordinate 3 - z 3 • b2898_coordinate 2) +
      (a (b2898_baseCLM z)).comp b2898_baseCLM)

private theorem b2898_nativeEtaCoefficient_apply
    (χ : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4) :
    b2898_nativeEtaCoefficient χ a z v =
      χ (ASDGeometry.normalRadius z) *
        (ASDGeometry.angularCoefficient z v +
          a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)) := by
  unfold b2898_nativeEtaCoefficient ASDGeometry.angularCoefficient
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, b2898_baseCLM_apply]
  change χ (ASDGeometry.normalRadius z) *
    ((((z 2)^2 + (z 3)^2)⁻¹) * (z 2 * v 3 - z 3 * v 2) +
      a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)) =
    χ (ASDGeometry.normalRadius z) *
      ((z 2 * v 3 - z 3 * v 2) / ((z 2)^2 + (z 3)^2) +
        a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v))
  rw [div_eq_mul_inv, mul_comm (z 2 * v 3 - z 3 * v 2)]

private theorem b2898_nativeEtaCoefficient_smoothAt
    (χ : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) (z : Model 4)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ (b2898_nativeEtaCoefficient χ a) z := by
  have hdenPos : 0 < (z 2)^2 + (z 3)^2 := by
    rcases not_and_or.mp hn with h2 | h3
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h3)
  rw [← contMDiffAt_iff_contDiffAt]
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro v
  rw [contMDiffAt_iff_contDiffAt]
  simp only [b2898_nativeEtaCoefficient_apply]
  have hs2 : ContDiffAt ℝ ∞ (fun x : Model 4 => x 2) z :=
    (b2898_coordinate 2).contDiff.contDiffAt
  have hs3 : ContDiffAt ℝ ∞ (fun x : Model 4 => x 3) z :=
    (b2898_coordinate 3).contDiff.contDiffAt
  have hd := (hs2.pow 2).add (hs3.pow 2)
  have hr : ContDiffAt ℝ ∞ ASDGeometry.normalRadius z :=
    (Real.contDiffAt_sqrt hdenPos.ne').comp z hd
  have hn2 : ContDiffAt ℝ ∞ (fun x : Model 4 => ASDGeometry.angularCoefficient x v) z :=
    ((hs2.mul (contDiffAt_const (c := v 3))).sub (hs3.mul (contDiffAt_const (c := v 2)))).div hd hdenPos.ne'
  have hA := ha.contDiffAt.comp z (b2898_baseCLM.contDiff.contDiffAt)
  have hA' : ContDiffAt ℝ ∞ (fun x : Model 4 =>
      a (ASDGeometry.baseCoordinates x) (ASDGeometry.baseCoordinates v)) z := by
    simpa only [Function.comp_apply, b2898_baseCLM_apply] using
      hA.clm_apply (contDiffAt_const (c := b2898_baseCLM v))
  exact (hχ.contDiffAt.comp z hr).mul (hn2.add hA')

private theorem the_actual_original_angular_form_has_its_all_direction_smooth_coefficient :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uB2898C} disk nu omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (s : Completion.Surface disk),
      let C := S.metricData.normalCharts s
      ∃ e : Model 4 → Model 4 →L[ℝ] ℝ,
        (∀ (z : Model 4) (_hz : z ∈ C.chart.source) (_hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          ContDiffAt ℝ ∞ e z) ∧
        (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
            (v : Model 4),
          e z v = S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
            (ASDGeometry.normalChartVector G C z hz hn v)) := by
  intro K disk nu omega S G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS s C
  let e := b2898_nativeEtaCoefficient S.cutoff (S.metricData.normalConnections s)
  refine ⟨e, ?_, ?_⟩
  · intro z hz hn
    exact b2898_nativeEtaCoefficient_smoothAt _ _ hS.angular.2.1 (hS.metric.2.1.2.1 s) z hn
  · intro z hz hn v
    exact (b2898_nativeEtaCoefficient_apply _ _ z v).trans
      (hS.angular.2.2.2.2.2 s z hz hn v).symm

-- B2898 B03 algebra portion, preformal pending checked native context.
-- Same actual ωη is fed to e; ambient hH is proved by B02 + same-chart comparison.
open scoped _root_.Topology
open ContinuousLinearMap
open private complexCartanCoefficient derivative_of_evaluated_linear_coefficient
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

private theorem original_relative_cartan_commutators
    {R : Type*} [Ring R] [Module ℝ R]
    (hLS : ∀ (r : ℝ) (b c : R), (r • b) * c = r • (b*c))
    (hRS : ∀ (r : ℝ) (b c : R), b * (r • c) = r • (b*c))
    (b c h : R) (s t : ℝ) :
    (b - s • h) * (c - t • h) - (c - t • h) * (b - s • h) =
      (b*c - c*b) + t • (h*b-b*h) - s • (h*c-c*h) := by
  simp only [sub_mul, mul_sub, hLS, hRS, smul_smul, smul_sub]
  rw [mul_comm s t]
  abel

private theorem original_relative_cartan_for_a_parallel_actual_endomorphism
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A B : P → P →L[ℝ] (SU2Model →L[ℂ] SU2Model))
    (e : P → P →L[ℝ] ℝ) (H : P → SU2Model →L[ℂ] SU2Model)
    (x v w : P)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (he : DifferentiableAt ℝ e x) (hH : DifferentiableAt ℝ H x)
    (hg : ∀ᶠ z in 𝓝 x, ∀ u, A z u = B z u - e z u • H z)
    (hp : ∀ u, fderiv ℝ H x u = H x * B x u - B x u * H x) :
    complexCartanCoefficient A x v w - complexCartanCoefficient B x v w =
      -(((fderiv ℝ e x v) w - (fderiv ℝ e x w) v)) • H x := by
  let F := SU2Model →L[ℂ] SU2Model
  have hd (u t : P) :
      (fderiv ℝ A x u) t = (fderiv ℝ B x u) t -
        (e x t • (H x * B x u - B x u * H x) + ((fderiv ℝ e x u) t) • H x) := by
    have hg0 : (fun z => A z t) =ᶠ[𝓝 x] (fun z => B z t - e z t • H z) := by
      filter_upwards [hg] with z hz
      exact hz t
    have hb := hB.clm_apply (differentiableAt_const t)
    have hEt := he.clm_apply (differentiableAt_const t)
    have hd0 := congrArg (fun L : P →L[ℝ] F => L u) (hg0.fderiv_eq (𝕜 := ℝ))
    have hD : fderiv ℝ (fun z => B z t - e z t • H z) x =
        fderiv ℝ (fun z => B z t) x -
          (e x t • fderiv ℝ H x + (fderiv ℝ (fun z => e z t) x).smulRight (H x)) :=
      (hb.hasFDerivAt.sub (hEt.hasFDerivAt.smul hH.hasFDerivAt)).fderiv
    rw [hD] at hd0
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] at hd0
    have haEval := derivative_of_evaluated_linear_coefficient (ContinuousLinearMap.id ℝ F)
      A x u t hA
    have hbEval := derivative_of_evaluated_linear_coefficient (ContinuousLinearMap.id ℝ F)
      B x u t hB
    have heEval := derivative_of_evaluated_linear_coefficient (ContinuousLinearMap.id ℝ ℝ)
      e x u t he
    simp only [ContinuousLinearMap.id_apply] at haEval hbEval heEval
    rw [haEval, hbEval] at hd0
    change (fderiv ℝ A x u) t = (fderiv ℝ B x u) t -
      (e x t • fderiv ℝ H x u + (fderiv ℝ (fun z => e z t) x u) • H x) at hd0
    rw [heEval, hp] at hd0
    exact hd0
  have hV := hg.self_of_nhds v
  have hW := hg.self_of_nhds w
  have hLS (r : ℝ) (b c : F) : (r • b) * c = r • (b*c) := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have hRS (r : ℝ) (b c : F) : b * (r • c) = r • (b*c) := by
    apply ContinuousLinearMap.ext
    intro y
    change b (r • c y) = r • b (c y)
    exact (b.restrictScalars ℝ).map_smul r (c y)
  have hcomm : A x v * A x w - A x w * A x v =
      (B x v * B x w - B x w * B x v) +
      e x w • (H x * B x v - B x v * H x) - e x v • (H x * B x w - B x w * H x) := by
    rw [hV,hW]
    exact original_relative_cartan_commutators hLS hRS (B x v) (B x w) (H x) (e x v) (e x w)
  unfold complexCartanCoefficient
  simp only [add_sub_assoc]
  rw [hd v w, hd w v, hcomm]
  have hneg : -((fderiv ℝ e x v) w - (fderiv ℝ e x w) v : ℝ) =
      (fderiv ℝ e x w) v - (fderiv ℝ e x v) w := by ring
  have hscalar : -((fderiv ℝ e x v) w - (fderiv ℝ e x w) v) • H x =
      (fderiv ℝ e x w) v • H x - (fderiv ℝ e x v) w • H x :=
    (congrArg (fun r : ℝ => r • H x) hneg).trans (show
      (((fderiv ℝ e x w) v - (fderiv ℝ e x v) w : ℝ) • H x) =
        (fderiv ℝ e x w) v • H x - (fderiv ℝ e x v) w • H x from by
      apply ContinuousLinearMap.ext
      intro y
      change (((fderiv ℝ e x w) v - (fderiv ℝ e x v) w : ℝ) • H x y) =
        (fderiv ℝ e x w) v • H x y - (fderiv ℝ e x v) w • H x y
      simp only [sub_eq_add_neg,add_smul,neg_smul])
  rw [hscalar]
  abel

-- B2898 actual ordered charts, preformal; combine existing original objects only.
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

private theorem b2898_adapted_chart_tangent_has_its_actual_inverse
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (x : Model 4) (hx : x ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let I := 𝓘(ℝ, Model 4)
  let L := mfderiv I (𝓡 4) C.chart x
  let M := mfderiv (𝓡 4) I C.chart.symm (C.chart x)
  have hy := C.chart.map_source hx
  have hf := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hg := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have heL : (C.chart.symm ∘ C.chart : Model 4 → Model 4) =ᶠ[𝓝 x] id := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with r hr
    exact C.chart.left_inv hr
  have heR : (C.chart ∘ C.chart.symm : Completion.Ambient disk → Completion.Ambient disk)
      =ᶠ[𝓝 (C.chart x)] id := by
    filter_upwards [C.chart.open_target.mem_nhds hy] with r hr
    exact C.chart.right_inv hr
  have hLeft : M.comp L = ContinuousLinearMap.id ℝ (Model 4) := by
    change (mfderiv (𝓡 4) I C.chart.symm (C.chart x)).comp
      (mfderiv I (𝓡 4) C.chart x) = ContinuousLinearMap.id ℝ (Model 4)
    rw [← mfderiv_comp x hg hf,heL.mfderiv_eq (I := I) (I' := I)]
    apply ContinuousLinearMap.ext
    intro v
    simp [tangentSpaceCast] <;> rfl
  have hEq : C.chart.symm (C.chart x) = x := C.chart.left_inv hx
  have hRight : L.comp M = ContinuousLinearMap.id ℝ (Model 4) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (x := C.chart x) (y := x) hf hg hEq v
    rw [heR.mfderiv_eq, mfderiv_id] at h
    change v = (L.comp M) v at h
    exact h.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse hRight hLeft

private theorem b2898_same_native_chart_and_actual_ordered_tangent
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (C : ASDGeometry.AdaptedNormalChart G) (a : ASDGeometry.Complement G)
    (W : Set (Completion.Ambient disk)) (hW : IsOpen W) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ (U : Set (Model 4)) (φ : Model 4 → ASDGeometry.Complement G),
      U = (C.chart.source ∩ {x | ¬ (x 2 = 0 ∧ x 3 = 0)}) ∩ C.chart ⁻¹' W ∧
      IsOpen U ∧ ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U ∧
      (∀ x ∈ U, (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ x).IsInvertible) ∧
      (∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        C.chart x ∈ W →
        φ x = ASDGeometry.normalChartPoint G C x hx hn ∧
        ∀ u : Model 4, mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
            ASDGeometry.normalChartVector G C x hx hn u) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  let I := 𝓘(ℝ, Model 4)
  let V := C.chart.source ∩ {x : Model 4 | ¬ (x 2 = 0 ∧ x 3 = 0)}
  let U := V ∩ C.chart ⁻¹' W
  let Pc := ASDGeometry.Complement G
  have h2 : Continuous (fun x : Model 4 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  have h3 : Continuous (fun x : Model 4 => x 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  have hAxis : IsClosed {x : Model 4 | x 2 = 0 ∧ x 3 = 0} :=
    (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)
  have hV : IsOpen V := C.chart.open_source.inter hAxis.isOpen_compl
  have hCc : ContinuousOn C.chart V := C.chart.continuousOn.mono inter_subset_left
  have hU : IsOpen U := hCc.isOpen_inter_preimage hV hW
  let φ : Model 4 → Pc := fun x =>
    if hx : x ∈ U then ASDGeometry.normalChartPoint G C x hx.1.1 hx.1.2 else a
  let inc : Pc → Completion.Ambient disk := Subtype.val
  have hAt (x : Model 4) (hx : x ∈ U) : φ x = ASDGeometry.normalChartPoint G C x hx.1.1 hx.1.2 := by
    simp only [φ,dif_pos hx]
  have hgerm (x : Model 4) (hx : x ∈ U) : (inc ∘ φ) =ᶠ[𝓝 x] C.chart := by
    filter_upwards [hU.mem_nhds hx] with r hr
    change inc (φ r) = C.chart r
    rw [hAt r hr]
    rfl
  have hφ (x : Model 4) (hx : x ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ x := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen φ x).mp
    exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx.1.1)).congr_of_eventuallyEq
      (hgerm x hx)
  have hD (x : Model 4) (hx : x ∈ U) :
      mfderiv I (𝓡 4) φ x = mfderiv I (𝓡 4) C.chart x := by
    have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc (φ x) :=
      (contMDiff_subtype_val (U := G.complementOpen) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hinc ((hφ x hx).mdifferentiableAt (by simp))
    change mfderiv I (𝓡 4) (inc ∘ φ) x = (mfderiv (𝓡 4) (𝓡 4) inc (φ x)).comp
      (mfderiv I (𝓡 4) φ x) at h
    rw [(hgerm x hx).mfderiv_eq,
      show mfderiv (𝓡 4) (𝓡 4) inc (φ x) = ContinuousLinearMap.id ℝ (Model 4)
        from original_complement_inclusion_derivative_is_identity G (φ x)] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    simp [tangentSpaceCast] at hv
    change ((mfderiv I (𝓡 4) C.chart x) v : Model 4) =
      ((mfderiv I (𝓡 4) φ x) v : Model 4) at hv
    exact hv.symm
  refine ⟨U,φ,rfl,hU,fun x hx => (hφ x hx).contMDiffWithinAt,?_,?_⟩
  · intro x hx
    rw [hD x hx]
    exact b2898_adapted_chart_tangent_has_its_actual_inverse C x hx.1.1
  · intro x hx hn hw
    have hU' : x ∈ U := ⟨⟨hx,hn⟩,hw⟩
    refine ⟨hAt x hU', ?_⟩
    intro v
    rw [hD x hU', ASDGeometry.normalChartVector,
      original_complement_inclusion_inverse_is_identity] <;> rfl


section B2898ActualFrameResidue
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{uB2898C} disk nu omega)
open KnotHolonomy.ProofExecution20261113

-- Same actual bundle and same single frame, not an artificial independent conjugacy.
private theorem original_native_frame_reads_its_actual_residue_endomorphism :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (a q : ASDGeometry.Complement G) (hr : q.val ∈ S.normalReduction.neighborhood)
      (v : E.AmbientFiber q.val),
      let W := HermitianLocalUnitaryFrame.localUnitaryFrame E a.val q.val
      let P := W.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.normalReduction.projection ⟨q.val,hr⟩).comp
          W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      let H := Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
      W (ASDReference.residueAction E S.normalReduction ⟨q.val,hr⟩ v) = H (W v) := by
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro a q hr v W P H
  have hv : ((S.normalReduction.projection ⟨q.val,hr⟩).comp
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap) (W v) =
      S.normalReduction.projection ⟨q.val,hr⟩ v := by
    change S.normalReduction.projection ⟨q.val,hr⟩ (W.symm (W v)) =
      S.normalReduction.projection ⟨q.val,hr⟩ v
    rw [W.symm_apply_apply]
  unfold ASDReference.residueAction
  simp only [map_smul,map_sub,H,P,smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.symm_apply_apply] <;> rw [hv]

end B2898ActualFrameResidue

open KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
section B2898ActualSameAmbientCoefficient
universe uB2898C0
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{uB2898C0} disk nu omega)
-- B2898 C0 field formula, preformal insertion into original module.
-- Ambient/native instance lets copied from validated B01F.
-- The restriction lemma is proved from actual pullback in the earlier draft;
-- new physical H-frame lemma is from B03AB, same π (not another projection).
open private actualFrame frameSet frameSet_open originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient referenceFrameRealCoefficient
  reference_native_connection_in_frame coordinateConnection frameRead
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

private theorem b2898_original_ambient_section_restriction_smooth :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
    letI := originalFiberSmooth E
    ∀ (q : ASDGeometry.Complement G) (σ : (p : Completion.Ambient disk) → E.AmbientFiber p),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q.val →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : ASDGeometry.Complement G => (⟨p, σ p.val⟩ : TotalSpace SU2Model E.Fiber)) q := by
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro q σ hs
  let ea := trivializationAt SU2Model E.AmbientFiber q.val
  let en := trivializationAt SU2Model E.Fiber q
  let ca : Completion.Ambient disk → SU2Model := fun p =>
    (ea (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  have ha : q.val ∈ ea.baseSet := mem_baseSet_trivializationAt _ _ q.val
  have hn : q ∈ en.baseSet := mem_baseSet_trivializationAt _ _ q
  have hca : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ ca (inc q) :=
    (ea.contMDiffAt_section_iff (IB := 𝓡 4) ha).mp hs
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc q :=
    (contMDiff_subtype_val (U := G.complementOpen) (n := ∞)).contMDiffAt
  have hcomp := hca.comp q hi
  apply (en.contMDiffAt_section_iff (IB := 𝓡 4) hn).mpr
  exact hcomp

private theorem b2898_same_original_ambient_reference_has_actual_chart_coefficient
    (hS : S.GeometryConditions) :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G)
      (z : Model 4) (hF : φ z ∈ frameSet E a)
      (hφ : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) φ z)
      (hi : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).IsInvertible),
      let q := φ z
      let dφ := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
      ∀ (hR : q.val ∈ S.normalReduction.neighborhood)
        (ηz : Model 4 →L[ℝ] ℝ)
        (_hη : ∀ u : Model 4, S.angularForm q (dφ u) = ηz u)
        (σ : (p : Completion.Ambient disk) → E.AmbientFiber p)
        (_hσ : ASDReference.SmoothAmbientSection E σ)
        (u : Model 4),
        let W := localUnitaryFrame E a.val q.val
        let P := W.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨q.val,hR⟩).comp
            W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        let H := Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
        let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
        let sRead : Model 4 → SU2Model := fun x => actualFrame E a (φ x) (σ (φ x).val)
        W (S.ambientReference σ q.val
          ((mfderiv (𝓡 4) (𝓡 4) inc q) (dφ u))) =
          fderiv ℝ sRead z u +
          ((referenceFrameCoefficient E S.reference a φ z u) +
            ((omega * ηz u) • H)) (W (σ q.val)) := by
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro a φ z hF hφ hi q dφ hR ηz hη σ hσ u W P H inc sRead
  let X : ASDConfiguration.VectorField (G := G) := fun _ => dφ u
  let s : ASDAdjoint.OriginalSection E := fun p => σ p.val
  have hσA : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) := hσ
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) := by
    intro p hp
    exact (b2898_original_ambient_section_restriction_smooth S p σ hσA.contMDiffAt).contMDiffWithinAt
  have hA := reference_native_connection_in_frame E S.reference a φ z hF hφ hi X s hs
  have hXu : (_root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ X) z = u := by
    change dφ.inverse (dφ u) = u
    exact hi.inverse_apply_eq.mpr rfl
  unfold coordinateConnection at hA
  rw [hXu] at hA
  change W (S.reference.val.val s q (dφ u)) =
    fderiv ℝ sRead z u + referenceFrameCoefficient E S.reference a φ z u (W (σ q.val)) at hA
  have hNor := hS.normalReference σ hσ q (dφ u)
  rw [dif_pos hR, hη u] at hNor
  let T := W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hNorW := congrArg T hNor
  simp only [map_sub,map_smul] at hNorW
  have hH := original_native_frame_reads_its_actual_residue_endomorphism S a q hR (σ q.val)
  change W (ASDReference.residueAction E S.normalReduction ⟨q.val,hR⟩ (σ q.val)) =
    H (W (σ q.val)) at hH
  change W (S.reference.val.val s q (dφ u)) =
    W (S.ambientReference σ q.val ((mfderiv (𝓡 4) (𝓡 4) inc q) (dφ u))) -
      ((omega * ηz u) • W (ASDReference.residueAction E S.normalReduction ⟨q.val,hR⟩ (σ q.val)))
    at hNorW
  rw [hH] at hNorW
  calc
    _ = (W (S.ambientReference σ q.val
        ((mfderiv (𝓡 4) (𝓡 4) inc q) (dφ u))) - (omega * ηz u) • H (W (σ q.val))) +
        (omega * ηz u) • H (W (σ q.val)) := (sub_add_cancel _ _).symm
    _ = W (S.reference.val.val s q (dφ u)) + (omega * ηz u) • H (W (σ q.val)) := by
      rw [← hNorW]
    _ = _ := by rw [hA]; simp only [add_apply,smul_apply] <;> abel

end B2898ActualSameAmbientCoefficient

universe ub2898
section B2898ActualAmbientReductionGerm
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{ub2898} d ν omega)

private theorem same_original_ambient_projected_section_smooth_on_actual_neighborhood :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    ∀ (σ : ∀ q : Completion.Ambient d, E.AmbientFiber q),
      ASDReference.SmoothAmbientSection E σ →
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, ASDReference.projectedSection E S.normalReduction σ p⟩ :
          TotalSpace SU2Model E.AmbientFiber)) S.normalReduction.neighborhood := by
  intro G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realNormedFiber
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro σ hσ q hq
  let R := S.normalReduction
  let N := R.neighborhood
  let inc : C(N, Completion.Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  let U := ((inc : N → Completion.Ambient d) *ᵖ E.AmbientFiber)
  letI : FiberBundle SU2Model U := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI : VectorBundle ℝ SU2Model U := VectorBundle.pullback ℝ (F := SU2Model) (E := E.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := N) (HB := Model 4) (F := SU2Model) (E := U)
  let f : ContMDiffMap (𝓡 4) (𝓡 4) N (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model U (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  let r : N := ⟨q,hq⟩
  let sn : ∀ x : N, U x := fun x => σ x.val
  let psn : ∀ x : N, U x := fun x => R.projection x (sn x)
  let e := trivializationAt SU2Model E.AmbientFiber q
  let ep := trivializationAt SU2Model U r
  have hE : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  have hEp : r ∈ ep.baseSet := mem_baseSet_trivializationAt _ _ r
  have hsAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q :=
    (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) from hσ).contMDiffAt
  have hsread := (e.contMDiffAt_section_iff (IB := 𝓡 4) hE).mp hsAt
  have hsn : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, sn x⟩ : TotalSpace SU2Model U)) r := by
    apply (ep.contMDiffAt_section_iff (IB := 𝓡 4) hEp).mpr
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun x : N => (e (⟨x.val, σ x.val⟩ : TotalSpace SU2Model E.AmbientFiber)).2) r
    let incF : N → Completion.Ambient d := Subtype.val
    let readF : Completion.Ambient d → SU2Model := fun x =>
      (e (⟨x, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    have hinc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ incF r :=
      (contMDiff_subtype_val (I := 𝓡 4) (U := N) (n := ∞)).contMDiffAt
    have hreadF : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ readF (incF r) := hsread
    have hcomp := hreadF.comp r hinc
    exact hcomp
  have hpsn : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, psn x⟩ : TotalSpace SU2Model U)) r :=
    R.smooth.contMDiffAt.comp r hsn
  have hpread := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hEp).mp hpsn
  apply ContMDiffAt.contMDiffWithinAt
  apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hE).mpr
  apply (contMDiffAt_subtype_iff (U := N) (x := r)).mp
  apply hpread.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => by
    change (e (⟨x.val, ASDReference.projectedSection E R σ x.val⟩ :
      TotalSpace SU2Model E.AmbientFiber)).2 =
      (e (⟨x.val, R.projection x (σ x.val)⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    rw [ASDReference.projectedSection, dite_eq_left x.property]


end B2898ActualAmbientReductionGerm

open KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
open private actualFrame frameSet
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private globalize_section_germ referenceFrameCoefficient
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

universe uB2898C03

private theorem b2898_same_original_ambient_reference_reads_each_local_smooth_section :
∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{uB2898C03} disk nu omega) (_hS : S.GeometryConditions),
  let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G)
      (z : Model 4) (hF : φ z ∈ frameSet E a)
      (hφ : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) φ z)
      (hi : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).IsInvertible),
      let q := φ z
      let dφ := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
      ∀ (hR : q.val ∈ S.normalReduction.neighborhood)
        (ηz : Model 4 →L[ℝ] ℝ)
        (_hη : ∀ u : Model 4, S.angularForm q (dφ u) = ηz u)
        (Uσ : Set (Completion.Ambient disk)) (hUσ : IsOpen Uσ) (hqσ : q.val ∈ Uσ)
        (σ : (p : Completion.Ambient disk) → E.AmbientFiber p)
        (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) Uσ)
        (u : Model 4),
        let W := localUnitaryFrame E a.val q.val
        let P := W.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨q.val,hR⟩).comp
            W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        let H := Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
        let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
        let sRead : Model 4 → SU2Model := fun x => actualFrame E a (φ x) (σ (φ x).val)
        W (S.ambientReference σ q.val
          ((mfderiv (𝓡 4) (𝓡 4) inc q) (dφ u))) =
          fderiv ℝ sRead z u +
          ((referenceFrameCoefficient E S.reference a φ z u) +
            ((omega * ηz u) • H)) (W (σ q.val)) := by
  intro K disk nu omega S hS G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := G.ambientT2
  intro a φ z hF hφ hi q dφ hR ηz hη Uσ hUσ hqσ σ hσ u W P H inc sRead
  obtain ⟨τ,hτRaw,hg⟩ := globalize_section_germ (F := SU2Model) (E := E.AmbientFiber)
    Uσ hUσ σ hσ q.val hqσ
  have hτ : ASDReference.SmoothAmbientSection E τ := hτRaw
  have hσq := (hσ q.val hqσ).contMDiffAt (hUσ.mem_nhds hqσ)
  have hLoc := S.ambientReference.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hτRaw.contMDiffAt.mdifferentiableAt (by simp)) (hσq.mdifferentiableAt (by simp)) (Filter.univ_mem) hg
  have hContinuous : ContinuousAt (fun t : Model 4 => (φ t).val) z :=
    continuous_subtype_val.continuousAt.comp hφ.continuousAt
  let tRead : Model 4 → SU2Model := fun t => actualFrame E a (φ t) (τ (φ t).val)
  have hread : tRead =ᶠ[𝓝 z] sRead := by
    filter_upwards [hContinuous.tendsto.eventually hg] with t ht
    change actualFrame E a (φ t) (τ (φ t).val) =
      actualFrame E a (φ t) (σ (φ t).val)
    rw [ht]
  have hτσ : τ q.val = σ q.val := hg.self_of_nhds
  have he := b2898_same_original_ambient_reference_has_actual_chart_coefficient
    S hS a φ z hF hφ hi hR ηz hη τ hτ u
  change W (S.ambientReference τ q.val ((mfderiv (𝓡 4) (𝓡 4) inc q) (dφ u))) =
    fderiv ℝ tRead z u +
      (referenceFrameCoefficient E S.reference a φ z u + ((omega * ηz u) • H))
        (W (τ q.val)) at he
  rw [hLoc,hread.fderiv_eq,hτσ] at he
  exact he


private theorem b2898_actual_ambient_connection_reads_smooth_germs_on_open :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{uB2898C03} disk nu omega),
      let G := S.completion; let E := S.bundle
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      S.GeometryConditions →
      ∀ (U : Set (Completion.Ambient disk)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := SU2Model) ∞ S.ambientReference.toFun U := by
  intro K disk nu omega S G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := G.ambientT2
  intro hS U hU
  let D := S.ambientReference
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := hS.ambient_smooth
  letI := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun x : Completion.Ambient disk => TangentSpace (𝓡 4) x →L[ℝ] S.bundle.AmbientFiber x)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4)) SU2Model S.bundle.AmbientFiber
  change ContMDiffCovariantDerivativeOn (F := SU2Model) ∞ D.toFun U
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : Completion.Ambient disk, E.AmbientFiber x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.AmbientFiber))) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.AmbientFiber))) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ Function.support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.AmbientFiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.AmbientFiber))) Set.univ := by
    simpa using hτ.contMDiffOn
  have hDτ := hD.contMDiff.contMDiff hτon
  have hDτq := (hDτ q (Set.mem_univ q)).contMDiffAt (Filter.univ_mem)
  obtain ⟨V, hVsub, hVo, hqV⟩ := mem_nhds_iff.mp χ.eventuallyEq_one
  have hVe : ∀ y ∈ V, χ y = 1 := by
    intro y hy
    exact hVsub hy
  have hVU : V ⊆ U := by
    intro y hy
    apply hχU
    apply subset_closure
    simp [Function.mem_support, hVe y hy]
  have heq : ∀ᶠ y in 𝓝 q, D σ y = D τ y := by
    filter_upwards [hVo.mem_nhds hqV] with y hy
    apply D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hσ y (hVU hy)).contMDiffAt (hU.mem_nhds (hVU hy))).mdifferentiableAt (by simp))
      (hτ.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem
    filter_upwards [hVo.mem_nhds hy] with z hz
    simp [τ, hVe z hz]
  apply ContMDiffAt.contMDiffWithinAt
  apply hDτq.congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  simp only [hy]


private theorem b2898_same_actual_ambient_frame_reads_each_smooth_section_at :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{uB2898C03} disk nu omega),
      let G := S.completion; let E := S.bundle
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      ∀ (a : ASDGeometry.Complement G)
        (σ : (p : Completion.Ambient disk) → E.AmbientFiber p)
        (q : Completion.Ambient disk),
        q ∈ frameDomain E a.val →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q →
        ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun p => localUnitaryFrame E a.val p (σ p)) q := by
  intro K disk nu omega S G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro a σ q hq hs
  let v : TotalSpace SU2Model E.AmbientFiber := ⟨q, σ q⟩
  let D := (Bundle.TotalSpace.proj :
    TotalSpace SU2Model E.AmbientFiber → Completion.Ambient disk) ⁻¹' frameDomain E a.val
  have hFrame := localUnitaryFrame_spec E a.val
  have hD : IsOpen D := hFrame.1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hv : v ∈ D := hq
  have hvw := (hFrame.2.2.1 v hv).contMDiffAt (hD.mem_nhds hv)
  exact (hvw.comp q hs).snd


private theorem b2898_same_actual_local_R_residue_section_smooth :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{uB2898C03} disk nu omega),
      let G := S.completion; let E := S.bundle; let R := S.normalReduction
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      ∀ (σ : (p : Completion.Ambient disk) → E.AmbientFiber p),
        ASDReference.SmoothAmbientSection E σ →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, Complex.I •
            ((2 : ℂ) • ASDReference.projectedSection E R σ p - σ p)⟩ :
            TotalSpace SU2Model E.AmbientFiber)) R.neighborhood := by
  intro K disk nu omega S G E R
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro σ hσ p hp
  let σP := ASDReference.projectedSection E R σ
  let ρ (q : Completion.Ambient disk) : E.AmbientFiber q :=
    Complex.I • ((2 : ℂ) • σP q - σ q)
  let e := trivializationAt SU2Model E.AmbientFiber p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p
  have hσAll : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)) := hσ
  have hproj := same_original_ambient_projected_section_smooth_on_actual_neighborhood S σ hσ
  have hProjAt := (hproj p hp).contMDiffAt (R.neighborhood.isOpen.mem_nhds hp)
  have hσCoord := (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mp hσAll.contMDiffAt
  have hPCoord := (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mp hProjAt
  let f (c : ℂ) : SU2Model →L[ℝ] SU2Model :=
    (c • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ
  have hf (c : ℂ) : ContMDiff 𝓘(ℝ,SU2Model) 𝓘(ℝ,SU2Model) ∞ (f c) :=
    (f c).contDiff.contMDiff
  have hPCoord2 := (hf 2).contMDiffAt.comp p hPCoord
  have hRead := (hf Complex.I).contMDiffAt.comp p (hPCoord2.sub hσCoord)
  apply ContMDiffAt.contMDiffWithinAt
  apply (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mpr
  apply hRead.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with q hq
  let L := e.continuousLinearMapAt ℂ q
  have hL (x : E.AmbientFiber q) :
      L x = (e (⟨q,x⟩ : TotalSpace SU2Model E.AmbientFiber)).2 :=
    e.continuousLinearMapAt_apply_of_mem ℂ hq x
  change (e (⟨q,ρ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2 =
    Complex.I • ((2 : ℂ) • (e (⟨q, σP q⟩ : TotalSpace SU2Model E.AmbientFiber)).2 -
      (e (⟨q,σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2)
  rw [← hL,← hL,← hL]
  simp only [ρ,map_smul,map_sub]


open KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
open private globalize_section_germ
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private operatorFromColumns operatorFromColumns_basis
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
section B2898SameActualParallelEnd
universe uB2898C02
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{uB2898C02} disk ν omega)

private def b2898_actual_projection_in_original_fixed_frame :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDGeometry.Complement G → Completion.Ambient disk → ASDAdjoint.EndModel := by
  classical
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro a p
  let W := localUnitaryFrame E a.val p
  exact if hr : p ∈ S.normalReduction.neighborhood then
    W.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((S.normalReduction.projection ⟨p,hr⟩).comp
        W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    else 0

private theorem b2898_actual_projector_is_smooth_in_same_fixed_frame_on_R :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (a : ASDGeometry.Complement G) (q : Completion.Ambient disk),
      q ∈ frameDomain E a.val → q ∈ S.normalReduction.neighborhood →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
        (b2898_actual_projection_in_original_fixed_frame S a) q := by
  classical
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := G.ambientT2
  intro a q qFrame qR
  let R := S.normalReduction
  let Base := Completion.Ambient disk
  let F := SU2Model
  let W : (p : Base) → E.AmbientFiber p ≃ₗᵢ[ℂ] F := localUnitaryFrame E a.val
  let D := frameDomain E a.val
  let hFrameSpec := localUnitaryFrame_spec E a.val
  let hO : IsOpen D := hFrameSpec.1
  let P := b2898_actual_projection_in_original_fixed_frame S a
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hCols (i : Fin 2) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ (fun p => P p (b i)) q := by
    let c : (p : Base) → E.AmbientFiber p := fun p => (W p).symm (b i)
    have hc : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun p => (⟨p,c p⟩ : TotalSpace F E.AmbientFiber)) D := by
      apply hFrameSpec.2.2.2.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      intro p hp
      exact ⟨hp, mem_univ _⟩
    obtain ⟨τ,hτ,hg⟩ := globalize_section_germ (F := F) (E := E.AmbientFiber) D hO c hc q qFrame
    let pτ := ASDReference.projectedSection E R τ
    have hpOn := same_original_ambient_projected_section_smooth_on_actual_neighborhood S τ hτ
    have hp : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun p => (⟨p,pτ p⟩ : TotalSpace F E.AmbientFiber)) q :=
      (hpOn q qR).contMDiffAt (R.neighborhood.isOpen.mem_nhds qR)
    let V := (Bundle.TotalSpace.proj : TotalSpace F E.AmbientFiber → Base) ⁻¹' D
    have hV : IsOpen V := hO.preimage (FiberBundle.continuous_proj F E.AmbientFiber)
    have hvq : (⟨q,pτ q⟩ : TotalSpace F E.AmbientFiber) ∈ V := qFrame
    have hW := (hFrameSpec.2.2.1 _ hvq).contMDiffAt (hV.mem_nhds hvq)
    have hw := (hW.comp q hp).snd
    apply hw.congr_of_eventuallyEq
    filter_upwards [hg, R.neighborhood.isOpen.mem_nhds qR] with p hτp hr
    change P p (b i) = W p (pτ p)
    change τ p = (W p).symm (b i) at hτp
    have hrS : p ∈ S.normalReduction.neighborhood := hr
    have hpp : pτ p = (R.projection ⟨p,hr⟩) (τ p) := by
      change (if h : p ∈ R.neighborhood then (R.projection ⟨p,h⟩) (τ p) else 0) =
        (R.projection ⟨p,hr⟩) (τ p)
      exact dif_pos hr
    calc
      P p (b i) = W p ((R.projection ⟨p,hr⟩) ((W p).symm (b i))) := by
        simp only [P,b2898_actual_projection_in_original_fixed_frame,
          dite_eq_left hrS,ContinuousLinearMap.comp_apply] <;> rfl
      _ = W p ((R.projection ⟨p,hr⟩) (τ p)) := by rw [hτp]
      _ = W p (pτ p) := congrArg (W p) hpp.symm
  have hEq : P = fun p => operatorFromColumns (fun i => P p (b i)) := by
    funext p
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    exact (operatorFromColumns_basis (fun j => P p (b j)) i).symm
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞ P q
  rw [hEq]
  have hColVec : ContMDiffAt (𝓡 4) (𝓘(ℝ, Fin 2 → SU2Model)) ∞
      (fun p i => P p (b i)) q := contMDiffAt_pi_space.mpr hCols
  have hOp : ContMDiff (𝓘(ℝ, Fin 2 → SU2Model)) (𝓘(ℝ, ASDAdjoint.EndModel)) ∞
      operatorFromColumns := operatorFromColumns.contDiff.contMDiff
  exact hOp.contMDiffAt.comp q hColVec

private theorem b2898_actual_cartan_end_is_smooth_in_same_fixed_frame_on_R :
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ∀ (a : ASDGeometry.Complement G) (q : Completion.Ambient disk),
      q ∈ frameDomain E a.val → q ∈ S.normalReduction.neighborhood →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
        (fun p => Complex.I • ((2 : ℂ) • b2898_actual_projection_in_original_fixed_frame S a p -
          ContinuousLinearMap.id ℂ SU2Model)) q := by
  intro G E
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro a q hDQ hRQ
  have hp := b2898_actual_projector_is_smooth_in_same_fixed_frame_on_R S a q hDQ hRQ
  let L (scalar : ℂ) : ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.EndModel :=
    (scalar • ContinuousLinearMap.id ℂ ASDAdjoint.EndModel).restrictScalars ℝ
  have lc (scalar : ℂ) :
      ContMDiff (𝓘(ℝ, ASDAdjoint.EndModel)) (𝓘(ℝ, ASDAdjoint.EndModel)) ∞ (L scalar) :=
    (L scalar).contDiff.contMDiff
  have h2 := (lc 2).contMDiffAt.comp q hp
  have hi (x : Completion.Ambient disk) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
        (fun _ : Completion.Ambient disk => ContinuousLinearMap.id ℂ SU2Model) x :=
    contMDiffAt_const
  exact (lc Complex.I).contMDiffAt.comp q (h2.sub (hi q))

end B2898SameActualParallelEnd


section B2898ActualAmbientReductionGerm
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{ub2898} d ν omega)

open private globalize_section_germ
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

-- In same module, after original full-typed projection-germ lemma.
theorem same_original_ambient_connection_has_parallel_residue_action_on_actual_R :
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    S.GeometryConditions →
    ∀ (σ : ∀ p : Completion.Ambient d, E.AmbientFiber p),
      ASDReference.SmoothAmbientSection E σ →
      ∀ (p : R.neighborhood) (v : TangentSpace (𝓡 4) p.val),
        S.ambientReference (fun q =>
          Complex.I • ((2 : ℂ) • ASDReference.projectedSection E R σ q - σ q)) p.val v =
        ASDReference.residueAction E R p (S.ambientReference σ p.val v) := by
  intro G E R
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro hS σ hσ p v
  let cov := S.ambientReference
  let pσ := ASDReference.projectedSection E R σ
  let U := (R.neighborhood : Set (Completion.Ambient d))
  have hU : IsOpen U := R.neighborhood.isOpen
  have hsP := same_original_ambient_projected_section_smooth_on_actual_neighborhood S σ hσ
  obtain ⟨τ,hτ,hτGerm⟩ := globalize_section_germ (F := SU2Model) (E := E.AmbientFiber)
    U hU pσ hsP p.val p.property
  have hsPAt := (hsP p.val p.property).contMDiffAt (hU.mem_nhds p.property)
  have hPDer := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) (hsPAt.mdifferentiableAt (by simp))
    Filter.univ_mem hτGerm
  have hP : cov τ p.val v = R.projection p (cov σ p.val v) :=
    (congrArg (fun L => L v) hPDer).trans (hS.parallelReduction σ hσ p v)
  -- Doubling by addition avoids extra ring/coercion or complex derivative instances.
  let ξ : ∀ q : Completion.Ambient d, E.AmbientFiber q := (τ + τ) - σ
  have hσAll : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)) := hσ
  have hξAll : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, ξ q⟩ : TotalSpace SU2Model E.AmbientFiber)) :=
    (hτ.add_section hτ).sub_section hσAll
  have hI := hS.ambient_su2.1 (fun _ => Complex.I) ξ contMDiff_const
      (show ASDReference.SmoothAmbientSection E ξ from hξAll) p.val v
  have hAdd (u w : ∀ q : Completion.Ambient d, E.AmbientFiber q)
      (hu : ASDReference.SmoothAmbientSection E u)
      (hw : ASDReference.SmoothAmbientSection E w) :
      cov (u + w) p.val v = cov u p.val v + cov w p.val v := by
    unfold ASDReference.SmoothAmbientSection at hu hw
    have h := cov.isCovariantDerivativeOnUniv.add
      ((hu p.val).mdifferentiableAt (by simp))
      ((hw p.val).mdifferentiableAt (by simp))
      (mem_univ p.val)
    exact DFunLike.congr_fun h v
  have hPlus : ξ + σ = τ + τ := sub_add_cancel _ _
  have hξValue : cov ξ p.val v =
      (2 : ℂ) • R.projection p (cov σ p.val v) - cov σ p.val v := by
    apply eq_sub_of_add_eq
    rw [← hAdd ξ σ hξAll hσ, hPlus, hAdd τ τ hτ hτ, two_smul, hP]
  let ρ : ∀ q : Completion.Ambient d, E.AmbientFiber q := fun q =>
    Complex.I • ((2 : ℂ) • ASDReference.projectedSection E R σ q - σ q)
  let ξI : ∀ q : Completion.Ambient d, E.AmbientFiber q := fun q => Complex.I • ξ q
  have hρg : ∀ᶠ q in 𝓝 p.val, ρ q = ξI q := by
    filter_upwards [hτGerm] with q hq
    simp only [ρ, ξI, ξ, Pi.sub_apply, Pi.add_apply, hq, two_smul] <;> rfl
  have hIAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, ξI q⟩ : TotalSpace SU2Model E.AmbientFiber)) p.val := by
    let e := trivializationAt SU2Model E.AmbientFiber p.val
    have he := mem_baseSet_trivializationAt SU2Model E.AmbientFiber p.val
    apply (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mpr
    have hf := (e.contMDiffAt_section_iff (IB := 𝓡 4) he).mp hξAll.contMDiffAt
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun _ : Completion.Ambient d => Complex.I) p.val :=
      contMDiffAt_const
    have hz := (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := SU2Model)).contMDiff.contMDiffAt.comp
      p.val (hc.prodMk_space hf)
    apply hz.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with q hq
    exact (e.linear ℂ hq).2 Complex.I (ξ q)
  have hρAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, ρ q⟩ : TotalSpace SU2Model E.AmbientFiber)) p.val := by
    apply hIAt.congr_of_eventuallyEq
    filter_upwards [hρg] with q hq
    rw [hq]
  have hLoc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hρAt.mdifferentiableAt (by simp)) (hIAt.mdifferentiableAt (by simp))
    Filter.univ_mem hρg
  rw [mvfderiv_const] at hI
  have hI' : cov ξI p.val v = Complex.I • cov ξ p.val v := by
    simpa only [zero_apply, zero_smul, add_zero] using hI
  change cov ρ p.val v = _
  rw [hLoc, hI', hξValue] <;> rfl


end B2898ActualAmbientReductionGerm

open private fderiv_postcompose_linear reference_frame_coefficients_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

private theorem b2898_same_original_parallel_equation_from_all_frame_columns
    (H : Model 4 → ASDAdjoint.EndModel) (x u : Model 4) (A : ASDAdjoint.EndModel)
    (hH : DifferentiableAt ℝ H x)
    (hCol : ∀ i : Fin 2,
      let w := EuclideanSpace.basisFun (Fin 2) ℂ i
      fderiv ℝ (fun z => H z w) x u + A (H x w) = H x (A w)) :
    fderiv ℝ H x u = H x * A - A * H x := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro i
  let w := EuclideanSpace.basisFun (Fin 2) ℂ i
  let L : ASDAdjoint.EndModel →L[ℝ] SU2Model :=
    (ContinuousLinearMap.apply ℂ SU2Model w).restrictScalars ℝ
  have hh := fderiv_postcompose_linear L H x hH
  have heval : fderiv ℝ (fun z => H z w) x u = (fderiv ℝ H x u) w :=
    congrArg (fun T : Model 4 →L[ℝ] SU2Model => T u) hh
  have hc := hCol i
  change fderiv ℝ (fun z => H z w) x u + A (H x w) = H x (A w) at hc
  rw [heval] at hc
  change (fderiv ℝ H x u) w = H x (A w) - A (H x w)
  exact eq_sub_of_add_eq hc

universe uB2898C04
private theorem b2898_same_original_chart_has_the_actual_parallel_cartan_end :
∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uB2898C04} disk nu omega),
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (a : ASDGeometry.Complement G) (U : Set (Model 4))
      (φ : Model 4 → ASDGeometry.Complement G) (η : Model 4 → Model 4 →L[ℝ] ℝ),
      IsOpen U → ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E a) →
      MapsTo (fun t => (φ t).val) U (S.normalReduction.neighborhood : Set (Completion.Ambient disk)) →
      (∀ t ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t).IsInvertible) →
      ContDiffOn ℝ ∞ η U →
      (∀ t ∈ U, ∀ v : Model 4,
        η t v = S.angularForm (φ t) ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t) v)) →
      let P := fun t : Model 4 => b2898_actual_projection_in_original_fixed_frame S a (φ t).val
      let H := fun t => Complex.I • ((2 : ℂ) • P t - ContinuousLinearMap.id ℂ SU2Model)
      let e := fun t => omega • η t
      let A := referenceFrameCoefficient E S.reference a φ
      let B := fun t => A t + (e t).smulRight (H t)
      ContDiffOn ℝ ∞ H U ∧ ContDiffOn ℝ ∞ B U ∧
        (∀ z ∈ U, ∀ u, fderiv ℝ H z u = H z * B z u - B z u * H z) := by
  classical
  intro K disk nu omega S G E
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro hS a U φ η hU hφ hInto hRInto hInv hηSmooth hηActual P H eB A Γbar
  let I := 𝓘(ℝ, Model 4)
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  let ψ : Model 4 → Completion.Ambient disk := inc ∘ φ
  have hAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ t :=
    (hφ t ht).contMDiffAt (hU.mem_nhds ht)
  have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
    contMDiff_subtype_val (U := G.complementOpen) (n := ∞)
  have hψAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt I (𝓡 4) ∞ ψ t :=
    hInc.contMDiffAt.comp t (hAt t ht)
  let Jη (t : Model 4) := (eB t).smulRight (H t)
  have hH : ContDiffOn ℝ ∞ H U := by
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt]
    have hL :
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
          (fun p => Complex.I •
            ((2 : ℂ) • b2898_actual_projection_in_original_fixed_frame S a p -
              ContinuousLinearMap.id ℂ SU2Model)) (ψ t) :=
      b2898_actual_cartan_end_is_smooth_in_same_fixed_frame_on_R S a (ψ t)
        (hInto ht) (hRInto ht)
    exact hL.comp t (hψAt t ht)
  have hA : ContDiffOn ℝ ∞ A U :=
    reference_frame_coefficients_smooth E S.reference a φ U hU hφ hInto
  have he : ContDiffOn ℝ ∞ eB U := hηSmooth.const_smul omega
  have hCsmooth (t : Model 4) (ht : t ∈ U) : ContDiffAt ℝ ∞ (Jη) t := by
    letI : NormedAddCommGroup ASDAdjoint.EndModel :=
      inferInstanceAs (NormedAddCommGroup (SU2Model →L[ℂ] SU2Model))
    letI : NormedSpace ℝ ASDAdjoint.EndModel :=
      inferInstanceAs (NormedSpace ℝ (SU2Model →L[ℂ] SU2Model))
    letI : NormedAddCommGroup (Model 4 →L[ℝ] ASDAdjoint.EndModel) :=
      inferInstanceAs (NormedAddCommGroup (Model 4 →L[ℝ] (SU2Model →L[ℂ] SU2Model)))
    letI : NormedSpace ℝ (Model 4 →L[ℝ] ASDAdjoint.EndModel) :=
      inferInstanceAs (NormedSpace ℝ (Model 4 →L[ℝ] (SU2Model →L[ℂ] SU2Model)))
    let L := ContinuousLinearMap.smulRightL ℝ (Model 4) ASDAdjoint.EndModel
    have hL : ContDiffAt ℝ ∞ (fun x => L (eB x)) t :=
      L.contDiff.comp_contDiffAt _ ((he t ht).contDiffAt (hU.mem_nhds ht))
    have hHH := (hH t ht).contDiffAt (hU.mem_nhds ht)
    exact hL.clm_apply hHH
  have hB : ContDiffOn ℝ ∞ Γbar U :=
    hA.add (fun t ht => (hCsmooth t ht).contDiffWithinAt)
  -- Rewrite P t using the original R membership (same frame, no choice change):
  have hPActual (t : Model 4) (ht : t ∈ U) :
      P t =
        (localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨ψ t, hRInto ht⟩).comp
            (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hr : ψ t ∈ S.normalReduction.neighborhood := hRInto ht
    change (if r : ψ t ∈ S.normalReduction.neighborhood then
      (localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.normalReduction.projection ⟨ψ t,r⟩).comp
          (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      else 0) = _
    exact dif_pos hr

  have hHExact (t : Model 4) (ht : t ∈ U) :
      H t = Complex.I • ((2 : ℂ) •
        ((localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨ψ t,hRInto ht⟩).comp
            (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap))
          - ContinuousLinearMap.id ℂ SU2Model) := by
    change Complex.I • ((2 : ℂ) • P t - ContinuousLinearMap.id ℂ SU2Model) = _
    rw [hPActual t ht]

  -- Glue C01/C03 to the actual constructed Γbar. All hΓ fields below are local
  -- proof facts, not user-supplied replacements for the curved identity.
  let read (s : (p : Completion.Ambient disk) → E.AmbientFiber p) (t : Model 4) :=
    actualFrame E a (φ t) (s (ψ t))
  have hActualΓbar (t : Model 4) (ht : t ∈ U)
      (O : Set (Completion.Ambient disk)) (hO : IsOpen O) (htO : ψ t ∈ O)
      (σ : (p : Completion.Ambient disk) → E.AmbientFiber p)
      (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) O) (u : Model 4) :
      actualFrame E a (φ t)
        (S.ambientReference σ (ψ t)
          ((mfderiv (𝓡 4) (𝓡 4) inc (φ t)) ((mfderiv I (𝓡 4) φ t) u))) =
        fderiv ℝ (read σ) t u + Γbar t u (read σ t) := by
    let q := φ t
    let r : ψ t ∈ S.normalReduction.neighborhood := hRInto ht
    have h_η (v : Model 4) : S.angularForm q ((mfderiv I (𝓡 4) φ t) v) = η t v :=
      (hηActual t ht v).symm
    have hs := b2898_same_original_ambient_reference_reads_each_local_smooth_section S hS a φ t
      (hInto ht) ((hAt t ht).mdifferentiableAt (by simp)) (hInv t ht)
      r (η t) h_η O hO htO σ hσ u
    have hB_point :
        Γbar t u =
          referenceFrameCoefficient E S.reference a φ t u + ((omega * η t u) • H t) := by
      change (A t + Jη t) u = _
      simp only [ContinuousLinearMap.add_apply, Jη, ContinuousLinearMap.smulRight_apply,
        eB, ContinuousLinearMap.smul_apply, smul_eq_mul] <;> rfl
    rw [hB_point]
    -- Coercion actualFrame into same localUnitaryFrame is definition; hPActual is
    -- the true R branch at ψ t fixed in the exact cloned original P.
    rw [hHExact t ht]
    dsimp only [read,actualFrame,ψ,inc,Function.comp_apply,E] at hs ⊢
    first
    | with_unfolding_all exact hs
    | convert hs using 1 <;> with_unfolding_all rfl

  -- Exact actual same R/(same W) residue evaluation at any given point in U:
  have hHRead (t : Model 4) (ht : t ∈ U) (x : E.AmbientFiber (ψ t)) :
      actualFrame E a (φ t)
        (ASDReference.residueAction E S.normalReduction ⟨ψ t,hRInto ht⟩ x) =
        H t (actualFrame E a (φ t) x) := by
    have h := original_native_frame_reads_its_actual_residue_endomorphism S a (φ t) (hRInto ht) x
    dsimp only at h
    rw [hHExact t ht]
    dsimp only [actualFrame,ψ,inc,Function.comp_apply,E] at h ⊢
    first
    | with_unfolding_all exact h
    | convert h using 1 <;> with_unfolding_all rfl


  refine ⟨hH,hB,?_⟩
  intro z hz u
  apply b2898_same_original_parallel_equation_from_all_frame_columns
    H z u (Γbar z u) (((hH z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  intro i
  let w := EuclideanSpace.basisFun (Fin 2) ℂ i
  let q := φ z
  let D := frameDomain E a.val
  let c (p : Completion.Ambient disk) := (localUnitaryFrame E a.val p).symm w
  have hD := (localUnitaryFrame_spec E a.val).1
  have hqD : q.val ∈ D := hInto hz
  have hc : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,c p⟩ : TotalSpace SU2Model E.AmbientFiber)) D := by
    apply (localUnitaryFrame_spec E a.val).2.2.2.comp
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    intro p hp
    exact ⟨hp, mem_univ _⟩
  obtain ⟨σ,hσ,hcGerm⟩ := globalize_section_germ (F := SU2Model) (E := E.AmbientFiber)
    D hD c hc q.val hqD
  let R := S.normalReduction
  let ρ (p : Completion.Ambient disk) : E.AmbientFiber p :=
    Complex.I • ((2 : ℂ) • ASDReference.projectedSection E R σ p - σ p)
  have hC : read σ =ᶠ[𝓝 z] (fun _ => w) := by
    filter_upwards [(hψAt z hz).continuousAt.tendsto.eventually hcGerm] with t ht
    change (localUnitaryFrame E a.val (ψ t)) (σ (ψ t)) = w
    rw [ht]
    exact (localUnitaryFrame E a.val (ψ t)).apply_symm_apply w
  have hρOn := b2898_same_actual_local_R_residue_section_smooth S σ hσ
  have hCρ : read ρ =ᶠ[𝓝 z] (fun t => H t w) := by
    filter_upwards [hU.mem_nhds hz, hC] with t ht htC
    have hrt : ψ t ∈ S.normalReduction.neighborhood := hRInto ht
    have hPP : ASDReference.projectedSection E S.normalReduction σ (ψ t) =
        S.normalReduction.projection ⟨ψ t,hrt⟩ (σ (ψ t)) := by
      change (if hr : ψ t ∈ S.normalReduction.neighborhood then
        S.normalReduction.projection ⟨ψ t,hr⟩ (σ (ψ t)) else (0 : E.AmbientFiber (ψ t))) = _
      exact dif_pos hrt
    have hρVal : ρ (ψ t) =
        ASDReference.residueAction E S.normalReduction ⟨ψ t,hrt⟩ (σ (ψ t)) := by
      unfold ρ ASDReference.residueAction
      rw [hPP]
    change actualFrame E a (φ t) (ρ (ψ t)) = H t w
    rw [hρVal, hHRead t ht]
    change read σ t = w at htC
    rw [show actualFrame E a (φ t) (σ (ψ t)) = w from htC]

  let du := (mfderiv (𝓡 4) (𝓡 4) inc (φ z)) ((mfderiv I (𝓡 4) φ z) u)
  let r : ψ z ∈ S.normalReduction.neighborhood := hRInto hz
  have hRawP := same_original_ambient_connection_has_parallel_residue_action_on_actual_R
    S hS σ hσ ⟨ψ z,r⟩ du
  have hParW :
      actualFrame E a (φ z) (S.ambientReference ρ (ψ z) du) =
        H z (actualFrame E a (φ z) (S.ambientReference σ (ψ z) du)) := by
    rw [show S.ambientReference ρ (ψ z) du =
      ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩
        (S.ambientReference σ (ψ z) du) from hRawP]
    exact hHRead z hz _
  have hσW := hActualΓbar z hz Set.univ isOpen_univ (mem_univ _) σ hσ.contMDiffOn u
  have hρW := hActualΓbar z hz S.normalReduction.neighborhood
    S.normalReduction.neighborhood.isOpen r ρ hρOn u
  rw [hC.fderiv_eq, hC.self_of_nhds, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add] at hσW
  rw [hCρ.fderiv_eq, hCρ.self_of_nhds] at hρW
  change fderiv ℝ (fun t => H t w) z u + Γbar z u (H z w) = H z (Γbar z u w)
  rw [← hρW, ← hσW]
  exact hParW




open private coordinateConnection coordinateCurvature coordinate_cartan_of_germs
  complexCartanCoefficient restrict_complex_cartan_coefficient
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

private theorem b2898_same_actual_ambient_curvature_has_its_original_ordered_cartan :
∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uB2898C04} disk nu omega),
    let G := S.completion; let E := S.bundle
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∀ (a : ASDGeometry.Complement G) (U : Set (Model 4))
      (φ : Model 4 → ASDGeometry.Complement G) (η : Model 4 → Model 4 →L[ℝ] ℝ),
      IsOpen U → ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E a) →
      MapsTo (fun t => (φ t).val) U (S.normalReduction.neighborhood : Set (Completion.Ambient disk)) →
      (∀ t ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t).IsInvertible) →
      ContDiffOn ℝ ∞ η U →
      (∀ t ∈ U, ∀ v : Model 4,
        η t v = S.angularForm (φ t) ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t) v)) →
      let P := fun t : Model 4 => b2898_actual_projection_in_original_fixed_frame S a (φ t).val
      let H := fun t => Complex.I • ((2 : ℂ) • P t - ContinuousLinearMap.id ℂ SU2Model)
      let e := fun t => omega • η t
      let A := referenceFrameCoefficient E S.reference a φ
      let B := fun t => A t + (e t).smulRight (H t)
      ∀ (z : Model 4), z ∈ U → ∀ (u v : Model 4) (s₀ : E.AmbientFiber (φ z).val),
        let ψ : Model 4 → Completion.Ambient disk := fun z => (φ z).val
        let D := mfderiv 𝓘(ℝ,Model 4) (𝓡 4) ψ z
        let W := localUnitaryFrame E a.val (ψ z)
        W (ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
          (FiberBundle.extend (Model 4) (D u)) (FiberBundle.extend (Model 4) (D v))
          (FiberBundle.extend SU2Model s₀) (ψ z)) =
          complexCartanCoefficient B z u v (W s₀) := by
  classical
  letI : NormedAddCommGroup ASDAdjoint.EndModel :=
    inferInstanceAs (NormedAddCommGroup (SU2Model →L[ℂ] SU2Model))
  letI : NormedSpace ℝ ASDAdjoint.EndModel :=
    inferInstanceAs (NormedSpace ℝ (SU2Model →L[ℂ] SU2Model))
  letI : NormedAddCommGroup (Model 4 →L[ℝ] ASDAdjoint.EndModel) :=
    inferInstanceAs (NormedAddCommGroup (Model 4 →L[ℝ] (SU2Model →L[ℂ] SU2Model)))
  letI : NormedSpace ℝ (Model 4 →L[ℝ] ASDAdjoint.EndModel) :=
    inferInstanceAs (NormedSpace ℝ (Model 4 →L[ℝ] (SU2Model →L[ℂ] SU2Model)))
  intro K disk nu omega S G E
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro hS a U φ η hU hφ hInto hRInto hInv hηSmooth hηActual P H eB A Γbar
  intro z hz u v s₀ ψ D W
  let I := 𝓘(ℝ, Model 4)
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  let Jη (t : Model 4) := (eB t).smulRight (H t)
  have hAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ t :=
    (hφ t ht).contMDiffAt (hU.mem_nhds ht)
  have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
    contMDiff_subtype_val (U := G.complementOpen) (n := ∞)
  have hψAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt I (𝓡 4) ∞ ψ t :=
    hInc.contMDiffAt.comp t (hAt t ht)
  have hComp (t : Model 4) (ht : t ∈ U) :
      mfderiv I (𝓡 4) ψ t =
        (mfderiv (𝓡 4) (𝓡 4) inc (φ t)).comp (mfderiv I (𝓡 4) φ t) := by
    exact mfderiv_comp t
      (hInc.contMDiffAt.mdifferentiableAt (by simp)) ((hAt t ht).mdifferentiableAt (by simp))
  have hDψ (t : Model 4) (ht : t ∈ U) :
      mfderiv I (𝓡 4) ψ t = mfderiv I (𝓡 4) φ t := by
    apply ContinuousLinearMap.ext
    intro v
    let w : Model 4 := (mfderiv I (𝓡 4) φ t) v
    have hv : ((mfderiv I (𝓡 4) ψ t) v : Model 4) =
        (mfderiv (𝓡 4) (𝓡 4) inc (φ t)) w :=
      DFunLike.congr_fun (hComp t ht) v
    have hI₀ : mfderiv (𝓡 4) (𝓡 4) inc (φ t) = ContinuousLinearMap.id ℝ (Model 4) :=
      original_complement_inclusion_derivative_is_identity G (φ t)
    have hw : ((mfderiv (𝓡 4) (𝓡 4) inc (φ t)) w : Model 4) = w :=
      DFunLike.congr_fun hI₀ w
    exact hv.trans hw
  have hψInv (t : Model 4) (ht : t ∈ U) : (mfderiv I (𝓡 4) ψ t).IsInvertible := by
    rw [hDψ t ht]
    exact hInv t ht


  have hPActual (t : Model 4) (ht : t ∈ U) :
      P t =
        (localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨ψ t, hRInto ht⟩).comp
            (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hr : ψ t ∈ S.normalReduction.neighborhood := hRInto ht
    change (if r : ψ t ∈ S.normalReduction.neighborhood then
      (localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.normalReduction.projection ⟨ψ t,r⟩).comp
          (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      else 0) = _
    exact dif_pos hr


  -- Glue C01/C03 to the actual constructed Γbar. All hΓ fields below are local
  -- proof facts, not user-supplied replacements for the curved identity.
  let read (s : (p : Completion.Ambient disk) → E.AmbientFiber p) (t : Model 4) :=
    actualFrame E a (φ t) (s (ψ t))
  have hActualΓbar (t : Model 4) (ht : t ∈ U)
      (O : Set (Completion.Ambient disk)) (hO : IsOpen O) (htO : ψ t ∈ O)
      (σ : (p : Completion.Ambient disk) → E.AmbientFiber p)
      (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) O) (u : Model 4) :
      actualFrame E a (φ t)
        (S.ambientReference σ (ψ t)
          ((mfderiv (𝓡 4) (𝓡 4) inc (φ t)) ((mfderiv I (𝓡 4) φ t) u))) =
        fderiv ℝ (read σ) t u + Γbar t u (read σ t) := by
    let q := φ t
    let r : ψ t ∈ S.normalReduction.neighborhood := hRInto ht
    have h_η (v : Model 4) : S.angularForm q ((mfderiv I (𝓡 4) φ t) v) = η t v :=
      (hηActual t ht v).symm
    have hs := b2898_same_original_ambient_reference_reads_each_local_smooth_section S hS a φ t
      (hInto ht) ((hAt t ht).mdifferentiableAt (by simp)) (hInv t ht)
      r (η t) h_η O hO htO σ hσ u
    have hB_point :
        Γbar t u =
          referenceFrameCoefficient E S.reference a φ t u + ((omega * η t u) • H t) := by
      change (A t + Jη t) u = _
      simp only [ContinuousLinearMap.add_apply, Jη, ContinuousLinearMap.smulRight_apply,
        eB, ContinuousLinearMap.smul_apply, smul_eq_mul] <;> rfl
    have hH : H t = Complex.I • ((2 : ℂ) •
        ((localUnitaryFrame E a.val (ψ t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((S.normalReduction.projection ⟨ψ t,r⟩).comp
            (localUnitaryFrame E a.val (ψ t)).symm.toContinuousLinearEquiv.toContinuousLinearMap))
        - ContinuousLinearMap.id ℂ SU2Model) := by
      change Complex.I • ((2 : ℂ) • P t - ContinuousLinearMap.id ℂ SU2Model) = _
      rw [hPActual t ht]
    rw [hB_point,hH]
    dsimp only [read,actualFrame,ψ,inc]
    first
    | exact hs
    | with_unfolding_all exact hs
    | convert hs using 1 <;> with_unfolding_all rfl

  -- Before applying the C03B proved original Abar-on-open operator lemma at ambient
  -- point p, install the native Hom total-space dictionary (same original one):
  letI := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun x : Completion.Ambient disk => TangentSpace (𝓡 4) x →L[ℝ] S.bundle.AmbientFiber x)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4)) SU2Model S.bundle.AmbientFiber

  have hψOn : ContMDiffOn I (𝓡 4) ∞ ψ U :=
    fun t ht => (hψAt t ht).contMDiffWithinAt
  have hΓbar : ContDiffOn ℝ ∞ Γbar U := by
    have h := b2898_same_original_chart_has_the_actual_parallel_cartan_end S hS a U φ η
      hU hφ hInto hRInto hInv hηSmooth hηActual
    exact h.2.1

  -- uInv is the actual pullback vector of the ambient field V, not an independently chosen vector.
  have hEvalPullback (t : Model 4) (ht : t ∈ U)
      (V : ∀ p : Completion.Ambient disk, TangentSpace (𝓡 4) p) :
      (mfderiv (𝓡 4) (𝓡 4) inc (φ t))
        ((mfderiv I (𝓡 4) φ t) ((_root_.VectorField.mpullback I (𝓡 4) ψ V) t)) =
        V (ψ t) := by
    let Dψ := mfderiv I (𝓡 4) ψ t
    let c := V (ψ t)
    have hh := hComp t ht
    change ((mfderiv (𝓡 4) (𝓡 4) inc (φ t)).comp (mfderiv I (𝓡 4) φ t)) (Dψ.inverse c) = c
    rw [← hh]
    exact ((hψInv t ht).inverse_apply_eq.mp rfl).symm


  let ua := D u
  let va := D v
  let v0 := s₀
  let X := FiberBundle.extend (Model 4) ua
  let Y := FiberBundle.extend (Model 4) va
  let σ := FiberBundle.extend SU2Model v0
  obtain ⟨UX,hUX,hXS⟩ := FiberBundle.exists_contMDiffOn_extend
    (I := 𝓡 4) (k := ∞) (Model 4) ua
  obtain ⟨UY,hUY,hYS⟩ := FiberBundle.exists_contMDiffOn_extend
    (I := 𝓡 4) (k := ∞) (Model 4) va
  obtain ⟨US,hUS,hSS⟩ := FiberBundle.exists_contMDiffOn_extend
    (I := 𝓡 4) (k := ∞) SU2Model v0
  have hUD : (UX ∩ UY) ∩ US ∈ 𝓝 (ψ z) := inter_mem (inter_mem hUX hUY) hUS
  obtain ⟨U₀, hU₀sub, hU₀, hq₀⟩ := mem_nhds_iff.mp hUD
  have hXOn := hXS.mono (fun t ht => (hU₀sub ht).1.1)
  have hYOn := hYS.mono (fun t ht => (hU₀sub ht).1.2)
  have hσOn := hSS.mono (fun t ht => (hU₀sub ht).2)
  have hXAt := (hXOn _ hq₀).contMDiffAt (hU₀.mem_nhds hq₀)
  have hYAt := (hYOn _ hq₀).contMDiffAt (hU₀.mem_nhds hq₀)

  let B (t : Model 4) : Model 4 →L[ℝ] SU2Model →L[ℝ] SU2Model :=
    (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp (Γbar t)
  let sX : (p : Completion.Ambient disk) → E.AmbientFiber p :=
    fun p => S.ambientReference σ p (X p)
  let sY : (p : Completion.Ambient disk) → E.AmbientFiber p :=
    fun p => S.ambientReference σ p (Y p)
  let Z := _root_.VectorField.mlieBracket (𝓡 4) X Y
  let pb (V : ∀ p : Completion.Ambient disk, TangentSpace (𝓡 4) p) :=
    _root_.VectorField.mpullback I (𝓡 4) ψ V

  -- Conjugate the pulled ambient bracket using true native map ψ, not a rearrangement
  -- of the formal coordinate arguments independently of what B actually evaluates.
  have hBracket : pb Z z = _root_.VectorField.lieBracket ℝ (pb X) (pb Y) z := by
    letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (Completion.Ambient disk) :=
      IsManifold.of_le (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    have h := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := 𝓡 4)
      (hXAt.mdifferentiableAt (by simp)) (hYAt.mdifferentiableAt (by simp))
      (hψAt z hz) (by simp)
    have hv : _root_.VectorField.mlieBracket I (pb X) (pb Y) z =
        _root_.VectorField.lieBracket ℝ (pb X) (pb Y) z := by
      change _root_.VectorField.mlieBracketWithin 𝓘(ℝ, Model 4) (pb X) (pb Y) univ z = _
      rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
        _root_.VectorField.lieBracketWithin_univ]
    exact h.trans hv
  have hΓbarAt : DifferentiableAt ℝ Γbar z :=
    ((hΓbar z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  letI : NormedAddCommGroup (SU2Model →L[ℝ] SU2Model) :=
    inferInstanceAs (NormedAddCommGroup
      (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)))
  letI : NormedSpace ℝ (SU2Model →L[ℝ] SU2Model) :=
    inferInstanceAs (NormedSpace ℝ
      (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)))
  letI : NormedAddCommGroup (Model 4 →L[ℝ] SU2Model →L[ℝ] SU2Model) :=
    inferInstanceAs (NormedAddCommGroup
      (Model 4 →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))))
  letI : NormedSpace ℝ (Model 4 →L[ℝ] SU2Model →L[ℝ] SU2Model) :=
    inferInstanceAs (NormedSpace ℝ
      (Model 4 →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))))
  have hBdiff : DifferentiableAt ℝ B z := by
    let L : (Model 4 →L[ℝ] (SU2Model →L[ℂ] SU2Model)) →L[ℝ]
        (Model 4 →L[ℝ] SU2Model →L[ℝ] SU2Model) :=
      ContinuousLinearMap.compL ℝ (Model 4) (SU2Model →L[ℂ] SU2Model)
        (SU2Model →L[ℝ] SU2Model)
        (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ)
    have hL : DifferentiableAt ℝ L (Γbar z) := L.differentiableAt
    change DifferentiableAt ℝ (L ∘ Γbar) z
    exact hL.comp z hΓbarAt

  -- U₀ is the real common *ambient* open neighborhood obtained from the actual extends.
  -- Use Wpre = U ∩ ψ⁻¹' U₀ near z; this is open within U because ψ only known smooth on U.
  let Upre := U ∩ ψ ⁻¹' U₀
  have hUpre : IsOpen Upre :=
    (hψOn.continuousOn).isOpen_inter_preimage hU hU₀
  have hzpre : z ∈ Upre := ⟨hz,hq₀⟩
  have hSmoothApp (V : ∀ p : Completion.Ambient disk, TangentSpace (𝓡 4) p)
      (hV : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,V p⟩ : TangentBundle (𝓡 4) (Completion.Ambient disk))) U₀) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,S.ambientReference σ p (V p)⟩ : TotalSpace SU2Model E.AmbientFiber)) U₀ := by
    have hsPlus : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) (∞ + 1)
        (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) U₀ := by
      simpa using hσOn
    have hop := (b2898_actual_ambient_connection_reads_smooth_germs_on_open S hS U₀ hU₀).contMDiff
      (σ := σ) hsPlus
    intro p hp
    exact (((hop p hp).contMDiffAt (hU₀.mem_nhds hp)).clm_bundle_apply
      ((hV p hp).contMDiffAt (hU₀.mem_nhds hp))).contMDiffWithinAt
  have hSX := hSmoothApp X hXOn
  have hSY := hSmoothApp Y hYOn
  have hSquare (t : Model 4) (ht : t ∈ Upre)
      (V : ∀ p : Completion.Ambient disk, TangentSpace (𝓡 4) p)
      (s : (p : Completion.Ambient disk) → E.AmbientFiber p)
      (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,s p⟩ : TotalSpace SU2Model E.AmbientFiber)) U₀) :
      read (fun p => S.ambientReference s p (V p)) t =
        coordinateConnection B (pb V) (read s) t := by
    let u := (pb V) t
    have hE := hActualΓbar t ht.1 U₀ hU₀ ht.2 s hs u
    have hu : (mfderiv (𝓡 4) (𝓡 4) inc (φ t)) ((mfderiv I (𝓡 4) φ t) u) = V (ψ t) :=
      hEvalPullback t ht.1 V
    rw [hu] at hE
    change read (fun p => S.ambientReference s p (V p)) t =
      fderiv ℝ (read s) t u + Γbar t u (read s t)
    first | exact hE | with_unfolding_all exact hE
  have hFX : read sX =ᶠ[𝓝 z] coordinateConnection B (pb X) (read σ) := by
    filter_upwards [hUpre.mem_nhds hzpre] with t ht
    exact hSquare t ht X σ hσOn
  have hFY : read sY =ᶠ[𝓝 z] coordinateConnection B (pb Y) (read σ) := by
    filter_upwards [hUpre.mem_nhds hzpre] with t ht
    exact hSquare t ht Y σ hσOn
  have hσRead : ContDiffAt ℝ ∞ (read σ) z := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (b2898_same_actual_ambient_frame_reads_each_smooth_section_at S a σ (ψ z)
      (hInto hz) ((hσOn (ψ z) hq₀).contMDiffAt (hU₀.mem_nhds hq₀))).comp z (hψAt z hz)
  have hDifts (V : ∀ p : Completion.Ambient disk, TangentSpace (𝓡 4) p)
      (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,V p⟩ : TangentBundle (𝓡 4) (Completion.Ambient disk))) (ψ z)) :
      DifferentiableAt ℝ (pb V) z := by
    have hp := hV.mpullback_vectorField_preimage (hψAt z hz) (hψInv z hz) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp hp).differentiableAt (by simp)
  have hActual :
      (localUnitaryFrame E a.val (ψ z))
        (ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference X Y σ (ψ z)) =
      coordinateCurvature B z (pb X z) (pb Y z) (read σ z) := by
    unfold ASDCharacteristicNumbers.ambientCurvatureAction
    simp only [map_sub]
    rw [show (localUnitaryFrame E a.val (ψ z)) (S.ambientReference sY (ψ z) (X (ψ z))) = _
          from hSquare z hzpre X sY hSY,
        show (localUnitaryFrame E a.val (ψ z)) (S.ambientReference sX (ψ z) (Y (ψ z))) = _
          from hSquare z hzpre Y sX hSX,
        show (localUnitaryFrame E a.val (ψ z)) (S.ambientReference σ (ψ z) (Z (ψ z))) = _
          from hSquare z hzpre Z σ hσOn]
    exact coordinate_cartan_of_germs B (pb X) (pb Y) (pb Z)
      (read σ) (read sX) (read sY) z hBdiff (hDifts X hXAt) (hDifts Y hYAt)
      hσRead hFX hFY hBracket

  have hx₀ : pb X z = u := by
    change D.inverse (X (ψ z)) = u
    rw [show X (ψ z) = D u by simp only [X, ua, FiberBundle.extend_apply_self]]
    exact (hψInv z hz).inverse_apply_eq.mpr rfl
  have hy₀ : pb Y z = v := by
    change D.inverse (Y (ψ z)) = v
    rw [show Y (ψ z) = D v by simp only [Y, va, FiberBundle.extend_apply_self]]
    exact (hψInv z hz).inverse_apply_eq.mpr rfl
  have hs₀ : read σ z = W s₀ := by
    change W (FiberBundle.extend SU2Model s₀ (ψ z)) = W s₀
    exact congrArg W (FiberBundle.extend_apply_self SU2Model s₀)
  have hRScal := restrict_complex_cartan_coefficient Γbar z u v hΓbarAt
  rw [hx₀,hy₀,hs₀,← hRScal] at hActual
  exact hActual


open private smooth_test_through reference_native_cartan_in_frame
  referenceFrameRealCoefficient frameRead
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private theorem b2898_same_original_reference_Fref_has_actual_native_chart_action :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{uB2898C04} disk nu omega),
      let G := S.completion; let E := S.bundle
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      ∀ (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F →
      ∀ (a : ASDGeometry.Complement G) (U : Set (Model 4)) (φ : Model 4 → ASDGeometry.Complement G),
        IsOpen U → ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ φ U →
        MapsTo φ U (frameSet E a) →
        (∀ t ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t).IsInvertible) →
        ∀ z ∈ U, ∀ (u v : Model 4) (s₀ : E.AmbientFiber (φ z).val),
          let q := φ z
          let D := mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ z
          let W := actualFrame E a q
          W (ASDAdjoint.AdjointFiber.toEnd _ (F q ![D u,D v]) s₀) =
            complexCartanCoefficient (referenceFrameCoefficient E S.reference a φ) z u v (W s₀) := by
  intro K disk nu omega S G E
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro F hF a U φ hU hφ hInto hInv z hz u v s₀ q D W
  let I := 𝓘(ℝ, Model 4)
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q (D u)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q (D v)
  obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s₀
  have hxpb : (_root_.VectorField.mpullback I (𝓡 4) φ X) z = u := by
    change D.inverse (X q) = u
    rw [hXq]
    exact (hInv z hz).inverse_apply_eq.mpr rfl
  have hypb : (_root_.VectorField.mpullback I (𝓡 4) φ Y) z = v := by
    change D.inverse (Y q) = v
    rw [hYq]
    exact (hInv z hz).inverse_apply_eq.mpr rfl
  have ha := reference_native_cartan_in_frame E S.reference a φ U hU hφ hInto hInv z hz X Y σ hX hY hσ
  have hRead : frameRead E a φ σ z = W s₀ := by
    change W (σ q) = W s₀
    rw [hσq]
  have hf := hF X Y σ hX hY hσ q
  rw [hf, hRead, hXq, hYq, hσq, hxpb, hypb] at ha
  let A := referenceFrameCoefficient E S.reference a φ
  have hΓ : DifferentiableAt ℝ A z :=
    (((reference_frame_coefficients_smooth E S.reference a φ U hU hφ hInto) z hz).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hB := restrict_complex_cartan_coefficient A z u v hΓ
  change W (ASDAdjoint.AdjointFiber.toEnd _ (F q ![D u, D v]) s₀) =
    coordinateCurvature (fun t => (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp (A t))
      z u v (W s₀) at ha
  rw [← hB] at ha
  exact ha



universe uB2898Final

theorem the_original_native_angular_reference_has_its_actual_relative_curvature_action :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uB2898Final} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = F) ∧
      ∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∃ η : Model 4 → Model 4 →L[ℝ] ℝ,
          (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            ContDiffAt ℝ ∞ η z ∧
            ∀ u : Model 4, η z u =
              S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
                (ASDGeometry.normalChartVector G C z hz hn u)) ∧
          (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            let q := ASDGeometry.normalChartPoint G C z hz hn
            ∀ (hR : q.val ∈ R.neighborhood) (u v : Model 4) (e : E.AmbientFiber q.val),
              let du := ASDGeometry.normalChartVector G C z hz hn u
              let dv := ASDGeometry.normalChartVector G C z hz hn v
              let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              let dη := (fderiv ℝ η z u) v - (fderiv ℝ η z v) u
              (show E.AmbientFiber q.val from
                ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) =
                ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                  (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                  (FiberBundle.extend SU2Model e) q.val -
                ((omega*dη) • ASDReference.residueAction E R ⟨q.val,hR⟩ e)) := by
  classical
  intro K disk ν omega S G E R
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle; letI := E.realVectorBundle; letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro hS
  obtain ⟨F,hF,hUnique,_⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  refine ⟨F,hF,hUnique,?_⟩
  intro s C
  obtain ⟨η,hηSmooth,hηValue⟩ :=
    the_actual_original_angular_form_has_its_all_direction_smooth_coefficient S hS s
  refine ⟨η, ?_, ?_⟩
  · intro z hz hn
    exact ⟨hηSmooth z hz hn, hηValue z hz hn⟩
  intro z hz hn q hR u v e₀ du dv uA vA dη
  let a := q
  let Wset := frameDomain E a.val ∩ S.normalReduction.neighborhood
  have hWopen : IsOpen Wset :=
    (localUnitaryFrame_spec E a.val).1.inter S.normalReduction.neighborhood.isOpen
  have hzW : C.chart z ∈ Wset := by
    change q.val ∈ Wset
    exact ⟨(localUnitaryFrame_spec E a.val).2.1,hR⟩
  obtain ⟨U,φ,hUE,hU,hφ,hInv,hPhysical⟩ :=
    b2898_same_native_chart_and_actual_ordered_tangent C a Wset hWopen
  have hUphys (t : Model 4) (ht : t ∈ U) :
      t ∈ (C.chart.source ∩ {x | ¬ (x 2 = 0 ∧ x 3 = 0)}) ∩ C.chart ⁻¹' Wset := by
    simpa only [hUE] using ht
  have hzU : z ∈ U := by rw [hUE]; exact ⟨⟨hz,hn⟩,hzW⟩
  have hNt (t : Model 4) (ht : t ∈ U) :
      φ t = ASDGeometry.normalChartPoint G C t (hUphys t ht).1.1 (hUphys t ht).1.2 :=
    (hPhysical t (hUphys t ht).1.1 (hUphys t ht).1.2 (hUphys t ht).2).1
  have hφz : φ z = q := (hPhysical z hz hn hzW).1
  let ψ : Model 4 → Completion.Ambient disk := fun t => (φ t).val
  have hψEq (t : Model 4) (ht : t ∈ U) : ψ t = C.chart t := by
    change (φ t).val = C.chart t
    rw [hNt t ht]
    rfl
  have hψGerm : ψ =ᶠ[𝓝 z] C.chart := by
    filter_upwards [hU.mem_nhds hzU] with t ht
    exact hψEq t ht
  have hInto : MapsTo φ U (frameSet E a) := by
    intro t ht
    change ψ t ∈ frameDomain E a.val
    rw [hψEq t ht]
    exact (hUphys t ht).2.1
  have hRInto : MapsTo ψ U (S.normalReduction.neighborhood : Set (Completion.Ambient disk)) := by
    intro t ht
    rw [hψEq t ht]
    exact (hUphys t ht).2.2
  have hEtaU : ContDiffOn ℝ ∞ η U := by
    intro t ht
    exact (hηSmooth t (hUphys t ht).1.1 (hUphys t ht).1.2).contDiffWithinAt
  have hEtaActual (t : Model 4) (ht : t ∈ U) (w : Model 4) :
      η t w = S.angularForm (φ t) ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t) w) := by
    have htt : (t ∈ C.chart.source ∧ ¬ (t 2 = 0 ∧ t 3 = 0)) ∧ C.chart t ∈ Wset :=
      hUphys t ht
    let q' := ASDGeometry.normalChartPoint G C t htt.1.1 htt.1.2
    let d' : Model 4 := ASDGeometry.normalChartVector G C t htt.1.1 htt.1.2 w
    have hp : φ t = q' := hNt t ht
    have hv : ((mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ t) w : Model 4) = d' := by
      with_unfolding_all exact (hPhysical t htt.1.1 htt.1.2 htt.2).2 w
    let readAngular (p : ASDGeometry.Complement G) (v : Model 4) := S.angularForm p v
    exact (hηValue t htt.1.1 htt.1.2 w).trans (congrArg₂ readAngular hp.symm hv.symm)
  have hAmbientAt := hψGerm.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)


  let I := 𝓘(ℝ,Model 4)
  let Dφ : Model 4 →L[ℝ] Model 4 := mfderiv I (𝓡 4) φ z
  let Dψ : Model 4 →L[ℝ] Model 4 := mfderiv I (𝓡 4) ψ z
  have hDφu : Dφ u = du := by
    with_unfolding_all exact (hPhysical z hz hn hzW).2 u
  have hDφv : Dφ v = dv := by
    with_unfolding_all exact (hPhysical z hz hn hzW).2 v
  have hDψu : Dψ u = uA := by
    have h := DFunLike.congr_fun hAmbientAt ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    with_unfolding_all exact h
  have hDψv : Dψ v = vA := by
    have h := DFunLike.congr_fun hAmbientAt ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    with_unfolding_all exact h
  let W := localUnitaryFrame E a.val (ψ z)
  let P (t : Model 4) := b2898_actual_projection_in_original_fixed_frame S a (ψ t)
  let H (t : Model 4) := Complex.I • ((2 : ℂ) • P t - ContinuousLinearMap.id ℂ SU2Model)
  let eB : Model 4 → Model 4 →L[ℝ] ℝ := fun t => omega • η t
  let A := referenceFrameCoefficient E S.reference a φ
  let B (t : Model 4) := A t + (eB t).smulRight (H t)
  obtain ⟨hH,hΓbar,hDh⟩ := b2898_same_original_chart_has_the_actual_parallel_cartan_end
    S hS a U φ η hU hφ hInto hRInto hInv hEtaU hEtaActual
  have hA : ContDiffOn ℝ ∞ A U :=
    reference_frame_coefficients_smooth E S.reference a φ U hU hφ hInto
  have heB : ContDiffOn ℝ ∞ eB U := hEtaU.const_smul omega
  have hAgerm : ∀ᶠ t in 𝓝 z, ∀ w, A t w = B t w - eB t w • H t := by
    filter_upwards [hU.mem_nhds hzU] with t ht w
    change A t w = (A t w + eB t w • H t) - eB t w • H t
    exact (add_sub_cancel_right _ _).symm
  have hRel := original_relative_cartan_for_a_parallel_actual_endomorphism A B eB H z u v
    (((hA z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
    (((hΓbar z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
    (((heB z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
    (((hH z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
    hAgerm (hDh z hzU)
  have hηD := (hηSmooth z hz hn).differentiableAt (by simp)
  have heBD : fderiv ℝ eB z = omega • fderiv ℝ η z := by
    change fderiv ℝ (omega • η) z = _
    exact fderiv_const_smul hηD omega
  have hScale : (fderiv ℝ eB z u) v - (fderiv ℝ eB z v) u = omega * dη := by
    rw [heBD]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,dη]
    ring
  rw [hScale] at hRel
  let FA (x : E.AmbientFiber (ψ z)) :=
    ASDAdjoint.AdjointFiber.toEnd _ (F (φ z) ![Dφ u,Dφ v]) x
  let FB (x : E.AmbientFiber (ψ z)) :=
    ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
      (FiberBundle.extend (x := ψ z) (Model 4) (Dψ u)) (FiberBundle.extend (x := ψ z) (Model 4) (Dψ v))
      (FiberBundle.extend SU2Model x) (ψ z)
  have hAread (x : E.AmbientFiber (ψ z)) :
      W (FA x) = complexCartanCoefficient A z u v (W x) := by
    exact b2898_same_original_reference_Fref_has_actual_native_chart_action
      S F hF a U φ hU hφ hInto hInv z hzU u v x
  have hBread (x : E.AmbientFiber (ψ z)) :
      W (FB x) = complexCartanCoefficient B z u v (W x) := by
    exact b2898_same_actual_ambient_curvature_has_its_original_ordered_cartan
      S hS a U φ η hU hφ hInto hRInto hInv hEtaU hEtaActual z hzU u v x
  have hAuxPoint :
      P z = W.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.normalReduction.projection ⟨ψ z,hRInto hzU⟩).comp
          W.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    change (if r : ψ z ∈ S.normalReduction.neighborhood then
      W.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((S.normalReduction.projection ⟨ψ z,r⟩).comp W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      else 0) = _
    exact dif_pos (hRInto hzU)
  have hLocal (r : ψ z ∈ S.normalReduction.neighborhood) (x : E.AmbientFiber (ψ z)) :
      FA x = FB x - ((omega*dη) • ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩ x) := by
    have hFiber := original_native_frame_reads_its_actual_residue_endomorphism S a (φ z) r x
    have hHR : W (ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩ x) = H z (W x) := by
      change W (ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩ x) =
        (Complex.I • ((2 : ℂ) • P z - ContinuousLinearMap.id ℂ SU2Model)) (W x)
      rw [hAuxPoint]
      with_unfolding_all exact hFiber
    have heq := DFunLike.congr_fun hRel (W x)
    change complexCartanCoefficient A z u v (W x) - complexCartanCoefficient B z u v (W x) =
      -(omega*dη) • H z (W x) at heq
    rw [← hAread x, ← hBread x, ← hHR, neg_smul] at heq
    apply W.injective
    let T := W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    change T (FA x) = T (FB x - (omega*dη) • ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩ x)
    rw [map_sub,map_smul]
    change W (FA x) = W (FB x) - (omega*dη) • W
      (ASDReference.residueAction E S.normalReduction ⟨ψ z,r⟩ x)
    exact (sub_eq_iff_eq_add.mp heq).trans (by
      rw [sub_eq_add_neg]
      exact add_comm _ _)
  -- Transport the proposition including its native point, reduction membership
  -- and ambient fiber variable in one dependent family, not an untyped simp.
  let atPoint (p : ASDGeometry.Complement G) : Prop :=
    ∀ (r : p.val ∈ S.normalReduction.neighborhood) (x : E.AmbientFiber p.val),
      (show E.AmbientFiber p.val from ASDAdjoint.AdjointFiber.toEnd _ (F p ![du,dv]) x) =
        ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
          (FiberBundle.extend (x := p.val) (Model 4) uA)
          (FiberBundle.extend (x := p.val) (Model 4) vA)
          (FiberBundle.extend (x := p.val) SU2Model x) p.val -
        (omega*dη) • ASDReference.residueAction E S.normalReduction ⟨p.val,r⟩ x
  have hAtPoint : atPoint (φ z) := by
    dsimp only [FA,FB] at hLocal
    rw [hDφu,hDφv,hDψu,hDψv] at hLocal
    with_unfolding_all exact hLocal
  have hAtQ : atPoint q := (congrArg atPoint hφz).mp hAtPoint
  exact hAtQ hR e₀


/-- The identical selected reference tensor and angular coefficient in the
actual canonical ambient frame. This is a matrix equality, not a density or charge assertion. -/
theorem the_original_native_angular_reference_has_its_actual_relative_curvature_matrix :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uB2898Final} disk ν omega),
    let G := S.completion; let E := S.bundle; let R := S.normalReduction
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    S.GeometryConditions →
    ∃ (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val F ∧
      (∀ F' : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = F) ∧
      ∀ (s : Completion.Surface disk),
        let C := S.metricData.normalCharts s
        ∃ η : Model 4 → Model 4 →L[ℝ] ℝ,
          (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            ContDiffAt ℝ ∞ η z ∧
            ∀ u : Model 4, η z u =
              S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
                (ASDGeometry.normalChartVector G C z hz hn u)) ∧
          (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            let q := ASDGeometry.normalChartPoint G C z hz hn
            ∀ (hR : q.val ∈ R.neighborhood) (u v : Model 4) (e : E.AmbientFiber q.val),
              let du := ASDGeometry.normalChartVector G C z hz hn u
              let dv := ASDGeometry.normalChartVector G C z hz hn v
              let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              let dη := (fderiv ℝ η z u) v - (fderiv ℝ η z v) u
              (show E.AmbientFiber q.val from
                ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) =
                ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
                  (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
                  (FiberBundle.extend SU2Model e) q.val -
                ((omega*dη) • ASDReference.residueAction E R ⟨q.val,hR⟩ e)) ∧
          (∀ (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            let q := ASDGeometry.normalChartPoint G C z hz hn
            ∀ (hR : q.val ∈ R.neighborhood) (u v : Model 4),
              let du := ASDGeometry.normalChartVector G C z hz hn u
              let dv := ASDGeometry.normalChartVector G C z hz hn v
              let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
              let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              let dη := (fderiv ℝ η z u) v - (fderiv ℝ η z v) u
              let T := ASDCharacteristicNumbers.ambientFiberCoordinates E q.val
              let F₀ : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
                let e := T.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
                T (ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) i
              let H₀ : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
                let e := T.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
                T (ASDReference.residueAction E R ⟨q.val,hR⟩ e) i
              F₀ = ASDCharacteristicNumbers.ambientCurvatureMatrix E S.ambientReference q.val uA vA
                    - ((omega*dη) • H₀)) := by
  classical
  intro K disk ν omega S G E R
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro hS
  obtain ⟨F,hF,hU,hLocal⟩ :=
    the_original_native_angular_reference_has_its_actual_relative_curvature_action S hS
  refine ⟨F,hF,hU,?_⟩
  intro s C
  obtain ⟨η,hη,hAction⟩ := hLocal s
  refine ⟨η,hη,hAction,?_⟩
  intro z hz hn q hR u v du dv uA vA dη T F₀ H₀
  ext i j
  let e := T.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let A := ASDCharacteristicNumbers.ambientCurvatureAction E S.ambientReference
    (FiberBundle.extend (Model 4) uA) (FiberBundle.extend (Model 4) vA)
    (FiberBundle.extend SU2Model e) q.val
  let V := ASDReference.residueAction E R ⟨q.val,hR⟩ e
  have hAt : ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e = A - ((omega*dη) • V) :=
    hAction z hz hn hR u v e
  let L := T.toContinuousLinearMap.restrictScalars ℝ
  change T (ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv]) e) i =
    T A i - (omega*dη) • T V i
  rw [hAt]
  change L (A - ((omega*dη) • V)) i = (L A) i - (omega*dη) • (L V) i
  rw [map_sub,map_smul] <;> rfl

end KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection
