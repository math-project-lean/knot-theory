import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactTestsHaveTheirActualFullAxisLifts

universe u

def ExpectedWholeB2296 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (C : Set P) (β : F),
    IsCompact C → CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    (∀ q : P, q ∉ C → β q = 0) →
    let Q : Set M := (fun q : P => q.val) '' C;
    ∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        (∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
        (∀ z ∈ U, ASDGeometry.uniformizingMap G ν chart z ∉ Q → lift z = 0)


set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent)

open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
  (original_smooth_iff_chart)

open private actual_deck_coordinate_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private abbrev E4 := Model 4
private abbrev ScalarTwo := E4 [⋀^Fin 2]→L[ℝ] ℝ

private theorem scalar_eval_basis_smooth
    {f : E4 → ScalarTwo} {z : E4}
    (h : ∀ r : Fin 2 → Fin 4, ContDiffAt ℝ ∞
      (fun w => f w (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (r i))) z) :
    ContDiffAt ℝ ∞ f z := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let R := (Fin 2 → Fin 4) → ℝ
  let eval : ScalarTwo →L[ℝ] R :=
    ContinuousLinearMap.pi fun r => ContinuousAlternatingMap.apply ℝ E4 ℝ (fun i => B (r i))
  have hInjective : Function.Injective eval := by
    intro a b hab
    have hML : a.toContinuousMultilinearMap.toMultilinearMap =
        b.toContinuousMultilinearMap.toMultilinearMap := by
      apply Module.Basis.ext_multilinear (fun _ => B.toBasis)
      intro r
      exact congrFun hab r
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun m : MultilinearMap ℝ (fun _ : Fin 2 => E4) ℝ => m v) hML
  obtain ⟨L, hL⟩ := eval.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hInjective)
  let reconstruct : R →L[ℝ] ScalarTwo := ⟨L, L.continuous_of_finiteDimensional⟩
  have hEval : ContDiffAt ℝ ∞ (fun w => eval (f w)) z :=
    contDiffAt_pi.mpr h
  apply (reconstruct.contDiff.contDiffAt.comp z hEval).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => (DFunLike.congr_fun hL (f w)).symm

set_option linter.style.haveILetI false in
theorem the_original_scalar_regular_compact_tests_have_their_actual_full_axis_lifts :
    ExpectedWholeB2296.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F C β hC hβ hSupport Q s chart U
  let A := S.atlas.charts s
  let O : Set E4 := ASDAdjoint.OffAxisSource (G := G) ν chart
  let τ : E4 → M := ASDGeometry.uniformizingMap G ν chart
  let point := ASDAdjoint.coverPoint (G := G) ν chart
  let tangent := ASDAdjoint.coverTangent (G := G) ν chart
  let lift : E4 → ScalarTwo := fun w =>
    if h : w ∈ O then (β (point ⟨w,h⟩)).compContinuousLinearMap (tangent ⟨w,h⟩) else 0
  have hUOpen : IsOpen U := A.uniformizing_open
  have hOOpen : IsOpen O := A.offAxis_open
  have hRead (w : O) (v : Fin 2 → E4) :
      lift w.val v = β (point w) (fun i => tangent w (v i)) := by
    simp only [lift, dite_eq_left w.property, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  have hQ : IsCompact Q := hC.image continuous_subtype_val
  have hτ : ContinuousOn τ U :=
    chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hw => hw)
  have hZero (w : E4) (hw : τ w ∉ Q) : lift w = 0 := by
    by_cases hwO : w ∈ O
    · let x : O := ⟨w,hwO⟩
      have hx : point x ∉ C := fun h => hw ⟨point x,h,rfl⟩
      apply ContinuousAlternatingMap.ext
      intro v
      change lift x.val v = _
      rw [hRead, hSupport (point x) hx]
      rfl
    · simp only [lift, dite_eq_right hwO]
  have hOffSmooth (z : E4) (hz : z ∈ O) : ContDiffAt ℝ ∞ lift z := by
    let I := 𝓘(ℝ, E4)
    let z₀ : O := ⟨z,hz⟩
    let q := point z₀
    let g : E4 → P := fun w => if hw : w ∈ O then point ⟨w,hw⟩ else q
    have hgValue (w : E4) (hw : w ∈ O) : g w = point ⟨w,hw⟩ := dite_eq_left hw
    have hg (w : E4) (hw : w ∈ O) : ContMDiffAt I (𝓡 4) ∞ g w := by
      let w₀ : O := ⟨w,hw⟩
      obtain ⟨l, hlw, hlValue, hlSmooth, _⟩ :=
        original_complement_uniformizing_map_smooth_local_inverse G
          (Nat.ne_of_gt A.positive_order) chart w₀
      apply hlSmooth.congr_of_eventuallyEq
      filter_upwards [hOOpen.mem_nhds hw, l.open_source.mem_nhds hlw] with x hx hl
      exact (hgValue x hx).trans (hlValue ⟨x,hx⟩ hl).symm
    have hgCont : ContinuousOn g O := fun w hw => (hg w hw).continuousAt.continuousWithinAt
    let c := extChartAt (𝓡 4) q
    let W := O ∩ g ⁻¹' c.source
    let e : E4 → E4 := c ∘ g
    have hW : IsOpen W := hgCont.isOpen_inter_preimage hOOpen (isOpen_extChartAt_source q)
    have hzW : z ∈ W := by
      refine ⟨hz, ?_⟩
      change g z ∈ c.source
      rw [hgValue z hz]
      exact mem_extChartAt_source q
    have he (w : E4) (hw : w ∈ W) : ContDiffAt ℝ ∞ e w := by
      have hwSource : g w ∈ c.source := hw.2
      have hChart : ContMDiffAt (𝓡 4) I ∞ c (g w) :=
        contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hwSource)
      exact (hChart.comp w (hg w hw.1)).contDiffAt
    have heOn : ContDiffOn ℝ ∞ e W := fun w hw => (he w hw).contDiffWithinAt
    have heTarget (w : E4) (hw : w ∈ W) : e w ∈ c.target := c.map_source hw.2
    have hBase (w : E4) (hw : w ∈ W) : c.symm (e w) = point ⟨w,hw.1⟩ :=
      (c.left_inv hw.2).trans (hgValue w hw.1)
    have hDerivative : ContDiffOn ℝ ∞ (fderiv ℝ e) W :=
      heOn.fderiv_of_isOpen hW (by simp)
    let B := EuclideanSpace.basisFun (Fin 4) ℝ
    have tangentRow (w : E4) (hw : w ∈ W) (v : E4) :
        (show E4 from tangent ⟨w,hw.1⟩ v) =
          ∑ k : Fin 4, (fderiv ℝ e w v) k •
            (show E4 from chartFrame q (e w) k) := by
      let r : E4 → P := c.symm ∘ e
      have hφ : ContMDiffAt I (𝓡 4) ∞ c.symm (e w) :=
        (contMDiffOn_extChartAt_symm q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (heTarget w hw))
      have hr : ContMDiffAt I (𝓡 4) ∞ r w := hφ.comp w (he w hw).contMDiffAt
      have hGerm : (Subtype.val ∘ r : E4 → M) =ᶠ[𝓝 w] τ := by
        filter_upwards [hW.mem_nhds hw] with x hx
        exact congrArg Subtype.val (hBase x hx)
      have hNative := original_complement_cover_mfderiv_eq_native_coverTangent
        G ν chart (⟨w,hw.1⟩ : O) r hr hGerm v
      let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v
      have hChain := mfderiv_comp_apply w (hφ.mdifferentiableAt (by simp))
        ((he w hw).contMDiffAt.mdifferentiableAt (by simp)) v₀
      have hChartVector :
          mfderiv I I e w v₀ =
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e w)).symm (fderiv ℝ e w v) := by
        rw [mfderiv_eq_fderiv]
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e w)).symm
          (fderiv ℝ e w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
      have hRep : fderiv ℝ e w v = ∑ k : Fin 4, (fderiv ℝ e w v) k • B k := by
        simpa only [B, EuclideanSpace.basisFun_repr] using (B.sum_repr (fderiv ℝ e w v)).symm
      let D : E4 →L[ℝ] TangentSpace (𝓡 4) (c.symm (e w)) :=
        (mfderiv I (𝓡 4) c.symm (e w)).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e w)).symm.toContinuousLinearMap
      calc
        _ = (show E4 from mfderiv I (𝓡 4) r w v₀) := hNative.symm
        _ = (show E4 from D (fderiv ℝ e w v)) := by
          change (show E4 from mfderiv I (𝓡 4) (c.symm ∘ e) w v₀) = _
          rw [hChain, hChartVector]
          rfl
        _ = _ := by
          conv_lhs => rw [hRep]
          simp only [map_sum, map_smul]
          rfl
    let coeff (r : Fin 2 → Fin 4) (w : E4) (i : Fin 2) (k : Fin 4) :=
      (fderiv ℝ e w (B (r i))) k
    let entries (j : Fin 2 → Fin 4) (y : E4) :=
      β (c.symm y) (fun i => chartFrame q y (j i))
    have hEntries (j : Fin 2 → Fin 4) : ContDiffOn ℝ ∞ (entries j) c.target :=
      (original_smooth_iff_chart (n := 4) (M := P) (p := 2) ℝ _).mp hβ q j
    have hCoeff (r : Fin 2 → Fin 4) (i : Fin 2) (k : Fin 4) :
        ContDiffOn ℝ ∞ (fun w => coeff r w i k) W :=
      (EuclideanSpace.proj k : E4 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hDerivative.clm_apply contDiffOn_const)
    have baseTransport (x y : P) (hxy : x = y) (v : Fin 2 → E4) : β x v = β y v := by
      subst y
      rfl
    apply scalar_eval_basis_smooth
    intro r
    let localRead (w : E4) := ∑ j : Fin 2 → Fin 4,
      (∏ i : Fin 2, coeff r w i (j i)) * entries j (e w)
    have hLocal : ContDiffOn ℝ ∞ localRead W := by
      apply ContDiffOn.sum
      intro j _
      exact (contDiffOn_prod (fun i _ => hCoeff r i (j i))).mul
        ((hEntries j).comp heOn heTarget)
    apply (hLocal.contDiffAt (hW.mem_nhds hzW)).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hzW] with w hw
    let x : O := ⟨w,hw.1⟩
    let v (i : Fin 2) := B (r i)
    let V (i : Fin 2) (k : Fin 4) :=
      coeff r w i k • (show E4 from chartFrame q (e w) k)
    change lift x.val v = localRead w
    calc
      _ = β (point x) (fun i => tangent x (v i)) := hRead x v
      _ = β (c.symm (e w)) (fun i => tangent x (v i)) :=
        baseTransport _ _ (hBase w hw).symm _
      _ = β (c.symm (e w)) (fun i => ∑ k : Fin 4, V i k) := by
        apply congrArg (β (c.symm (e w)))
        funext i
        exact tangentRow w hw (v i)
      _ = ∑ j : Fin 2 → Fin 4, β (c.symm (e w)) (fun i => V i (j i)) :=
        (β (c.symm (e w))).map_sum V
      _ = localRead w := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [V, entries, smul_eq_mul] using
          (β (c.symm (e w))).map_smul_univ (fun i => coeff r w i (j i))
            (fun i => chartFrame q (e w) (j i))
  have hLift : ContDiffOn ℝ ∞ lift U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hOff : z ∈ O
    · exact hOffSmooth z hOff
    · have hOutside : τ z ∉ Q := by
        rintro ⟨q,hq,hVal⟩
        apply hOff
        refine ⟨hz, ?_⟩
        change q.val = τ z at hVal
        change τ z ∉ range (Completion.surfaceMap disk)
        rw [← hVal]
        exact q.property
      have hOpen : IsOpen (U ∩ τ ⁻¹' Qᶜ) :=
        hτ.isOpen_inter_preimage hUOpen hQ.isClosed.isOpen_compl
      apply (contDiffAt_const (c := (0 : ScalarTwo))).congr_of_eventuallyEq
      filter_upwards [hOpen.mem_nhds ⟨hz,hOutside⟩] with w hw
      exact hZero w hw.2
  refine ⟨lift, hLift, hRead, ?_, fun w _ => hZero w⟩
  intro a z hz v
  by_cases hOff : z ∈ O
  · let x : O := ⟨z,hOff⟩
    obtain ⟨y, hBase, hy, hTangent⟩ := actual_deck_coordinate_tangent S.bundle A a x
    change lift (ASDAdjoint.deckCoordinates ν a x.val)
      (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) x.val (v i)) = lift x.val v
    rw [← hy, hRead, hRead]
    have hVec :
        (fun i : Fin 2 => (show E4 from tangent y
          (fderiv ℝ (ASDAdjoint.deckCoordinates ν a) x.val (v i)))) =
          (fun i => (show E4 from tangent x (v i))) := funext fun i => hTangent (v i)
    have hTransport (p q : P) (h : p = q) (v : Fin 2 → E4) : β p v = β q v := by
      subst q
      rfl
    exact (congrArg (β (point y)) hVec).trans (hTransport _ _ hBase _)
  · have hMoved : ASDAdjoint.deckCoordinates ν a z ∉ O := by
      intro h
      exact hOff ⟨hz, fun hs => h.2 ((A.deck_base a z hz).symm ▸ hs)⟩
    simp only [lift, dite_eq_right hOff, dite_eq_right hMoved]
    rfl


end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactTestsHaveTheirActualFullAxisLifts
