import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2371 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions → ∀ hn : (n : ℝ) ≠ 0,
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let I := Completion.ambientEndModel
    ∀ side : Bool,
      let Kb := ASDGeometry.endKnot (K := K) side
      let P := KnotHolonomy.Family.KnotComplement.Complement Kb
      let X := P × Completion.PositiveTime
      let b := fun p : X => (p.1.val,p.2)
      ∃ off : ∀ p : X, ASDGeometry.openEndMap (d := disk) side (b p) ∉
          range (Completion.surfaceMap disk),
        let F := fun p : X => ASDGeometry.endPoint G side (b p) (off p)
        let dF := fun p : X => mfderiv I (𝓡 4) F p
        (∀ p, ASDGeometry.endBoundaryPoint G side (b p) (off p) = p.1) ∧
        ContMDiff I (𝓡 4) ∞ F ∧
        (∀ (p : X) (v : TangentSpace I p),
          dF p v = ASDGeometry.endVector G side (b p) (off p)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → UnitS3) p.1 v.1,v.2)) ∧
        ∀ (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
          let e := patchedConeFrame Kb (n : ℝ) 1
          let read := fun (i : Fin 3) (p : X) =>
            β (F p) ![dF p (0,1),dF p (e p.1 i,0)]
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (read i)) ∧
          ∃ a : (t : Completion.PositiveTime) → (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
            (∀ t, CovariantSobolev.SmoothTensor ℝ
              (fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
                (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a t q))) ∧
            (∀ t q (v : TangentSpace (𝓡 3) q),
              a t q v = β (F (q,t)) ![dF (q,t) (0,1),dF (q,t) (v,0)]) ∧
            ∀ t q i, a t q (e q i) = read i (q,t)

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

open private liftedEnd liftedEnd_eq liftedEnd_smooth liftedEnd_derivative
  from KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

universe v w

private theorem nativeChartField_smoothAt {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
    (a : M) (v : Model d) {q : M} (hq : q ∈ (extChartAt (𝓡 d) a).source) :
    ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞
      (fun x => (⟨x, nativeChartCoordinateField (𝓡 d) a v x⟩ :
        TangentBundle (𝓡 d) M)) q := by
  have hv : ContMDiffAt 𝓘(ℝ, Model d) 𝓘(ℝ, Model d).tangent ∞
      (fun x : Model d => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v⟩ :
        TangentBundle 𝓘(ℝ, Model d) (Model d))) (extChartAt (𝓡 d) a q) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hv.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hq))
    (isInvertible_mfderiv_extChartAt hq) (by simp)

private theorem tensorEvaluationAlongAt
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H N]
    {d r : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [IsManifold (𝓡 d) ∞ M]
    (T : Tensor (n := d) (V := Bundle.Trivial M ℝ) r) (hT : SmoothTensor ℝ T)
    (f : N → M) (x : N) (hf : ContMDiffAt J (𝓡 d) ∞ f x)
    (Y : Fin r → (y : N) → TangentSpace (𝓡 d) (f y))
    (hY : ∀ i, ContMDiffAt J (𝓡 d).tangent ∞
      (fun y => (⟨f y, Y i y⟩ : TangentBundle (𝓡 d) M)) x) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y => T (f y) (fun i => Y i y)) x := by
  classical
  let a := f x
  let e := extChartAt (𝓡 d) a
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let V (j : Fin d) := nativeChartCoordinateField (𝓡 d) a (B j)
  let U (i : Fin r) (y : N) : TangentBundle (𝓡 d) M := ⟨f y, Y i y⟩
  let c (i : Fin r) (j : Fin d) (y : N) : ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j) (tangentMap (𝓡 d) 𝓘(ℝ, Model d) e (U i y)).2
  have ha : a ∈ e.source := mem_extChartAt_source a
  have heOpen : IsOpen e.source := isOpen_extChartAt_source a
  have he : ContMDiffOn (𝓡 d) 𝓘(ℝ, Model d) ∞ e e.source := by
    simpa only [e, extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 d) (n := ∞) (x := a))
  have hnear : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    hf.continuousAt.eventually (heOpen.mem_nhds ha)
  have hcoeff (i : Fin r) (j : Fin d) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (c i j) x := by
    let O : Set (TangentBundle (𝓡 d) M) := Bundle.TotalSpace.proj ⁻¹' e.source
    have hO : IsOpen O := heOpen.preimage (FiberBundle.continuous_proj (Model d) (TangentSpace (𝓡 d)))
    have hOn := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) heOpen.uniqueMDiffOn
    have hAt := (hOn (U i x) ha).contMDiffAt (hO.mem_nhds ha)
    have hcomp := hAt.comp x (hY i)
    have hglobal : ContMDiffAt J 𝓘(ℝ, Model d).tangent ∞
        (fun y => tangentMap (𝓡 d) 𝓘(ℝ, Model d) e (U i y)) x := by
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [hnear] with y hy
      exact (tangentMapWithin_eq_tangentMap (heOpen.uniqueMDiffOn _ hy)
        (((he _ hy).contMDiffAt (heOpen.mem_nhds hy)).mdifferentiableAt (by simp))).symm
    have hsnd : ContMDiff 𝓘(ℝ, Model d).tangent 𝓘(ℝ, Model d) ∞
        (fun z : TangentBundle 𝓘(ℝ, Model d) (Model d) => z.2) :=
      contMDiff_snd_tangentBundle_modelSpace _ _
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.contMDiffAt.comp x
      (hsnd.contMDiffAt.comp x hglobal)
  let h (β : Fin r → Fin d) (y : N) := T (f y) (fun i => V (β i) (f y))
  have hcomponent (β : Fin r → Fin d) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (h β) x := by
    let h₀ (y : M) := T y (fun i => V (β i) y)
    have hV (i : Fin r) : ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
        (fun q => (⟨q, V (β i) q⟩ : TangentBundle (𝓡 d) M)) e.source :=
      fun q hq => (nativeChartField_smoothAt a (B (β i)) hq).contMDiffWithinAt
    have hOn := SmoothFirstCovariantTensor.tensorEvaluation_contMDiffOn ℝ T hT
      e.source heOpen (fun i => V (β i)) hV
    have hSmooth : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ h₀ a :=
      (contMDiffAt_trivial_section_iff (𝓡 d) ℝ h₀ a).mp
        ((hOn a ha).contMDiffAt (heOpen.mem_nhds ha))
    exact hSmooth.comp x hf
  let sum (y : N) := ∑ β : Fin r → Fin d, (∏ i : Fin r, c i (β i) y) * h β y
  have hsum : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ sum x := by
    apply contMDiffAt_finsetSum
    intro β _
    exact (contMDiffAt_finsetProd (fun i _ => hcoeff i (β i))).mul (hcomponent β)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hyTarget : e (f y) ∈ e.target := e.map_source hy
  have hV (j : Fin d) : chartFrame a (e (f y)) j = V j (f y) := by
    have h0 := nativeChartCoordinateField_inverseChart (𝓡 d) a (B j) hyTarget
    change V j (e.symm (e (f y))) = chartFrame a (e (f y)) j at h0
    rw [e.left_inv hy] at h0
    exact h0.symm
  have hreconstruct (i : Fin r) : Y i y = ∑ j : Fin d, c i j y • V j (f y) := by
    let Yi : (q : M) → TangentSpace (𝓡 d) q := fun _ => Y i y
    have hrow (j : Fin d) : chartVector a Yi (e (f y)) j = c i j y := by
      change (EuclideanSpace.proj (𝕜 := ℝ) j)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (e.symm (e (f y)))))
          ((mfderiv (𝓡 d) 𝓘(ℝ, Model d) e (e.symm (e (f y)))) (Y i y))) = c i j y
      rw [e.left_inv hy]
      rfl
    have hr := chartFrame_reconstruct a Yi (e (f y)) hyTarget
    simp_rw [hrow, hV] at hr
    exact hr.symm
  have hvec : (fun i => Y i y) = fun i => ∑ j : Fin d, c i j y • V j (f y) :=
    funext hreconstruct
  rw [hvec]
  change (T (f y)).toMultilinearMap (fun i => ∑ j : Fin d, c i j y • V j (f y)) = sum y
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro β _
  exact (T (f y)).toMultilinearMap.map_smul_univ _ _

run_cmd Lean.logInfo "B2371:ACTUAL_TENSOR_EVALUATION_ALONG"


private abbrev Time := Completion.PositiveTime
private abbrev XModel := Completion.ambientEndModel
private abbrev Cylinder (K : Representative) := Complement K × Time

private theorem positiveTime_tangent_smooth (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : Time => (⟨t, c⟩ : TangentBundle 𝓘(ℝ, ℝ) Time)) := by
  let I := 𝓘(ℝ, ℝ)
  intro t
  rw [Bundle.contMDiffAt_section (IB := I) (E := TangentSpace I) t]
  have hc : (fun s : Time =>
      (trivializationAt ℝ (TangentSpace I) t (⟨s, c⟩ : TangentBundle I Time)).2) =
      fun _ => c := by
    funext s
    let e := extChartAt I s
    let z := e s
    have hz : z ∈ e.target := e.map_source (mem_extChartAt_source s)
    have hforward : (extChartAt I t : Time → ℝ) = e := rfl
    have hgerm : ((extChartAt I t : Time → ℝ) ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_extChartAt_target (I := I) s).mem_nhds hz] with x hx
      change extChartAt I t (e.symm x) = x
      rw [hforward]
      exact e.right_inv hx
    rw [TangentBundle.trivializationAt_apply]
    change fderivWithin ℝ ((extChartAt I t : Time → ℝ) ∘ e.symm) (range I) z c = c
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hgerm.fderiv_eq, fderiv_id,
      ContinuousLinearMap.id_apply]
  rw [hc]
  exact contMDiffAt_const

private theorem endPairingAlongAt
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H N]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] {K : Representative}
    (F : Cylinder K → M) (hF : ContMDiff XModel (𝓡 4) ∞ F)
    (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap))
    (q : N → Complement K) (t : N → Time) (x : N)
    (hq : ContMDiffAt J (𝓡 3) ∞ q x) (ht : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ t x)
    (v : (y : N) → TangentSpace (𝓡 3) (q y))
    (hv : ContMDiffAt J (𝓡 3).tangent ∞
      (fun y => (⟨q y, v y⟩ : TangentBundle (𝓡 3) (Complement K))) x) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y =>
      β (F (q y,t y)) ![mfderiv XModel (𝓡 4) F (q y,t y) (0,1),
        mfderiv XModel (𝓡 4) F (q y,t y) (v y,0)]) x := by
  let TProd := (equivTangentBundleProd (𝓡 3) (Complement K) 𝓘(ℝ, ℝ) Time).symm
  have hProd : ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ).tangent) XModel.tangent ∞ TProd :=
    contMDiff_equivTangentBundleProd_symm
  let S₀ (y : N) : TangentBundle XModel (Cylinder K) := ⟨(q y,t y),(0,1)⟩
  let S₁ (y : N) : TangentBundle XModel (Cylinder K) := ⟨(q y,t y),(v y,0)⟩
  have hq0 : ContMDiffAt J (𝓡 3).tangent ∞
      (fun y => (⟨q y, 0⟩ : TangentBundle (𝓡 3) (Complement K))) x :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).contMDiffAt.comp x hq
  have ht0 := (positiveTime_tangent_smooth 0).contMDiffAt.comp x ht
  have ht1 := (positiveTime_tangent_smooth 1).contMDiffAt.comp x ht
  have hS₀ : ContMDiffAt J XModel.tangent ∞ S₀ x :=
    hProd.contMDiffAt.comp x (hq0.prodMk ht1)
  have hS₁ : ContMDiffAt J XModel.tangent ∞ S₁ x :=
    hProd.contMDiffAt.comp x (hv.prodMk ht0)
  let Y : Fin 2 → (y : N) → TangentSpace (𝓡 4) (F (q y,t y)) :=
    ![fun y => mfderiv XModel (𝓡 4) F (q y,t y) (0,1),
      fun y => mfderiv XModel (𝓡 4) F (q y,t y) (v y,0)]
  have hTan := hF.contMDiff_tangentMap (m := ∞) (by simp)
  have hY (i : Fin 2) : ContMDiffAt J (𝓡 4).tangent ∞
      (fun y => (⟨F (q y,t y),Y i y⟩ : TangentBundle (𝓡 4) M)) x := by
    fin_cases i
    · exact hTan.contMDiffAt.comp x hS₀
    · exact hTan.contMDiffAt.comp x hS₁
  have he := tensorEvaluationAlongAt (fun z => (β z).toContinuousMultilinearMap) hβ
    (fun y => F (q y,t y)) x (hF.contMDiffAt.comp x (hq.prodMk ht)) Y hY
  apply he.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  apply congrArg (β (F (q y,t y)))
  funext i
  fin_cases i <;> rfl

private def cylinderSlice {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {K : Representative} (F : Cylinder K → M)
    (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : Time) (q : Complement K) : TangentSpace (𝓡 3) q →L[ℝ] ℝ := by
  let L : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace XModel (q,t) :=
    ContinuousLinearMap.inl ℝ (Model 3) ℝ
  let D := mfderiv XModel (𝓡 4) F (q,t)
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ℝ :=
    (β (F (q,t))).toContinuousMultilinearMap
  let Q : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ℝ :=
    ContinuousMultilinearMap.curryLeft (𝕜 := ℝ) (n := 1)
      (Ei := fun _ : Fin 2 => Model 4) (G := ℝ) T (D (0,1))
  exact ((ContinuousMultilinearMap.ofSubsingleton ℝ (Model 4) ℝ (0 : Fin 1)).symm Q).comp (D.comp L)

private theorem cylinderSlice_eval {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {K : Representative} (F : Cylinder K → M)
    (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : Time) (q : Complement K) (v : TangentSpace (𝓡 3) q) :
    cylinderSlice F β t q v =
      β (F (q,t)) ![mfderiv XModel (𝓡 4) F (q,t) (0,1),mfderiv XModel (𝓡 4) F (q,t) (v,0)] := by
  simp only [cylinderSlice, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.ofSubsingleton_symm_apply_apply, ContinuousMultilinearMap.curryLeft_apply]
  apply congrArg (β (F (q,t)))
  funext i
  fin_cases i <;> rfl

private theorem cylinderSlice_smooth {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] {K : Representative}
    (F : Cylinder K → M) (hF : ContMDiff XModel (𝓡 4) ∞ F)
    (β : (q : M) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap)) (t : Time) :
    SmoothTensor ℝ (fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (cylinderSlice F β t q)) := by
  apply (original_smooth_iff_chart ℝ _).mpr
  intro a γ z hz
  let e := extChartAt (𝓡 3) a
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnear := (isOpen_extChartAt_target (I := 𝓡 3) a).mem_nhds hz
  have hq : ContMDiffAt 𝓘(ℝ, Model 3) (𝓡 3) ∞ e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) a) z hz).contMDiffAt hnear
  have hV : ContMDiffAt 𝓘(ℝ, Model 3) (𝓡 3).tangent ∞
      (fun y => (⟨e.symm y, chartFrame a y (γ 0)⟩ : TangentBundle (𝓡 3) (Complement K))) z := by
    have hf := (nativeChartField_smoothAt a (B (γ 0)) (e.map_target hz)).comp z hq
    apply hf.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact congrArg (fun v => (⟨e.symm y,v⟩ : TangentBundle (𝓡 3) (Complement K)))
      (nativeChartCoordinateField_inverseChart (𝓡 3) a (B (γ 0)) hy).symm
  have hv := endPairingAlongAt F hF β hβ e.symm (fun _ => t) z hq contMDiffAt_const
    (fun y => chartFrame a y (γ 0)) hV
  simpa only [ContinuousMultilinearMap.ofSubsingleton_apply_apply, cylinderSlice_eval] using
    hv.contDiffAt.contDiffWithinAt

private theorem cylinderEnd_offSurface {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (p : Cylinder (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.openEndMap (d := disk) side (p.1.val,p.2) ∉ range (Completion.surfaceMap disk) := by
  intro h
  cases side with
  | false =>
    change (p.1.val,p.2) ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) at h
    rw [G.innerOpenEnd_surface_preimage] at h
    exact p.1.property h
  | true =>
    change (p.1.val,p.2) ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) at h
    rw [G.outerOpenEnd_surface_preimage] at h
    exact p.1.property h

private theorem boundaryProduct_derivative (K : Representative) (p : Cylinder K)
    (v : TangentSpace XModel p) :
    mfderiv XModel XModel (fun x : Cylinder K => (x.1.val,x.2) : Cylinder K → UnitS3 × Time) p v =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → UnitS3) p.1 v.1,v.2) := by
  have hinc : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : Complement K → UnitS3) :=
    contMDiff_subtype_val (U := complementOpen K)
  change (mfderiv XModel XModel (Prod.map (Subtype.val : Complement K → UnitS3) (id : Time → Time)) p) v = _
  rw [mfderiv_prodMap (hinc.mdifferentiable (by simp) p.1) mdifferentiableAt_id, mfderiv_id]
  rfl

run_cmd Lean.logInfo "B2371:ACTUAL_CYLINDER_SLICE_SMOOTHNESS"

set_option linter.style.haveILetI false in
/-- The time-and-space coefficients are taken from the literal open end map,
and the fixed-time covector has these same jointly smooth coefficients. -/
theorem the_original_end_self_dual_field_has_its_actual_smooth_cylinder_profile :
    ExpectedWholeB2371.{u} := by
  intro K disk n omega S _ hn
  dsimp only
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side
  let Kb := ASDGeometry.endKnot (K := K) side
  let P := Complement Kb
  let X := Cylinder Kb
  let b : X → UnitS3 × Time := fun p => (p.1.val,p.2)
  let off (p : X) := cylinderEnd_offSurface G side p
  let F (p : X) : M := ASDGeometry.endPoint G side (b p) (off p)
  have hb : ContMDiff XModel XModel ∞ b := by
    have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : P → UnitS3) :=
      contMDiff_subtype_val (U := complementOpen Kb)
    exact (hInc.comp contMDiff_fst).prodMk contMDiff_snd
  have hlift (p : X) : F = liftedEnd G side (F p) ∘ b :=
    funext fun x => (liftedEnd_eq G side (F p) (b x) (off x)).symm
  have hF : ContMDiff XModel (𝓡 4) ∞ F := by
    intro p
    rw [hlift p]
    exact (liftedEnd_smooth G side (F p) (b p) (off p)).comp p hb.contMDiffAt
  have hdF (p : X) (v : TangentSpace XModel p) :
      mfderiv XModel (𝓡 4) F p v = ASDGeometry.endVector G side (b p) (off p)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → UnitS3) p.1 v.1,v.2) := by
    have h := mfderiv_comp_apply p ((liftedEnd_smooth G side (F p) (b p) (off p)).mdifferentiableAt (by simp))
      (hb.mdifferentiable (by simp) p) v
    rw [← hlift p] at h
    rw [h, liftedEnd_derivative G side (F p) (b p) (off p), boundaryProduct_derivative Kb p v]
  refine ⟨off, fun p => Subtype.ext rfl, hF, hdF, ?_⟩
  intro β hβ
  let e := patchedConeFrame Kb (n : ℝ) 1
  have hread (i : Fin 3) :
      ContMDiff XModel 𝓘(ℝ, ℝ) ∞ (fun p : X =>
        β (F p) ![mfderiv XModel (𝓡 4) F p (0,1),mfderiv XModel (𝓡 4) F p (e p.1 i,0)]) := by
    intro p
    exact endPairingAlongAt F hF β hβ Prod.fst Prod.snd p
      contMDiff_fst.contMDiffAt contMDiff_snd.contMDiffAt (fun x => e x.1 i)
      (((patchedConeFrame_contMDiff Kb hn (1 : Circle) i).comp contMDiff_fst).contMDiffAt)
  exact ⟨hread, cylinderSlice F β, cylinderSlice_smooth F hF β hβ,
    cylinderSlice_eval F β, fun t q i => cylinderSlice_eval F β t q (e q i)⟩

run_cmd Lean.logInfo "B2371:KERNEL_EOF"


end KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFieldHasItsActualSmoothCylinderProfile
