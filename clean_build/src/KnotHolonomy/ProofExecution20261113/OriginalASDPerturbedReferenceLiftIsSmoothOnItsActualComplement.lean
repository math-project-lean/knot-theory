import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation

noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Family.KnotComplement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement

universe u

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private openEndEmbedding openEndImmersion smooth_open_immersion_inverse
  complementInclusionInvertible
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private opens_val_mfderiv
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open private originalFiberSmooth frameSet frameSet_self frameSet_open frameColumn
  frameColumn_smoothOn actualFrame frameForwardTotal_smoothOn operatorFromColumns recoverAdjoint
  adjointCoordinates adjointCoordinates_recover transitionToFrame transitionInverse_smoothAt
  transitionInverse_apply
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

private abbrev Z := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndDomain := UnitS3 × Completion.PositiveTime
private abbrev I₀ := 𝓘(ℝ, Z)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private def matrixOperator : Matrix2 →L[ℝ] (SU2Model →L[ℝ] SU2Model) :=
  (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp
    (((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := SU2Model)
      (F' := SU2Model)).toLinearMap.comp Matrix.toEuclideanLin.toLinearMap).restrictScalars
      ℝ).toContinuousLinearMap

private theorem matrixOperator_apply (M : Matrix2) (v : SU2Model) :
    matrixOperator M v = WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * v j) := rfl

private theorem chart_derivative_smooth
    {H Y X : Type*} [TopologicalSpace H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ Y H}
    [IsManifold I 1 X]
    {U : Set Z} (hU : IsOpen U) {f : Z → X}
    (hf : ContMDiffOn I₀ I ∞ f U) (v : Z) :
    ContMDiffOn I₀ I.tangent ∞ (fun x =>
      (⟨f x, mfderiv I₀ I f x v⟩ : TangentBundle I X)) U := by
  let t (x : Z) : TangentBundle I₀ Z := ⟨x, v⟩
  have ht : ContMDiff I₀ I₀.tangent ∞ t := by
    intro x
    exact ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt
      (V := fun _ : Z => v) (s := univ) (x := x)).mpr
      contDiffWithinAt_const).contMDiffAt univ_mem
  have hMap := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hCompose := hMap.comp ht.contMDiffOn (s := U)
    (show MapsTo t U ((Bundle.TotalSpace.proj : TangentBundle I₀ Z → Z) ⁻¹' U) from fun _ hx => hx)
  apply hCompose.congr
  intro x hx
  change (⟨f x, mfderiv I₀ I f x v⟩ : TangentBundle I X) =
    ⟨f x, mfderivWithin I₀ I f U x v⟩
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hx)]

private theorem end_inverse_smooth
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (side : Bool) (p₀ : EndDomain) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ j : Completion.Ambient d → EndDomain,
      ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ j
        (range (ASDGeometry.openEndMap (d := d) side)) ∧
      ∀ x ∈ range (ASDGeometry.openEndMap (d := d) side),
        ASDGeometry.openEndMap (d := d) side (j x) = x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : Nonempty EndDomain := ⟨p₀⟩
  let f := ASDGeometry.openEndMap (d := d) side
  let j := invFun f
  have hOpen : Topology.IsOpenEmbedding f := openEndEmbedding G side
  have hRight : ∀ x ∈ range f, f (j x) = x := fun _ hx => invFun_eq hx
  refine ⟨j, ?_, hRight⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨k, hk, _, hkr⟩ := smooth_open_immersion_inverse f hOpen p
    ((openEndImmersion G side).isImmersionAt p)
  refine (hk.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hkr] with z hz
  exact hOpen.injective ((hRight z ⟨k z, hz⟩).trans hz.symm)

private theorem end_coordinate_action_smooth
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (side : Bool) (U : Set Z) (_hU : IsOpen U)
      (q : Z → ASDGeometry.Complement G)
      (p : Z → EndDomain)
      (_hp : ∀ x ∈ U, ASDGeometry.openEndMap (d := d) side (p x) = (q x).val)
      (T : ∀ x, ASDAdjoint.Fiber E (q x)) (M : Z → Matrix2),
      ContMDiffOn I₀ (𝓡 4) ∞ q U →
      ContMDiffOn I₀ 𝓘(ℝ, Matrix2) ∞ M U →
      (∀ x ∈ U, ∀ z : E.Fiber (q x), ASDReference.endCoefficient E side (q x)
        (ASDAdjoint.AdjointFiber.toEnd _ (T x) z) =
        matrixOperator (M x) (ASDReference.endCoefficient E side (q x) z)) →
      ∀ x₀ ∈ U, q x₀ ∈ (trivializationAt Ad (ASDAdjoint.Fiber E) a).baseSet →
        ContMDiffAt I₀ 𝓘(ℝ, Ad) ∞ (fun x =>
          (trivializationAt Ad (ASDAdjoint.Fiber E) a ⟨q x, T x⟩).2) x₀ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a side U hU q p hp T M hq hM hAct x₀ hx₀ ha
  classical
  let c := q x₀
  let e := if side then E.outer else E.inner
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion G)
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  let aTriv := trivializationAt Ad (ASDAdjoint.Fiber E) a
  have hqAt := (hq x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hMAt := (hM x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hBase (x : Z) (hx : x ∈ U) : q x ∈ ep.baseSet := by
    change (q x).val ∈ e.baseSet
    rw [← hp x hx]
    let pe : UnitS3 × Completion.EndTime := ((p x).1, Completion.positiveTimeToEndTime (p x).2)
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  have hRead (x : Z) (w : E.Fiber (q x)) :
      (ep ⟨q x, w⟩).2 = ASDReference.endCoefficient E side (q x) w := by
    cases side <;> rfl
  let v (i : Fin 2) (x : Z) : TotalSpace SU2Model E.Fiber :=
    ⟨q x, frameColumn E c i (q x)⟩
  let Y (i : Fin 2) (x : Z) : SU2Model :=
    matrixOperator (M x) (ep (v i x)).2
  let Zout (i : Fin 2) (x : Z) : TotalSpace SU2Model E.Fiber :=
    ⟨q x, ep.symmL ℂ (q x) (Y i x)⟩
  let col (i : Fin 2) (x : Z) : SU2Model :=
    actualFrame E c (q x) (Zout i x).snd
  have hFrame : c ∈ frameSet E c := frameSet_self E c
  have hY (i : Fin 2) : ContMDiffAt I₀ 𝓘(ℝ, SU2Model) ∞ (Y i) x₀ := by
    have hv := ((frameColumn_smoothOn E c i _ hFrame).contMDiffAt
      ((frameSet_open E c).mem_nhds hFrame)).comp x₀ hqAt
    have hvs : v i x₀ ∈ ep.source := ep.mem_source.mpr (hBase x₀ hx₀)
    have hread := (((ep.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hvs).contMDiffAt
      (ep.open_source.mem_nhds hvs)).comp x₀ hv).snd
    exact (matrixOperator.contDiff.contMDiff.contMDiffAt.comp x₀ hMAt).clm_apply hread
  have hZout (i : Fin 2) :
      ContMDiffAt I₀ ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (Zout i) x₀ := by
    have hpt : (q x₀, Y i x₀) ∈ ep.target := ep.mem_target.mpr (hBase x₀ hx₀)
    have h := (ep.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (ep.open_target.mem_nhds hpt)
    apply (h.comp x₀ (hqAt.prodMk (hY i))).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx₀] with x hx
    change (⟨q x, ep.symmL ℂ (q x) (Y i x)⟩ : TotalSpace SU2Model E.Fiber) =
      ep.toOpenPartialHomeomorph.symm (q x, Y i x)
    rw [ep.symmL_apply (hBase x hx)]
    exact ep.mk_symm (hBase x hx) _
  have hcol (i : Fin 2) : ContMDiffAt I₀ 𝓘(ℝ, SU2Model) ∞ (col i) x₀ := by
    have hOpen := (frameSet_open E c).preimage (FiberBundle.continuous_proj SU2Model E.Fiber)
    have h := ((frameForwardTotal_smoothOn E c) (Zout i x₀) hFrame).contMDiffAt
      (hOpen.mem_nhds hFrame)
    exact (h.comp x₀ (hZout i)).snd
  let Tbase (x : Z) : Ad := recoverAdjoint (operatorFromColumns (fun i => col i x))
  have hCols : ContMDiffAt I₀ 𝓘(ℝ, Fin 2 → SU2Model) ∞ (fun x i => col i x) x₀ :=
    contMDiffAt_pi_space.mpr hcol
  have hTb : ContMDiffAt I₀ 𝓘(ℝ, Ad) ∞ Tbase x₀ :=
    recoverAdjoint.contDiff.contMDiff.contMDiffAt.comp x₀
      (operatorFromColumns.contDiff.contMDiff.contMDiffAt.comp x₀ hCols)
  have hTr := (transitionInverse_smoothAt E J c a _ hFrame ha).comp x₀ hqAt
  apply (hTr.clm_apply hTb).congr_of_eventuallyEq
  have haNear : ∀ᶠ x in 𝓝 x₀, q x ∈ aTriv.baseSet :=
    hqAt.continuousAt.preimage_mem_nhds (aTriv.open_baseSet.mem_nhds ha)
  filter_upwards [hU.mem_nhds hx₀, haNear] with x hx ha'
  have hOut (i : Fin 2) :
      (Zout i x).snd = ASDAdjoint.AdjointFiber.toEnd _ (T x) (frameColumn E c i (q x)) := by
    let A := ep.continuousLinearEquivAt ℂ (q x) (hBase x hx)
    apply A.injective
    change A (ep.symmL ℂ (q x) (Y i x)) =
      A (ASDAdjoint.AdjointFiber.toEnd _ (T x) (frameColumn E c i (q x)))
    rw [← congrFun (ep.symm_continuousLinearEquivAt_eq (hBase x hx)) (Y i x),
      A.apply_symm_apply]
    change Y i x =
      (ep ⟨q x, ASDAdjoint.AdjointFiber.toEnd _ (T x) (frameColumn E c i (q x))⟩).2
    rw [hRead]
    change matrixOperator (M x) (ep ⟨q x, frameColumn E c i (q x)⟩).2 = _
    rw [hRead]
    exact (hAct x hx _).symm
  have hRecover : Tbase x = adjointCoordinates E c (q x) (T x) := by
    let s : ASDAdjoint.Section E := Function.update (fun _ => 0) (q x) (T x)
    have h := adjointCoordinates_recover E c (q x) s
    simpa only [Tbase, col, hOut, s, Function.update_self] using h
  change (aTriv ⟨q x, T x⟩).2 = (transitionToFrame E J c a (q x)).inverse (Tbase x)
  rw [hRecover, transitionInverse_apply E J c a (q x) ha', LinearIsometryEquiv.symm_apply_apply]
  exact (aTriv.continuousLinearMapAt_apply_of_mem ℝ ha' _).symm

private theorem smooth_end_wedge_in_chart
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side))
    (R : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val)
    (W : ASDClosedGraph.TwoForm S.bundle)
    (hCut : P.CutoffConditions)
    (hRef : ∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      R.connection side r hr = S.boundary side)
    (hW : CobordismPerturbations.LiftRepresents S P V S.reference.val.val R W) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (i j : Fin 4) (x₀ : Z)
      (_hx₀ : x₀ ∈ (extChartAt (𝓡 4) a).target)
      (side : Bool) (p₀ : EndDomain)
      (_hp₀ : ASDGeometry.openEndMap (d := d) side p₀ =
        ((extChartAt (𝓡 4) a).symm x₀).val),
      ∃ (U : Set Z) (_ : IsOpen U) (_ : x₀ ∈ U)
        (p : Z → EndDomain)
        (M : Z → Matrix2),
        (∀ x ∈ U, ASDGeometry.openEndMap (d := d) side (p x) =
          ((extChartAt (𝓡 4) a).symm x).val) ∧
        ContMDiffOn I₀ (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm U ∧
        ContMDiffOn I₀ 𝓘(ℝ, Matrix2) ∞ M U ∧
        ∀ x ∈ U, ∀ z : S.bundle.Fiber ((extChartAt (𝓡 4) a).symm x),
          let q := (extChartAt (𝓡 4) a).symm x
          ASDReference.endCoefficient S.bundle side q
            (ASDAdjoint.AdjointFiber.toEnd _
              (W q ![chartFrame a x i, chartFrame a x j]) z) =
            matrixOperator (M x) (ASDReference.endCoefficient S.bundle side q z) := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a i j x₀ hx₀ side p₀ hp₀
  classical
  let c := extChartAt (𝓡 4) a
  let q := c.symm
  let f := ASDGeometry.openEndMap (d := d) side
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let F := inc ∘ q
  let U := c.target ∩ F ⁻¹' range f
  have hc : ContMDiffOn I₀ (𝓡 4) ∞ q c.target := contMDiffOn_extChartAt_symm a
  have hco : IsOpen c.target := isOpen_extChartAt_target a
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ inc := contMDiff_subtype_val (U := G.complementOpen)
  have hF := hi.comp_contMDiffOn hc
  have hEnd : IsOpen (range f) := (openEndEmbedding G side).isOpen_range
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hco hEnd
  have hx₀U : x₀ ∈ U := ⟨hx₀, ⟨p₀, hp₀⟩⟩
  obtain ⟨g, hg, hfg⟩ := end_inverse_smooth G side p₀
  let p := g ∘ F
  have hP : ContMDiffOn I₀ Completion.ambientEndModel ∞ p U :=
    hg.comp (hF.mono inter_subset_left) (fun _ hx => hx.2)
  have hpf (x : Z) (hx : x ∈ U) : f (p x) = (q x).val := hfg _ hx.2
  have hOff₀ : f p₀ ∉ range (Completion.surfaceMap d) := by
    change ASDGeometry.openEndMap (d := d) side p₀ ∉ range (Completion.surfaceMap d)
    rw [hp₀]
    exact (q x₀).property
  let B := Complement (ASDGeometry.endKnot (K := K) side)
  let b₀ : B := ASDGeometry.endBoundaryPoint G side p₀ hOff₀
  let b (x : Z) : B :=
    if h : f (p x) ∉ range (Completion.surfaceMap d) then
      ASDGeometry.endBoundaryPoint G side (p x) h else b₀
  have hOff (x : Z) (hx : x ∈ U) : f (p x) ∉ range (Completion.surfaceMap d) :=
    (hpf x hx).symm ▸ (q x).property
  have hbValue (x : Z) (hx : x ∈ U) :
      b x = ASDGeometry.endBoundaryPoint G side (p x) (hOff x hx) :=
    dite_eq_left (hOff x hx)
  have hbProj (x : Z) (hx : x ∈ U) : (b x).val = (p x).1 :=
    congrArg Subtype.val (hbValue x hx)
  have hb : ContMDiffOn I₀ (𝓡 3) ∞ b U := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff
      (complementOpen (ASDGeometry.endKnot (K := K) side)) b U x).mp
    exact ((hP x hx).fst).congr hbProj (hbProj x hx)
  let t (x : Z) : ℝ := (p x).2.val
  have ht : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ t U :=
    (contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp_contMDiffOn
      (fun x hx => (hP x hx).snd)
  let v (k : Fin 4) (x : Z) := mfderiv I₀ Completion.ambientEndModel p x (axis k)
  let vb (k : Fin 4) (x : Z) := mfderiv I₀ (𝓡 3) b x (axis k)
  let dt (k : Fin 4) (x : Z) := ASDGeometry.endTimeSign side * fderiv ℝ t x (axis k)
  have hdt (k : Fin 4) : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ (dt k) U := by
    have ht' : ContDiffOn ℝ ∞ t U := contMDiffOn_iff_contDiffOn.mp ht
    apply contMDiffOn_iff_contDiffOn.mpr
    exact (contDiffOn_const (c := ASDGeometry.endTimeSign side)).mul
      ((ht'.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  have hTime (x : Z) (hx : x ∈ U) (k : Fin 4) :
      dt k x = ASDGeometry.signedEndVelocity side (v k x) := by
    have hpAt := (hP x hx).contMDiffAt (hU.mem_nhds hx)
    have hPart := mfderiv_comp x
      ((contMDiff_subtype_val (U := Completion.positiveTimeOpen) (I := 𝓘(ℝ, ℝ))
        (n := ∞) ((p x).2)).mdifferentiableAt (by simp))
      (hpAt.snd.mdifferentiableAt (by simp))
    have hSnd := mfderiv_comp x
      (mdifferentiableAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)))
      (hpAt.mdifferentiableAt (by simp))
    rw [opens_val_mfderiv] at hPart
    rw [mfderiv_snd] at hSnd
    have hPartValue := DFunLike.congr_fun hPart (axis k)
    change mfderiv I₀ 𝓘(ℝ, ℝ) t x (axis k) =
      mfderiv I₀ 𝓘(ℝ, ℝ) (fun y => (p y).2) x (axis k) at hPartValue
    change mfderiv I₀ 𝓘(ℝ, ℝ) (fun y => (p y).2) x = _ at hSnd
    have h := hPartValue.trans (DFunLike.congr_fun hSnd (axis k))
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ t x (axis k) = (v k x).2 at h
    exact congrArg (fun r => ASDGeometry.endTimeSign side * r) h
  have hSpace (x : Z) (hx : x ∈ U) (k : Fin 4) :
      vb k x = ASDGeometry.endSpatialVector G side (p x) (hOff x hx) (v k x) := by
    have hpAt := (hP x hx).contMDiffAt (hU.mem_nhds hx)
    have hbAt := (hb x hx).contMDiffAt (hU.mem_nhds hx)
    let bv : B → UnitS3 := Subtype.val
    have hEq : bv ∘ b =ᶠ[𝓝 x] Prod.fst ∘ p :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hbProj y hy
    have hl := mfderiv_comp x
      ((contMDiff_subtype_val (U := complementOpen (ASDGeometry.endKnot (K := K) side))
        (I := 𝓡 3) (n := ∞) (b x)).mdifferentiableAt (by simp))
      (hbAt.mdifferentiableAt (by simp))
    have hr := mfderiv_comp x
      (mdifferentiableAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)))
      (hpAt.mdifferentiableAt (by simp))
    change mfderiv I₀ (𝓡 3) (bv ∘ b) x = _ at hl
    rw [opens_val_mfderiv, hEq.mfderiv_eq] at hl
    rw [mfderiv_fst] at hr
    have hlValue := DFunLike.congr_fun hl (axis k)
    change mfderiv I₀ (𝓡 3) (Prod.fst ∘ p) x (axis k) = vb k x at hlValue
    have hv := hlValue.symm.trans (DFunLike.congr_fun hr (axis k))
    unfold ASDGeometry.endSpatialVector
    rw [opens_val_mfderiv]
    have hInverse := congrArg (fun L : Model 3 →L[ℝ] Model 3 => L (v k x).1)
      (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 3))
    exact hv.trans hInverse.symm
  have hVector (x : Z) (hx : x ∈ U) (k : Fin 4) :
      ASDGeometry.endVector G side (p x) (hOff x hx) (v k x) =
        chartFrame a x k := by
    let q' := ASDGeometry.endPoint G side (p x) (hOff x hx)
    have hqe : q' = q x := Subtype.ext (hpf x hx)
    have hEq : f ∘ p =ᶠ[𝓝 x] F :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hpf y hy
    have hd₁ := mfderiv_comp x
      (((openEndImmersion G side).contMDiff (p x)).mdifferentiableAt (by simp))
      (((hP x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    change mfderiv I₀ (𝓡 4) (f ∘ p) x = _ at hd₁
    have hd₂ := mfderiv_comp x (hi.contMDiffAt.mdifferentiableAt (by simp))
      (((hc x hx.1).contMDiffAt (hco.mem_nhds hx.1)).mdifferentiableAt (by simp))
    change mfderiv I₀ (𝓡 4) F x = _ at hd₂
    rw [hEq.mfderiv_eq] at hd₁
    have hv := DFunLike.congr_fun (hd₁.symm.trans hd₂) (axis k)
    have hk : chartFrame a x k = mfderiv I₀ (𝓡 4) q x (axis k) := by
      simp only [chartFrame, q, c, axis, EuclideanSpace.basisFun_apply]
      rfl
    rw [hk]
    unfold ASDGeometry.endVector ASDGeometry.inclusionDerivativeInverse
    change (mfderiv (𝓡 4) (𝓡 4) inc q').inverse
      (mfderiv Completion.ambientEndModel (𝓡 4) f (p x) (v k x)) = _
    rw [hqe]
    exact (complementInclusionInvertible G (q x)).inverse_apply_eq.mpr hv
  let Ffixed := (V side).gradient (P.fixed side) (S.boundary side)
  let Ftransition := (V side).gradient (P.transition side) (S.boundary side)
  let gradient (k : Fin 4) (x : Z) : Matrix2 :=
    (2 * Real.pi ^ 2 : ℝ) • (P.cutoff side (t x) • Ffixed.val (b x) (vb k x)) +
    (2 * Real.pi ^ 2 : ℝ) • (P.bump side (t x) • Ftransition.val (b x) (vb k x))
  have hGrad (k : Fin 4) : ContMDiffOn I₀ 𝓘(ℝ, Matrix2) ∞ (gradient k) U := by
    have hVb := chart_derivative_smooth hU hb (axis k)
    have hF := Ffixed.property.2.comp_contMDiffOn hVb
    have hT := Ftransition.property.2.comp_contMDiffOn hVb
    have hC := ((hCut.cutoff_smooth side).contMDiff).comp_contMDiffOn ht
    have hB := ((hCut.bump_smooth side).contMDiff).comp_contMDiffOn ht
    have hScale : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ (fun _ : Z => (2 * Real.pi ^ 2 : ℝ)) U :=
      contMDiffOn_const
    exact (hScale.smul (hC.smul hF)).add (hScale.smul (hB.smul hT))
  let M (x : Z) := dt i x • gradient j x - dt j x • gradient i x
  refine ⟨U, hU, hx₀U, p, M, hpf, hc.mono inter_subset_left,
    ((hdt i).smul (hGrad j)).sub ((hdt j).smul (hGrad i)), ?_⟩
  intro x hx z
  have hqe : ASDGeometry.endPoint G side (p x) (hOff x hx) = q x := Subtype.ext (hpf x hx)
  by_cases hr : 1 < t x
  · have hAt := hW.2 side (p x) hr (hOff x hx) (v i x) (v j x)
    rw [hRef side (p x).2 hr] at hAt
    have hm (k : Fin 4) :
        gradient k x = P.normalizedGradient ν V side (t x) (S.boundary side)
          (ASDGeometry.endBoundaryPoint G side (p x) (hOff x hx))
          (ASDGeometry.endSpatialVector G side (p x) (hOff x hx) (v k x)) := by
      unfold gradient CobordismPerturbations.Data.normalizedGradient
      rw [hSpace x hx, hbValue x hx]
    rw [← hTime x hx i, ← hTime x hx j, ← hm j, ← hm i, hVector x hx i, hVector x hx j] at hAt
    change ∀ z' : S.bundle.Fiber (ASDGeometry.endPoint G side (p x) (hOff x hx)),
      ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint G side (p x) (hOff x hx))
        (ASDAdjoint.AdjointFiber.toEnd _
          (W (ASDGeometry.endPoint G side (p x) (hOff x hx))
            ![chartFrame a x i, chartFrame a x j]) z') =
        matrixOperator (M x)
          (ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint G side (p x) (hOff x hx)) z') at hAt
    rw [hqe] at hAt
    exact hAt z
  · have hActive : ¬ CobordismPerturbations.ActiveEnd S (q x) := by
      rintro ⟨other, p', hr', hp', hq'⟩
      have hparam := (OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S).2
        side other (p x) p' ((hpf x hx).trans (congrArg Subtype.val hq'))
      apply hr
      change 1 < (p x).2.val
      rw [hparam.2]
      exact hr'
    have hbump : P.bump side (t x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hr ((hCut.bump_support side h).1))
    have hzero (k : Fin 4) : gradient k x = 0 := by
      simp [gradient, hCut.cutoff_zero side (t x) (le_of_not_gt hr), hbump]
    have hM0 : M x = 0 := by simp [M, hzero]
    change ASDReference.endCoefficient S.bundle side (q x)
      (ASDAdjoint.AdjointFiber.toEnd _ (W (q x) ![chartFrame a x i, chartFrame a x j]) z) =
        matrixOperator (M x) (ASDReference.endCoefficient S.bundle side (q x) z)
    rw [hW.1 _ hActive, hM0]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    change ASDReference.endCoefficient S.bundle side (q x) 0 = _
    simp only [map_zero, zero_apply]
    exact by
      let e := if side then S.bundle.outer else S.bundle.inner
      letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
      have hbase : (q x).val ∈ e.baseSet := by
        rw [← hpf x hx]
        let pe : UnitS3 × Completion.EndTime :=
          ((p x).1, Completion.positiveTimeToEndTime (p x).2)
        cases side
        · exact S.bundle.inner_end ⟨pe, rfl⟩
        · exact S.bundle.outer_end ⟨pe, rfl⟩
      have hval : ASDReference.endCoefficient S.bundle side (q x) (0 : S.bundle.Fiber (q x)) =
          e.continuousLinearMapAt ℂ (q x).val 0 := by
        rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hbase]
        cases side <;> rfl
      exact hval.trans (map_zero _)

theorem the_original_perturbed_reference_lift_is_smooth_on_its_actual_complement :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions → P.CutoffConditions →
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (R0 : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val)
      (W0 : ASDClosedGraph.TwoForm E),
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      CobordismPerturbations.LiftRepresents S P V S.reference.val.val R0 W0 →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => (W0 q).toContinuousMultilinearMap) := by
  intro K d ν omega S P V _hGeometry hCut G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro R W hRef hW a β
  let c := extChartAt (𝓡 4) a
  let q := c.symm
  let e := trivializationAt Ad (ASDAdjoint.Fiber E) a
  let F := c.target ∩ q ⁻¹' e.baseSet
  let T (x : Z) := W (q x) (fun j => chartFrame a x (β j))
  change ContDiffOn ℝ ∞ (fun x => (e ⟨q x,T x⟩).2) F
  intro x₀ hx₀
  apply ContDiffAt.contDiffWithinAt
  by_cases hEnd : ∃ (side : Bool) (p : EndDomain),
    ASDGeometry.openEndMap (d := d) side p = (q x₀).val
  · obtain ⟨side, p₀, hp₀⟩ := hEnd
    obtain ⟨U, hU, hxU, p, M, hp, hq, hM, hAct⟩ :=
      smooth_end_wedge_in_chart S P V R W hCut hRef hW a
        (β 0) (β 1) x₀ hx₀.1 side p₀ hp₀
    have hAction (x : Z) (hx : x ∈ U) (z : E.Fiber (q x)) :
        ASDReference.endCoefficient E side (q x)
          (ASDAdjoint.AdjointFiber.toEnd _ (T x) z) =
          matrixOperator (M x) (ASDReference.endCoefficient E side (q x) z) := by
      have hβ : (fun j => chartFrame a x (β j)) =
          ![chartFrame a x (β 0), chartFrame a x (β 1)] := by
        funext j
        fin_cases j <;> rfl
      unfold T
      rw [hβ]
      exact hAct x hx z
    exact (end_coordinate_action_smooth E J a side U hU q p hp T M
      hq hM hAction x₀ hxU hx₀.2).contDiffAt
  · let Far := actualFarAmbient d false 1 ∪ actualFarAmbient d true 1
    have hFar : IsClosed Far :=
      (actualFarAmbient_isClosed d false 1 zero_lt_one).union
        (actualFarAmbient_isClosed d true 1 zero_lt_one)
    have hAway : (q x₀).val ∈ Farᶜ := by
      intro h
      rcases h with h | h
      · obtain ⟨p, _, hp⟩ := (actualFarAmbient_iff_end_coordinates d false 1
          zero_lt_one (q x₀).val).mp h
        exact hEnd ⟨false,p,hp⟩
      · obtain ⟨p, _, hp⟩ := (actualFarAmbient_iff_end_coordinates d true 1
          zero_lt_one (q x₀).val).mp h
        exact hEnd ⟨true,p,hp⟩
    have hc : ContMDiffOn I₀ (𝓡 4) ∞ q c.target := contMDiffOn_extChartAt_symm a
    have hq := (hc x₀ hx₀.1).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hx₀.1)
    have hval : ContinuousAt (fun x => (q x).val) x₀ :=
      continuous_subtype_val.continuousAt.comp hq.continuousAt
    have hNear := hval.preimage_mem_nhds (hFar.isOpen_compl.mem_nhds hAway)
    have hbNear := hq.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀.2)
    apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
    filter_upwards [hNear, hbNear] with x hx he
    have hNot : ¬ CobordismPerturbations.ActiveEnd S (q x) := by
      rintro ⟨side,p,hp,hOff,heq⟩
      have hP : (q x).val ∈ actualFarAmbient d side 1 :=
        (actualFarAmbient_iff_end_coordinates d side 1 zero_lt_one (q x).val).mpr
          ⟨p,hp.le,(congrArg Subtype.val heq).symm⟩
      apply hx
      cases side
      · exact Or.inl hP
      · exact Or.inr hP
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
    change e.continuousLinearMapAt ℝ (q x) (W (q x) _) = 0
    rw [hW.1 _ hNot]
    change e.continuousLinearMapAt ℝ (q x) (0 : ASDAdjoint.Fiber E (q x)) = 0
    exact (e.continuousLinearMapAt ℝ (q x)).map_zero

#print axioms the_original_perturbed_reference_lift_is_smooth_on_its_actual_complement

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement
