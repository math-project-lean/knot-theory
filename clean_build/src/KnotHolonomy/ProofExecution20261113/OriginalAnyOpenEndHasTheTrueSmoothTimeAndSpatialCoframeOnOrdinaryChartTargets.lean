import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private smooth_open_immersion_inverse openEndEmbedding openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
set_option maxHeartbeats 637000000
set_option maxRecDepth 130000
set_option synthInstance.maxHeartbeats 5300000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalAnyOpenEndHasTheTrueSmoothTimeAndSpatialCoframeOnOrdinaryChartTargets

universe u

open private complementInclusionInvertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

private abbrev Z := Model 4
private abbrev EndDomain := UnitS3 × Completion.PositiveTime
private abbrev I₀ := 𝓘(ℝ, Z)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem opens_val_mfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (Subtype.val : U → M)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x.val ((extChartAt I x).symm v).val = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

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
  let := G.ambientCharts
  let := G.ambientManifold
  let : Nonempty EndDomain := ⟨p₀⟩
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

theorem each_open_end_recovers_the_full_time_and_all_velocity_components_of_the_actual_chart_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let U := {p : P | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    IsOpen U ∧
    ∀ a ∈ U, (ν : ℝ) ≠ 0 →
      let χ := extChartAt (𝓡 4) a
      let D := χ.target ∩ χ.symm ⁻¹' U
      IsOpen D ∧ χ a ∈ D ∧
      ∃ (r : Model 4 → Completion.PositiveTime) (y : Model 4 → Z)
        (h : Fin 4 → Model 4 → ℝ) (c : Fin 4 → Fin 3 → Model 4 → ℝ),
        ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) ∞ r D ∧
        ContDiffOn ℝ ∞ (fun z => (r z).val) D ∧
        ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 3) ∞ y D ∧
        (∀ k, ContDiffOn ℝ ∞ (h k) D) ∧ (∀ k i, ContDiffOn ℝ ∞ (c k i) D) ∧
        ∀ z ∈ D, χ.symm z = endSlice S.completion side (r z) (y z) ∧
          ∀ k : Fin 4,
          let p := sliceParameter side (r z) (y z)
          let hp := slice_off_axis S.completion side (r z) (y z)
          ∃ v : TangentSpace Completion.ambientEndModel p,
            ASDGeometry.endVector S.completion side p hp v = chartFrame a z k ∧
            ASDGeometry.signedEndVelocity side v = h k z ∧
            ASDGeometry.endSpatialVector S.completion side p hp v =
              ∑ i : Fin 3, c k i z • patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 (y z) i := by
  intro K d ν omega S side
  let G := S.completion
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  classical
  let B := Complement (ASDGeometry.endKnot (K := K) side)
  let W := {a : ASDGeometry.Complement G | ∃ r : Completion.PositiveTime, ∃ x : B,
    a = endSlice G side r x}
  let f := ASDGeometry.openEndMap (d := d) side
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hW : W = inc ⁻¹' range f := by
    ext a
    constructor
    · rintro ⟨r, x, rfl⟩
      exact ⟨sliceParameter side r x, rfl⟩
    · rintro ⟨p, hp⟩
      have ho : f p ∉ range (Completion.surfaceMap d) := by
        rw [hp]
        exact a.property
      exact ⟨p.2, ASDGeometry.endBoundaryPoint G side p ho, Subtype.ext hp.symm⟩
  have hEnd : IsOpen (range f) := (openEndEmbedding G side).isOpen_range
  have hwOpen : IsOpen W := by
    rw [hW]
    exact hEnd.preimage continuous_subtype_val
  refine ⟨hwOpen, ?_⟩
  intro a ha hν
  obtain ⟨p₀, hp₀⟩ := (show a ∈ inc ⁻¹' range f from hW ▸ (show a ∈ W from ha))
  let c := extChartAt (𝓡 4) a
  let q := c.symm
  let F := inc ∘ q
  let U := c.target ∩ F ⁻¹' range f
  have hc : ContMDiffOn I₀ (𝓡 4) ∞ q c.target := contMDiffOn_extChartAt_symm a
  have hco : IsOpen c.target := isOpen_extChartAt_target a
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ inc := contMDiff_subtype_val (U := G.complementOpen)
  have hF := hi.comp_contMDiffOn hc
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hco hEnd
  have hD : c.target ∩ q ⁻¹' W = U :=
    congrArg (fun A => c.target ∩ q ⁻¹' A) hW
  have hOpen : IsOpen (c.target ∩ q ⁻¹' W) := hD.symm ▸ hU
  have haD : c a ∈ c.target ∩ q ⁻¹' W := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change c.symm (c a) ∈ W
    rw [c.left_inv (mem_extChartAt_source a)]
    exact ha
  refine ⟨hOpen, haD, ?_⟩
  obtain ⟨g, hg, hfg⟩ := end_inverse_smooth G side p₀
  let pRaw := g ∘ F
  have hRaw : ContMDiffOn I₀ Completion.ambientEndModel ∞ pRaw U :=
    hg.comp (hF.mono inter_subset_left) (fun _ hx => hx.2)
  have hRawEq (x : Z) (hx : x ∈ U) : f (pRaw x) = (q x).val := hfg _ hx.2
  have hOff₀ : f p₀ ∉ range (Completion.surfaceMap d) := by
    rw [hp₀]
    exact a.property
  let b₀ : B := ASDGeometry.endBoundaryPoint G side p₀ hOff₀
  let b (x : Z) : B :=
    if h : f (pRaw x) ∉ range (Completion.surfaceMap d) then
      ASDGeometry.endBoundaryPoint G side (pRaw x) h else b₀
  have hOff (x : Z) (hx : x ∈ U) : f (pRaw x) ∉ range (Completion.surfaceMap d) :=
    (hRawEq x hx).symm ▸ (q x).property
  have hbValue (x : Z) (hx : x ∈ U) :
      b x = ASDGeometry.endBoundaryPoint G side (pRaw x) (hOff x hx) :=
    dite_eq_left (hOff x hx)
  have hbProj (x : Z) (hx : x ∈ U) : (b x).val = (pRaw x).1 :=
    congrArg Subtype.val (hbValue x hx)
  have hb : ContMDiffOn I₀ (𝓡 3) ∞ b U := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff
      (complementOpen (ASDGeometry.endKnot (K := K) side)) b U x).mp
    exact ((hRaw x hx).fst).congr hbProj (hbProj x hx)
  let r (x : Z) := (pRaw x).2
  let p (x : Z) := sliceParameter side (r x) (b x)
  have hpEq (x : Z) (hx : x ∈ U) : p x = pRaw x :=
    Prod.ext (hbProj x hx) rfl
  have hP : ContMDiffOn I₀ Completion.ambientEndModel ∞ p U := hRaw.congr hpEq
  have hpf (x : Z) (hx : x ∈ U) : f (p x) = (q x).val := by
    rw [hpEq x hx]
    exact hRawEq x hx
  have hOffSlice (x : Z) (_hx : x ∈ U) : f (p x) ∉ range (Completion.surfaceMap d) :=
    slice_off_axis G side (r x) (b x)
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
      vb k x = ASDGeometry.endSpatialVector G side (p x) (hOffSlice x hx) (v k x) := by
    have hpAt := (hP x hx).contMDiffAt (hU.mem_nhds hx)
    have hbAt := (hb x hx).contMDiffAt (hU.mem_nhds hx)
    let bv : B → UnitS3 := Subtype.val
    have hEq : bv ∘ b =ᶠ[𝓝 x] Prod.fst ∘ p :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y _ => rfl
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
      ASDGeometry.endVector G side (p x) (hOffSlice x hx) (v k x) =
        chartFrame a x k := by
    let q' := ASDGeometry.endPoint G side (p x) (hOffSlice x hx)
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
  let coeff (k : Fin 4) (i : Fin 3) (x : Z) :=
    patchedConeCoframe (ASDGeometry.endKnot (K := K) side) (ν : ℝ) 1 (b x) i (vb k x)
  have hCoeff (k : Fin 4) (i : Fin 3) : ContDiffOn ℝ ∞ (coeff k i) U :=
    contMDiffOn_iff_contDiffOn.mp
      ((patchedConeCoframe_contMDiff (ASDGeometry.endKnot (K := K) side) hν 1 i).comp_contMDiffOn
        (chart_derivative_smooth hU hb (axis k)))
  refine ⟨r, b, dt, coeff, ?_⟩
  have hsub : c.target ∩ q ⁻¹' W ⊆ U := hD.subset
  refine ⟨fun x hx => ((hRaw.mono hsub) x hx).snd,
    (contMDiffOn_iff_contDiffOn.mp ht).mono hsub, hb.mono hsub,
    fun k => (contMDiffOn_iff_contDiffOn.mp (hdt k)).mono hsub,
    fun k i => (hCoeff k i).mono hsub, ?_⟩
  intro x hx
  have hu := hsub hx
  refine ⟨Subtype.ext (hpf x hu).symm, ?_⟩
  intro k
  exact ⟨v k x, hVector x hu k, (hTime x hu k).symm,
    (hSpace x hu k).symm.trans
      (patchedConeFrame_expansion (ASDGeometry.endKnot (K := K) side) hν 1 (b x) (vb k x)).symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalAnyOpenEndHasTheTrueSmoothTimeAndSpatialCoframeOnOrdinaryChartTargets
