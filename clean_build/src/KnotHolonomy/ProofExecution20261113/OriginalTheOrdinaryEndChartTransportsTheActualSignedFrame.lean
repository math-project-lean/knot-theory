import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- Compute the two scalar/product projections separately, so the final
derivative really uses the normed-space model on the target. -/
private theorem product_chain (K : Representative) (e : Bool)
    (x : EndBase K e) (a : EndBase K e × Completion.PositiveTime)
    (hx : a.1 ∈ (chartAt (Model 3) x).source)
    (H : EndBase K e × Completion.PositiveTime → Model 4)
    (hH : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ H a)
    (J : Model 4 → ℝ × Model 3) (hJ : ContDiffAt ℝ ∞ J (H a)) :
    let χ := extChartAt (𝓡 3) x
    (∀ᶠ b in 𝓝 a, J (H b) = (b.2.val,χ b.1)) →
    ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
      fderiv ℝ J (H a)
        (mfderiv Completion.ambientEndModel (𝓡 4) H a (v,s)) =
        (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v) := by
  intro χ hread v s
  let D := EndBase K e × Completion.PositiveTime
  let projBase : D → EndBase K e := Prod.fst
  let projTime : D → Completion.PositiveTime := Prod.snd
  let i : Completion.PositiveTime → ℝ := Subtype.val
  let T := fun y => (J y).1
  let B := fun y => (J y).2
  let dH := mfderiv Completion.ambientEndModel (𝓡 4) H a
  have hHd := hH.mdifferentiableAt (by simp)
  have hJd := hJ.differentiableAt (by simp)
  have hprojTime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ projTime := contMDiff_snd
  have hprojBase : ContMDiff Completion.ambientEndModel (𝓡 3) ∞ projBase := contMDiff_fst
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ i :=
    contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)
  have hχ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ χ (projBase a) :=
    contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) (x := x) hx
  have hT : T ∘ H =ᶠ[𝓝 a] i ∘ projTime := by
    filter_upwards [hread] with b hb
    exact congrArg Prod.fst hb
  have hB : B ∘ H =ᶠ[𝓝 a] χ ∘ projBase := by
    filter_upwards [hread] with b hb
    exact congrArg Prod.snd hb
  have htime : (fderiv ℝ J (H a) (dH (v,s))).1 = s := by
    have ht : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ T (H a) := hJ.fst.contMDiffAt
    have he := hT.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,ℝ))
    have hl := mfderiv_comp a (ht.mdifferentiableAt (by simp)) hHd
    have hr := mfderiv_comp a ((hi (projTime a)).mdifferentiableAt (by simp))
      ((hprojTime a).mdifferentiableAt (by simp))
    have hid : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) i (projTime a) = ContinuousLinearMap.id ℝ ℝ :=
      actual_open_subtype_inclusion_derivative Completion.positiveTimeOpen (projTime a)
    rw [hl,hr,hid,mfderiv_eq_fderiv] at he
    unfold T projTime at he
    rw [fderiv.fst hJd,mfderiv_snd] at he
    exact DFunLike.congr_fun he (v,s)
  have hspace : (fderiv ℝ J (H a) (dH (v,s))).2 =
      (mfderiv (𝓡 3) (𝓡 3) χ a.1 v : Model 3) := by
    have hb : ContMDiffAt (𝓡 4) (𝓡 3) ∞ B (H a) := hJ.snd.contMDiffAt
    have he := hB.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 3)
    have hl := mfderiv_comp a (hb.mdifferentiableAt (by simp)) hHd
    have hr := mfderiv_comp a (hχ.mdifferentiableAt (by simp))
      ((hprojBase a).mdifferentiableAt (by simp))
    rw [hl,hr,mfderiv_eq_fderiv] at he
    unfold B projBase at he
    rw [fderiv.snd hJd,mfderiv_fst] at he
    exact DFunLike.congr_fun he (v,s)
  exact Prod.ext htime hspace

/-- Compare the two composites into the ambient completion. Both sides
are evaluated in the same four-dimensional vector space. -/
private theorem forward_velocity (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let P := ASDGeometry.Complement G
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val,a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    ∀ F : D → P, (∀ a, (F a).val = E (j a)) →
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F →
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ j →
    ∀ (a : D) (r : TangentSpace Completion.ambientEndModel a),
      (mfderiv Completion.ambientEndModel (𝓡 4) F a r : Model 4) =
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel j a r) : Model 4) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D P j E F hF hFd hj a r
  let i : P → Completion.Ambient disk := Subtype.val
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ i :=
    contMDiff_subtype_val (U := G.complementOpen)
  have he : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E := by
    unfold E ASDGeometry.openEndMap
    cases e
    · exact G.innerOpenEnd_immersion.contMDiff
    · exact G.outerOpenEnd_immersion.contMDiff
  have h : i ∘ F =ᶠ[𝓝 a] E ∘ j := Eventually.of_forall hF
  have hd := h.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  have hl := mfderiv_comp a ((hi (F a)).mdifferentiableAt (by simp))
    ((hFd a).mdifferentiableAt (by simp))
  have hr := mfderiv_comp a ((he (j a)).mdifferentiableAt (by simp))
    ((hj a).mdifferentiableAt (by simp))
  have hid : mfderiv (𝓡 4) (𝓡 4) i (F a) = ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G (F a)
  rw [hl,hr,hid] at hd
  exact DFunLike.congr_fun hd r

/-- Local chain rule with an explicit ambient vector as input. The
physical base point is independent of its representation as F a. -/
private theorem chart_velocity (G : Completion.Geometry disk) (e : Bool)
    (x : EndBase K e) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let P := ASDGeometry.Complement G
    let C := chartAt (Model 4) q
    let χ := extChartAt (𝓡 3) x
    ∀ (F : D → P) (J : Model 4 → ℝ × Model 3) (a : D) (p : P),
      ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F →
      F a = p → p ∈ C.source → a.1 ∈ (chartAt (Model 3) x).source →
      ContDiffAt ℝ ∞ J (C p) →
      (∀ᶠ b in 𝓝 a, J (C (F b)) = (b.2.val,χ b.1)) →
      ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ) (V : Model 4),
        (mfderiv Completion.ambientEndModel (𝓡 4) F a (v,s) : Model 4) = V →
        fderiv ℝ J (C p) (mfderiv (𝓡 4) (𝓡 4) C p V) =
          (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D P C χ F J a p hF hp hs hx hd hg v s V hv
  subst p
  subst V
  have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ C (F a) :=
    (contMDiffOn_chart (I := 𝓡 4) (n := ∞) (x := q)).contMDiffAt
      (C.open_source.mem_nhds hs)
  have hH := hc.comp a (hF a)
  have h := product_chain K e x a hx (C ∘ F) hH J hd hg v s
  have hcomp := mfderiv_comp a (hc.mdifferentiableAt (by simp))
    ((hF a).mdifferentiableAt (by simp))
  rw [hcomp] at h
  exact h

/-- The same coordinates distinguish physical points on the whole
window. In particular their first component remains above the native
cut and the inverse spatial chart recovers the actual end base. -/
private theorem recover_on_window (G : Completion.Geometry disk) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
    (w : NativeEndCylinder K e) :
    letI := G.ambientCharts
    let C := chartAt (Model 4) (c w).val
    let χ := extChartAt (𝓡 3) w.1
    ∀ (O : Set (Model 4)) (J : Model 4 → ℝ × Model 3), O ⊆ C.target →
      (∀ y ∈ O, ∃ h : C.symm y ∈ nativeEndRegion G e,
        let u := c.symm ⟨C.symm y,h⟩
        u.1 ∈ (chartAt (Model 3) w.1).source ∧ J y = (u.2.val,χ u.1)) →
      InjOn J O ∧
      ∀ y ∈ O, ∃ ht : 1 < (J y).1,
        C (c (χ.symm (J y).2,⟨(J y).1,ht⟩)).val = y := by
  let _ := G.ambientCharts
  intro C χ O J hsub hread
  have hr (y : Model 4) (hy : y ∈ O) :
      ∃ ht : 1 < (J y).1, C (c (χ.symm (J y).2,⟨(J y).1,ht⟩)).val = y := by
    obtain ⟨h,hs,hv⟩ := hread y hy
    let u := c.symm ⟨C.symm y,h⟩
    have hsrc : u.1 ∈ χ.source := by
      unfold χ
      rw [extChartAt_source]
      exact hs
    have hχ : χ.symm (J y).2 = u.1 :=
      (congrArg χ.symm (congrArg Prod.snd hv)).trans (χ.left_inv hsrc)
    have ht : (J y).1 = u.2.val := congrArg Prod.fst hv
    have hgt : 1 < (J y).1 := ht.symm ▸ u.2.property
    have he : ((χ.symm (J y).2,⟨(J y).1,hgt⟩) : NativeEndCylinder K e) = u :=
      Prod.ext hχ (Subtype.ext ht)
    refine ⟨hgt,?_⟩
    rw [he]
    unfold u
    rw [c.apply_symm_apply]
    exact C.right_inv (hsub hy)
  refine ⟨?_,hr⟩
  intro y hy b hb h
  obtain ⟨ht,he⟩ := hr y hy
  obtain ⟨ht',he'⟩ := hr b hb
  have eq : ((χ.symm (J y).2,⟨(J y).1,ht⟩) : NativeEndCylinder K e) =
      (χ.symm (J b).2,⟨(J b).1,ht'⟩) :=
    Prod.ext (congrArg χ.symm (congrArg Prod.snd h)) (Subtype.ext (congrArg Prod.fst h))
  rw [eq] at he
  exact he.symm.trans he'

theorem ordinary_end_chart_transports_the_actual_signed_frame :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let χ := extChartAt (𝓡 3) w.1
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let X := fun i => (mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) w.1) w.1
      (patchedConeFrame k (ν : ℝ) 1 w.1 i) : Model 3)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    ∃ (O : Set (Model 4)) (J : Model 4 → ℝ × Model 3),
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ J O ∧ MapsTo J O (Set.univ ×ˢ χ.target) ∧
      J z = (w.2.val, χ w.1) ∧
      (∀ y ∈ O, ∃ h : C.symm y ∈ nativeEndRegion G e,
        let u := c.symm ⟨C.symm y,h⟩
        u.1 ∈ (chartAt (Model 3) w.1).source ∧
        J y = (u.2.val, χ u.1)) ∧
      (∀ᶠ u in 𝓝 w, (c u).val ∈ C.source ∧ C (c u).val ∈ O ∧
        J (C (c u).val) = (u.2.val, χ u.1)) ∧
      InjOn J O ∧
      (∀ y ∈ O, ∃ ht : 1 < (J y).1,
        C (c (χ.symm (J y).2,⟨(J y).1,ht⟩)).val = y) ∧
      fderiv ℝ J z (f 0) = (ASDGeometry.endTimeSign e,0) ∧
      (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = (0,X i)) ∧
      (∀ (v : TangentSpace (𝓡 3) w.1) (s : ℝ),
        fderiv ℝ J z (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ v s)) =
          (s, mfderiv (𝓡 3) (𝓡 3) χ w.1 v)) ∧
      ∀ y ∈ O, ∃ a : D, 1 < a.2.val ∧ a.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j a) ∧ J y = (a.2.val,χ a.1) ∧
        ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
          fderiv ℝ J y (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V a v s)) =
            (s, mfderiv (𝓡 3) (𝓡 3) χ a.1 v) := by
  intro K disk ν omega S hG e c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E a₀ q C z χ k f X V
  obtain ⟨F,O,J,hF,h₀,hFd,hjd,hjv,ho,hz,hsub,hJ,hmap,hval,hactual,hnear,hcover,hgerm⟩ :=
    ordinary_end_chart_recovers_the_actual_cylinder_coordinates S hG e c frame hframe w
  have hV (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) :
      (mfderiv Completion.ambientEndModel (𝓡 4) F a (v,s) : Model 4) = V a v s := by
    have h := forward_velocity G e F hF hFd hjd a (v,s)
    rw [hjv a v s] at h
    exact h
  have htransport (a : D) (p : P) (ha : F a = p) (ht : 1 < a.2.val)
      (hx : a.1 ∈ (chartAt (Model 3) w.1).source)
      (hs : p ∈ C.source) (hy : C p ∈ O) :
      ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
        fderiv ℝ J (C p) (mfderiv (𝓡 4) (𝓡 4) C p (V a v s)) =
          (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v) := by
    have hd := hJ.contDiffAt (ho.mem_nhds hy)
    have hg := hgerm a ht (by rw [ha]; exact hs) (by rw [ha]; exact hy)
    have hr : ∀ᶠ b in 𝓝 a, J (C (F b)) = (b.2.val,χ b.1) :=
      hg.mono (fun _ h => h.2.2)
    intro v s
    exact chart_velocity G e w.1 q F J a p hFd ha hs hx hd hr v s (V a v s) (hV a v s)
  have hq : q ∈ C.source := mem_chart_source (Model 4) q
  have hcenter := htransport a₀ q h₀ w.2.property (mem_chart_source (Model 3) w.1) hq hz
  obtain ⟨hinj,hinv⟩ := recover_on_window G e c w O J hsub hactual
  refine ⟨O,J,ho,hz,hsub,hJ,hmap,hval,hactual,hnear,hinj,hinv,?_,?_,hcenter,?_⟩
  · have ht : (frame (c w) 0 : Model 4) = V a₀ 0 (ASDGeometry.endTimeSign e) := by
      obtain ⟨hp,_,hv⟩ := hframe w
      let p := j a₀
      let r : TangentSpace Completion.ambientEndModel p := (0,ASDGeometry.endTimeSign e)
      have hu : (frame (c w) 0 : Model 4) =
          (ASDGeometry.endVector G e p hp r : Model 4) := eq_of_heq (hv 0)
      have hi := original_complement_inclusion_inverse_is_identity G
        (ASDGeometry.endPoint G e p hp)
        (mfderiv Completion.ambientEndModel (𝓡 4) E p r)
      have hzero : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3)
          a₀.1 0 = 0 := map_zero _
      unfold V
      rw [hzero]
      exact hu.trans hi
    let d := fun b : Model 4 => fderiv ℝ J z (mfderiv (𝓡 4) (𝓡 4) C q b)
    have hd := (congrArg d ht).trans (hcenter 0 (ASDGeometry.endTimeSign e))
    rw [map_zero] at hd
    exact hd
  · intro i
    let v := patchedConeFrame k (ν : ℝ) 1 w.1 i
    have hs : (frame (c w) i.succ : Model 4) = V a₀ v 0 := by
      obtain ⟨hp,_,hv⟩ := hframe w
      let p := j a₀
      let r : TangentSpace Completion.ambientEndModel p :=
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) w.1 v,0)
      have hu : (frame (c w) i.succ : Model 4) =
          (ASDGeometry.endVector G e p hp r : Model 4) := eq_of_heq (hv i.succ)
      exact hu.trans (original_complement_inclusion_inverse_is_identity G
        (ASDGeometry.endPoint G e p hp)
        (mfderiv Completion.ambientEndModel (𝓡 4) E p r))
    let d := fun b : Model 4 => fderiv ℝ J z (mfderiv (𝓡 4) (𝓡 4) C q b)
    exact (congrArg d hs).trans (hcenter v 0)
  · intro y hy
    obtain ⟨a,ht,hx,ha,_,hread⟩ := hcover y hy
    have he : (C.symm y).val = E (j a) :=
      (congrArg Subtype.val ha).symm.trans (hF a)
    have hs : C.symm y ∈ C.source := C.map_target (hsub hy)
    have hcy : C (C.symm y) = y := C.right_inv (hsub hy)
    have hd := htransport a (C.symm y) ha ht hx hs (by rw [hcy]; exact hy)
    rw [hcy] at hd
    exact ⟨a,ht,hx,he,hread,hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let χ := extChartAt (𝓡 3) w.1
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let X := fun i => (mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) w.1) w.1
      (patchedConeFrame k (ν : ℝ) 1 w.1 i) : Model 3)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    ∃ (O : Set (Model 4)) (J : Model 4 → ℝ × Model 3),
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ J O ∧ MapsTo J O (Set.univ ×ˢ χ.target) ∧
      J z = (w.2.val, χ w.1) ∧
      (∀ y ∈ O, ∃ h : C.symm y ∈ nativeEndRegion G e,
        let u := c.symm ⟨C.symm y,h⟩
        u.1 ∈ (chartAt (Model 3) w.1).source ∧
        J y = (u.2.val, χ u.1)) ∧
      (∀ᶠ u in 𝓝 w, (c u).val ∈ C.source ∧ C (c u).val ∈ O ∧
        J (C (c u).val) = (u.2.val, χ u.1)) ∧
      InjOn J O ∧
      (∀ y ∈ O, ∃ ht : 1 < (J y).1,
        C (c (χ.symm (J y).2,⟨(J y).1,ht⟩)).val = y) ∧
      fderiv ℝ J z (f 0) = (ASDGeometry.endTimeSign e,0) ∧
      (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = (0,X i)) ∧
      (∀ (v : TangentSpace (𝓡 3) w.1) (s : ℝ),
        fderiv ℝ J z (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ v s)) =
          (s, mfderiv (𝓡 3) (𝓡 3) χ w.1 v)) ∧
      ∀ y ∈ O, ∃ a : D, 1 < a.2.val ∧ a.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j a) ∧ J y = (a.2.val,χ a.1) ∧
        ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
          fderiv ℝ J y (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V a v s)) =
            (s, mfderiv (𝓡 3) (𝓡 3) χ a.1 v) := ordinary_end_chart_transports_the_actual_signed_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame
