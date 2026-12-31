import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports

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
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- Removing the surface before applying the end embedding amounts to
removing the original boundary knot, at every positive time. -/
private theorem avoids_surface (G : Completion.Geometry disk) (e : Bool)
    (a : EndBase K e × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) e (a.1.val,a.2) ∉
      range (Completion.surfaceMap disk) := by
  cases e with
  | false =>
    change (a.1.val,a.2) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    exact a.1.property
  | true =>
    change (a.1.val,a.2) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    exact a.1.property

/-- Recording the derivative here keeps the open-subtype inclusion and
the product model synchronized with the actual forward map. -/
private theorem sphere_product (K : Representative) (e : Bool) :
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val,a.2)
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ j ∧
    ∀ (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
      mfderiv Completion.ambientEndModel Completion.ambientEndModel j a (v,s) =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) := by
  intro D j
  let i : EndBase K e → UnitS3 := Subtype.val
  let projBase : D → EndBase K e := Prod.fst
  let projTime : D → Completion.PositiveTime := Prod.snd
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i :=
    contMDiff_subtype_val (I := 𝓡 3)
      (U := complementOpen (ASDGeometry.endKnot (K := K) e))
  have hprojBase : ContMDiff Completion.ambientEndModel (𝓡 3) ∞ projBase := contMDiff_fst
  have hprojTime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ projTime := contMDiff_snd
  have h₁ := hi.comp hprojBase
  refine ⟨h₁.prodMk hprojTime,?_⟩
  intro a v s
  have hp := mfderiv_prodMk ((h₁ a).mdifferentiableAt (by simp))
    ((hprojTime a).mdifferentiableAt (by simp))
  have hd := mfderiv_comp a ((hi (projBase a)).mdifferentiableAt (by simp))
    ((hprojBase a).mdifferentiableAt (by simp))
  rw [hd] at hp
  unfold projBase projTime at hp
  rw [mfderiv_fst,mfderiv_snd] at hp
  exact DFunLike.congr_fun hp (v,s)

/-- Construct the forward map on the whole open positive end. This makes
the derivative accessible on a genuine product manifold. -/
private theorem forward_map (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val,a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    ∃ F : D → ASDGeometry.Complement G,
      (∀ a, (F a).val = E (j a)) ∧
      ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D j E
  let F : D → ASDGeometry.Complement G :=
    fun a => ⟨E (j a), avoids_surface G e a⟩
  have he : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E := by
    unfold E ASDGeometry.openEndMap
    cases e
    · exact G.innerOpenEnd_immersion.contMDiff
    · exact G.outerOpenEnd_immersion.contMDiff
  have h₁ : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun a : D => a.1.val) :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := complementOpen (ASDGeometry.endKnot (K := K) e))).comp contMDiff_fst
  have h₂ : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun a : D => a.2) := contMDiff_snd
  have hj : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ j :=
    h₁.prodMk h₂
  refine ⟨F, fun _ => rfl, ?_⟩
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen F).mp
  exact he.comp hj

/-- Pull back the actual inverse to the complement. The fallback spatial
point only totalizes the function outside the image of the end. -/
private theorem inverse_map (G : Completion.Geometry disk) (e : Bool)
    (x : EndBase K e) (t : Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let D := EndBase K e × Completion.PositiveTime
    let P := ASDGeometry.Complement G
    let E := ASDGeometry.openEndMap (d := disk) e
    ∀ F : D → P, (∀ a, (F a).val = E (a.1.val,a.2)) →
    ∃ (W : Set P) (R : P → D),
      IsOpen W ∧ (∀ a, F a ∈ W) ∧ (∀ a, R (F a) = a) ∧
      (∀ p ∈ W, F (R p) = p) ∧
      ∀ p ∈ W, ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ R p := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D P E F hF
  classical
  obtain ⟨A,hA,hsrc,_,hinv⟩ :=
    original_actual_open_end_has_smooth_inverse_coordinates G e (x.val,t)
  let k := ASDGeometry.endKnot (K := K) e
  let B := complementOpen k
  let i : P → Completion.Ambient disk := Subtype.val
  let T := A.symm ∘ i
  let W : Set P := i ⁻¹' A.target ∩ (fun p => (T p).1) ⁻¹' (B : Set UnitS3)
  let s : P → EndBase K e := fun p =>
    if h : (T p).1 ∈ B then ⟨(T p).1,h⟩ else x
  let R : P → D := fun p => (s p,(T p).2)
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ i :=
    contMDiff_subtype_val (U := G.complementOpen)
  have ht (p : P) (hp : i p ∈ A.target) :
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ T p :=
    (hinv _ hp).comp p (hi p)
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hm : ContinuousAt (fun r => (T r).1) p := (ht p hp.1).continuousAt.fst
    exact inter_mem ((A.open_target.preimage hi.continuous).mem_nhds hp.1)
      (hm.preimage_mem_nhds (B.isOpen.mem_nhds hp.2))
  have hT (a : D) : T (F a) = (a.1.val,a.2) := by
    change A.symm (F a).val = _
    rw [hF a, show E (a.1.val,a.2) = A (a.1.val,a.2) from (hA _).symm]
    exact A.left_inv (by rw [hsrc]; exact mem_univ _)
  have hw (a : D) : F a ∈ W := by
    constructor
    · change (F a).val ∈ A.target
      rw [hF a, show E (a.1.val,a.2) = A (a.1.val,a.2) from (hA _).symm]
      exact A.map_source (by rw [hsrc]; exact mem_univ _)
    · change (T (F a)).1 ∈ B
      rw [hT]
      exact a.1.property
  have hs (p : P) (hp : p ∈ W) : (s p).val = (T p).1 := by
    have hb : (T p).1 ∈ B := hp.2
    simp only [s,dite_eq_left hb]
  refine ⟨W,R,ho,hw,?_,?_,?_⟩
  · intro a
    exact Prod.ext (Subtype.ext ((hs _ (hw a)).trans (congrArg Prod.fst (hT a))))
      (show (T (F a)).2 = a.2 from congrArg Prod.snd (hT a))
  · intro p hp
    apply Subtype.ext
    rw [hF]
    change E ((s p).val,(T p).2) = i p
    rw [hs p hp]
    exact (hA (T p)).symm.trans (A.right_inv hp.1)
  · intro p hp
    have hTp := ht p hp.1
    have hfst : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun r => (T r).1) p :=
      hTp.fst
    have hs' : ContMDiffAt (𝓡 4) (𝓡 3) ∞ s p := by
      apply (ContMDiffAt.subtypeVal_comp_iff B s p).mp
      apply hfst.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hp] with r hr
      exact hs r hr
    exact hs'.prodMk hTp.snd

theorem ordinary_end_chart_recovers_the_actual_cylinder_coordinates :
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
    ∃ (F : D → P) (O : Set (Model 4)) (J : Model 4 → ℝ × Model 3),
      (∀ a, (F a).val = E (j a)) ∧ F a₀ = q ∧
      ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F ∧
      ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ j ∧
      (∀ (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
        mfderiv Completion.ambientEndModel Completion.ambientEndModel j a (v,s) =
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s)) ∧
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ J O ∧ MapsTo J O (Set.univ ×ˢ χ.target) ∧
      J z = (w.2.val, χ w.1) ∧
      (∀ y ∈ O, ∃ h : C.symm y ∈ nativeEndRegion G e,
        let u := c.symm ⟨C.symm y,h⟩
        u.1 ∈ (chartAt (Model 3) w.1).source ∧
        J y = (u.2.val, χ u.1)) ∧
      (∀ᶠ u in 𝓝 w, (c u).val ∈ C.source ∧ C (c u).val ∈ O ∧
        J (C (c u).val) = (u.2.val, χ u.1)) ∧
      (∀ y ∈ O, ∃ a : D, 1 < a.2.val ∧ a.1 ∈ (chartAt (Model 3) w.1).source ∧
        F a = C.symm y ∧ C (F a) = y ∧ J y = (a.2.val, χ a.1)) ∧
      ∀ a : D, 1 < a.2.val → F a ∈ C.source → C (F a) ∈ O →
        ∀ᶠ b in 𝓝 a, F b ∈ C.source ∧ C (F b) ∈ O ∧
          J (C (F b)) = (b.2.val, χ b.1) := by
  intro K disk ν omega S _hG e c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E a₀ q C z χ
  obtain ⟨F,hF,hFd⟩ := forward_map G e
  obtain ⟨W,R,hW,hFW,hRF,hFR,hRd⟩ := inverse_map G e w.1 a₀.2 F hF
  let ι : NativeEndCylinder K e → D :=
    fun u => (u.1,⟨u.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) u.2.property⟩)
  have hphysical (u : NativeEndCylinder K e) : F (ι u) = (c u).val := by
    obtain ⟨hp,he,_⟩ := hframe u
    exact Subtype.ext ((hF (ι u)).trans (congrArg Subtype.val he))
  have h₀ : F a₀ = q := hphysical w
  let B := chartAt (Model 3) w.1
  let V : Set D := {a | 1 < a.2.val} ∩ Prod.fst ⁻¹' B.source
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (B.open_source.preimage continuous_fst)
  let T := R ∘ C.symm
  let O := C.target ∩ (C.symm ⁻¹' W ∩ T ⁻¹' V)
  let J : Model 4 → ℝ × Model 3 := fun y => ((T y).2.val,χ (T y).1)
  have hT (y : Model 4) (hy : y ∈ O) :
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ T y := by
    have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ C.symm y :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (n := ∞) (x := q)).contMDiffAt
        (C.open_target.mem_nhds hy.1)
    exact (hRd _ hy.2.1).comp y hc
  have ho : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (C.open_target.mem_nhds hy.1)
      (inter_mem ((C.symm.continuousAt hy.1).preimage_mem_nhds (hW.mem_nhds hy.2.1))
        ((hT y hy).continuousAt.preimage_mem_nhds (hV.mem_nhds hy.2.2)))
  have hq : q ∈ C.source := mem_chart_source (Model 4) q
  have hrec (a : D) (ha : F a ∈ C.source) : T (C (F a)) = a := by
    change R (C.symm (C (F a))) = a
    rw [C.left_inv ha,hRF]
  have ht₀ : T z = a₀ := by
    change T (C q) = a₀
    rw [← h₀]
    exact hrec a₀ (h₀.symm ▸ hq)
  have hz : z ∈ O := by
    refine ⟨C.map_source hq,?_,?_⟩
    · change C.symm (C q) ∈ W
      rw [C.left_inv hq,← h₀]
      exact hFW _
    · change T z ∈ V
      rw [ht₀]
      exact ⟨w.2.property,mem_chart_source (Model 3) w.1⟩
  have hj (a : D) (ha : F a ∈ C.source) :
      J (C (F a)) = (a.2.val,χ a.1) :=
    congrArg (fun b : D => (b.2.val,χ b.1)) (hrec a ha)
  have hnear : {p : P | p ∈ C.source ∧ C p ∈ O} ∈ 𝓝 q :=
    inter_mem (C.open_source.mem_nhds hq)
      ((C.continuousAt hq).preimage_mem_nhds (ho.mem_nhds hz))
  obtain ⟨hjd,hjv⟩ := sphere_product K e
  refine ⟨F,O,J,hF,h₀,hFd,hjd,hjv,ho,hz,inter_subset_left,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have hd := hT y hy
    have htime : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun r => (T r).2.val) y :=
      (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
        (U := Completion.positiveTimeOpen)).contMDiffAt.comp y hd.snd
    have hspace : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun r => χ (T r).1) y :=
      (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) (x := w.1)
        (show (T y).1 ∈ B.source from hy.2.2.2)).comp y hd.fst
    exact (htime.prodMk_space hspace).contDiffAt.contDiffWithinAt
  · intro y hy
    have hs : (T y).1 ∈ χ.source := by
      unfold χ
      rw [extChartAt_source]
      exact hy.2.2.2
    exact ⟨mem_univ _,χ.map_source hs⟩
  · exact congrArg (fun b : D => (b.2.val,χ b.1)) ht₀
  · intro y hy
    let u : NativeEndCylinder K e := ((T y).1,⟨(T y).2.val,hy.2.2.1⟩)
    have hu : (c u).val = C.symm y := (hphysical u).symm.trans (hFR _ hy.2.1)
    have hm : C.symm y ∈ nativeEndRegion G e := hu ▸ (c u).property
    have hu' : c.symm ⟨C.symm y,hm⟩ = u := by
      have hv : (⟨C.symm y,hm⟩ : nativeEndRegion G e) = c u := Subtype.ext hu.symm
      rw [hv,c.symm_apply_apply]
    refine ⟨hm,?_⟩
    dsimp only
    rw [hu']
    exact ⟨hy.2.2.2,rfl⟩
  · have hc : Continuous (fun u => (c u).val) := continuous_subtype_val.comp c.continuous
    filter_upwards [(hc.tendsto w).eventually hnear] with u hu
    refine ⟨hu.1,hu.2,?_⟩
    rw [← hphysical u]
    exact hj (ι u) (by rw [hphysical]; exact hu.1)
  · intro y hy
    have hf : F (T y) = C.symm y := hFR _ hy.2.1
    exact ⟨T y,hy.2.2.1,hy.2.2.2,hf,(congrArg C hf).trans (C.right_inv hy.1),rfl⟩
  · intro a _ha hs ho'
    have hn : {p : P | p ∈ C.source ∧ C p ∈ O} ∈ 𝓝 (F a) :=
      inter_mem (C.open_source.mem_nhds hs)
        ((C.continuousAt hs).preimage_mem_nhds (ho.mem_nhds ho'))
    filter_upwards [(hFd.continuous.tendsto a).eventually hn] with b hb
    exact ⟨hb.1,hb.2,hj b hb.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates
