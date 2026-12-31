import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffReadsItsFourSignedChartDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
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
open OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame
open OriginalThePhysicalCutoffReadsItsFourSignedChartDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection

universe u

private theorem profile_derivative
    {L : Model 4 → ℝ} {y : Model 4} (hL : DifferentiableAt ℝ L y)
    (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g (L y)) (v : Model 4) :
    fderiv ℝ (g ∘ L) y v = fderiv ℝ L y v * deriv g (L y) := by
  rw [fderiv_comp y hg hL, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]

/-- All derivatives here are ordinary derivatives on the same open window.
The equality with the first projection holds locally at each of its points. -/
private theorem height_derivatives
    (χ χ' : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hd : ∀ t, HasDerivAt χ (χ' t) t)
    (O : Set (Model 4)) (ho : IsOpen O)
    (J : Model 4 → ℝ × Model 3) (hJ : ContDiffOn ℝ ∞ J O)
    (L : Model 4 → ℝ) (hL : ∀ y ∈ O, L y = (J y).1) :
    let l := fun y => 1 - χ (L y)
    let r := fun y => χ' (L y)
    ContDiffOn ℝ ∞ L O ∧
    ∀ y ∈ O, ∀ d, fderiv ℝ L y d = (fderiv ℝ J y d).1 ∧
      fderiv ℝ l y d = -((fderiv ℝ J y d).1 * r y) ∧
      fderiv ℝ r y d = (fderiv ℝ J y d).1 * deriv χ' (L y) := by
  intro l r
  have hD : deriv χ = χ' := funext fun t => (hd t).deriv
  have hχ' : ContDiff ℝ ∞ χ' := hD ▸ (contDiff_infty_iff_deriv.mp hχ).2
  have hs : ContDiffOn ℝ ∞ L O := hJ.fst.congr hL
  refine ⟨hs,?_⟩
  intro y hy d
  have hn := ho.mem_nhds hy
  have hLd := (hs.contDiffAt hn).differentiableAt (by simp)
  have hJd := (hJ.contDiffAt hn).differentiableAt (by simp)
  have he : L =ᶠ[𝓝 y] fun a => (J a).1 := by
    filter_upwards [hn] with a ha
    exact hL a ha
  have hfirst : fderiv ℝ L y d = (fderiv ℝ J y d).1 := by
    exact DFunLike.congr_fun (he.fderiv_eq.trans (fderiv.fst hJd)) d
  let g := fun t => 1 - χ t
  have hg : HasDerivAt g (-(χ' (L y))) (L y) := (hd (L y)).const_sub 1
  refine ⟨hfirst,?_,?_⟩
  · change fderiv ℝ (g ∘ L) y d = _
    exact (profile_derivative hLd g hg.differentiableAt d).trans (by
      rw [hfirst,hg.deriv,mul_neg])
  · exact (profile_derivative hLd χ' (hχ'.differentiable (by simp) _) d).trans
      (congrArg (fun a => a * deriv χ' (L y)) hfirst)

/-- Endpoint vanishing uses the specified endpoint values of the derivative.
It does not require an open plateau around the point. -/
private theorem at_plateau
    (χ χ' : ℝ → ℝ) (L : Model 4 → ℝ) (y : Model 4)
    (J : Model 4 → ℝ × Model 3)
    (hlo : ∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0)
    (hhi : ∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) :
    let l := fun a => 1 - χ (L a)
    let r := fun a => χ' (L a)
    (∀ d, fderiv ℝ l y d = -((fderiv ℝ J y d).1 * r y)) →
    (L y ≤ 5 / 4 → l y = 1 ∧ r y = 0 ∧ fderiv ℝ l y = 0) ∧
    (7 / 4 ≤ L y → l y = 0 ∧ r y = 0 ∧ fderiv ℝ l y = 0) := by
  intro l r h
  have hz (hr : r y = 0) : fderiv ℝ l y = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    change fderiv ℝ l y d = 0
    rw [h d,hr,mul_zero,neg_zero]
  constructor
  · intro ht
    obtain ⟨hl,hr⟩ := hlo (L y) ht
    exact ⟨by unfold l; rw [hl,sub_zero],hr,hz hr⟩
  · intro ht
    obtain ⟨hl,hr⟩ := hhi (L y) ht
    exact ⟨by unfold l; rw [hl,sub_self],hr,hz hr⟩

/-- The local inverse on the cylinder and the point produced by the
differential calculation are the same. We need this before evaluating
a tensor given on physical end points instead of chart coordinates. -/
private theorem recover_cylinder
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
    (x : EndBase K e) (p : ASDGeometry.Complement G)
    (u : NativeEndCylinder K e) (hu : (c u).val = p)
    (hs : u.1 ∈ (chartAt (Model 3) x).source)
    (a : EndBase K e × Completion.PositiveTime)
    (ht : 1 < a.2.val) (ha : a.1 ∈ (chartAt (Model 3) x).source) :
    let ξ := extChartAt (𝓡 3) x
    (a.2.val, ξ a.1) = (u.2.val, ξ u.1) →
    (c (a.1,⟨a.2.val,ht⟩)).val = p := by
  intro ξ he
  have hsa : a.1 ∈ ξ.source := by
    unfold ξ
    rw [extChartAt_source]
    exact ha
  have hsu : u.1 ∈ ξ.source := by
    unfold ξ
    rw [extChartAt_source]
    exact hs
  have heq : a.1 = u.1 := ξ.injOn hsa hsu (congrArg Prod.snd he)
  have h : ((a.1,⟨a.2.val,ht⟩) : NativeEndCylinder K e) = u :=
    Prod.ext heq (Subtype.ext (congrArg Prod.fst he))
  rw [h]
  exact hu

/-- Spatial covectors are read using the inverse derivative on the chart
target. In particular they do not see the time component of the input.
The source point can differ from the centre used to define the chart. -/
private theorem spatial_covector
    {K : Representative} (e : Bool) (x p : EndBase K e)
    (hp : p ∈ (chartAt (Model 3) x).source) :
    let ξ := extChartAt (𝓡 3) x
    ∀ (β : ∀ q : EndBase K e, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
      (v : TangentSpace (𝓡 3) p) (u : ℝ × Model 3) (d : ℝ × Model 3),
      u.2 = ξ p → d.2 = mfderiv (𝓡 3) (𝓡 3) ξ p v →
      β (ξ.symm u.2) (mfderivWithin (𝓡 3) (𝓡 3) ξ.symm ξ.target u.2 d.2) = β p v := by
  intro ξ β v u d hu hd
  have hs : p ∈ ξ.source := by
    unfold ξ
    rw [extChartAt_source]
    exact hp
  have ht : ξ p ∈ ξ.target := ξ.map_source hs
  have ho : IsOpen ξ.target := isOpen_extChartAt_target (I := 𝓡 3) x
  have hi := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (x := x) hs) v
  simp only [ContinuousLinearMap.comp_apply,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hv :
      (mfderiv (𝓡 3) (𝓡 3) ξ.symm (ξ p) (mfderiv (𝓡 3) (𝓡 3) ξ p v) : Model 3) =
      (v : Model 3) := hi
  let b : EndBase K e → Model 3 → ℝ := fun q a => β q a
  change b (ξ.symm u.2) (mfderivWithin (𝓡 3) (𝓡 3) ξ.symm ξ.target u.2 d.2) = b p v
  rw [hu,hd,mfderivWithin_of_isOpen ho ht]
  exact (congrArg (b (ξ.symm (ξ p))) hv).trans
    (congrArg (fun q => b q v) (ξ.left_inv hs))

theorem signed_end_charts_read_the_physical_cutoff_in_every_direction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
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
    let ξ := extChartAt (𝓡 3) w.1
    let k := ASDGeometry.endKnot (K := K) e
    let f := fun i => (mfderiv (𝓡 4) (𝓡 4) C q (frame (c w) i) : Model 4)
    let X := fun i => (mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) w.1) w.1
      (patchedConeFrame k (ν : ℝ) 1 w.1 i) : Model 3)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let H := actualCompletedHeight disk
    let L := fun y => H (C.symm y).val
    let l := fun y => 1 - χ (L y)
    let r := fun y => χ' (L y)
    let t := w.2.val
    let σ := ASDGeometry.endTimeSign e
    let ρ := χ' t
    ∀ Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
    (∃ U ∈ 𝓝 z, ContDiffOn ℝ ∞ Z U) →
    ∃ (O : Set (Model 4)) (J : Model 4 → ℝ × Model 3),
      IsOpen O ∧ z ∈ O ∧ O ⊆ C.target ∧
      ContDiffOn ℝ ∞ J O ∧ MapsTo J O (Set.univ ×ˢ ξ.target) ∧
      ContDiffOn ℝ ∞ l O ∧ ContDiffOn ℝ ∞ Z O ∧
      J z = (t, ξ w.1) ∧
      fderiv ℝ J z (f 0) = (σ,0) ∧
      (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = (0,X i)) ∧
      H q.val = t ∧ l z = 1 - χ t ∧ r z = ρ ∧ σ ^ 2 = 1 ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ (v : TangentSpace (𝓡 3) w.1) (s : ℝ),
        let d := (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ v s) : Model 4)
        fderiv ℝ J z d = (s, mfderiv (𝓡 3) (𝓡 3) ξ w.1 v) ∧
        fderiv ℝ l z d = -(s * ρ)) ∧
      (∀ y ∈ O, ∃ a : D, 1 < a.2.val ∧ a.1 ∈ (chartAt (Model 3) w.1).source ∧
        (C.symm y).val = E (j a) ∧ J y = (a.2.val,ξ a.1) ∧
        (∃ ht : 1 < a.2.val, (c (a.1,⟨a.2.val,ht⟩)).val = C.symm y) ∧
        L y = a.2.val ∧
        ∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
          let d := (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V a v s) : Model 4)
          fderiv ℝ J y d = (s, mfderiv (𝓡 3) (𝓡 3) ξ a.1 v) ∧
          fderiv ℝ l y d = -(s * χ' a.2.val)) ∧
      (∀ (p : EndBase K e), p ∈ (chartAt (Model 3) w.1).source →
        ∀ (β : ∀ q : EndBase K e, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
          (v : TangentSpace (𝓡 3) p) (u d : ℝ × Model 3),
          u.2 = ξ p → d.2 = mfderiv (𝓡 3) (𝓡 3) ξ p v →
          β (ξ.symm u.2) (mfderivWithin (𝓡 3) (𝓡 3) ξ.symm ξ.target u.2 d.2) = β p v) ∧
      InjOn J O ∧
      (∀ y ∈ O, ∃ ht : 1 < (J y).1,
        C (c (ξ.symm (J y).2,⟨(J y).1,ht⟩)).val = y) ∧
      (∀ᶠ u in 𝓝 w, (c u).val ∈ C.source ∧ C (c u).val ∈ O ∧
        J (C (c u).val) = (u.2.val, ξ u.1)) ∧
      ContDiffOn ℝ ∞ L O ∧ ContDiffOn ℝ ∞ r O ∧
      fderiv ℝ r z (f 0) = σ * deriv χ' t ∧
      (∀ i : Fin 3, fderiv ℝ r z (f i.succ) = 0) ∧
      ∀ y ∈ O,
        1 < L y ∧ L y = (J y).1 ∧
        (∀ d, fderiv ℝ L y d = (fderiv ℝ J y d).1 ∧
          fderiv ℝ l y d = -((fderiv ℝ J y d).1 * r y) ∧
          fderiv ℝ r y d = (fderiv ℝ J y d).1 * deriv χ' (L y)) ∧
        (L y ≤ 5 / 4 → l y = 1 ∧ r y = 0 ∧ fderiv ℝ l y = 0) ∧
        (7 / 4 ≤ L y → l y = 0 ∧ r y = 0 ∧ fderiv ℝ l y = 0) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi e c G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E a₀ q C z ξ k f X V H L l r t σ ρ Z hZ
  obtain ⟨W,J,ho,hz,hsub,hJ,hmap,hval,hactual,hnear,hinj,hinv,htime,hspace,hcenter,hall⟩ :=
    ordinary_end_chart_transports_the_actual_signed_frame S hG e c frame hframe w
  obtain ⟨_,_,hprofile,_,_,_,_,hends⟩ :=
    physical_cutoff_reads_its_four_signed_chart_derivatives S hG χ χ' hχ hd hc hbox hlo hhi
  have hread := (hends e c frame hframe).1
  obtain ⟨ht,hlv,hrv,hlt,hls,hrt,hrs,hsign⟩ := hread w
  obtain ⟨_,_,hl,hr,_,_,_⟩ := hprofile q
  obtain ⟨U,hU,hZU⟩ := hZ
  let O := W ∩ interior U
  have hO : IsOpen O := ho.inter isOpen_interior
  have hzO : z ∈ O := ⟨hz,mem_interior_iff_mem_nhds.mpr hU⟩
  have hW : O ⊆ W := inter_subset_left
  have hC : O ⊆ C.target := hW.trans hsub
  have hZO : ContDiffOn ℝ ∞ Z O := hZU.mono (fun _ hy => interior_subset hy.2)
  have hJO : ContDiffOn ℝ ∞ J O := hJ.mono hW
  have hnearO : ∀ᶠ u in 𝓝 w, (c u).val ∈ C.source ∧ C (c u).val ∈ O ∧
      J (C (c u).val) = (u.2.val, ξ u.1) := by
    have hcont : Continuous (fun u => (c u).val) := continuous_subtype_val.comp c.continuous
    have hcoord : ContinuousAt (fun u => C (c u).val) w :=
      (C.continuousAt (mem_chart_source (Model 4) q)).comp hcont.continuousAt
    filter_upwards [hnear,hcoord.preimage_mem_nhds (hO.mem_nhds hzO)] with u hu hv
    exact ⟨hu.1,hv,hu.2.2⟩
  have hphys (y : Model 4) (hy : y ∈ O) :
      ∃ u : NativeEndCylinder K e, (c u).val = C.symm y ∧
        u.1 ∈ (chartAt (Model 3) w.1).source ∧
        J y = (u.2.val, ξ u.1) ∧ L y = u.2.val := by
    obtain ⟨hm,hs,hv⟩ := hactual y (hW hy)
    let u := c.symm ⟨C.symm y,hm⟩
    have he : (c u).val = C.symm y := by
      unfold u
      rw [c.apply_symm_apply]
    have hheight : L y = u.2.val := by
      change H (C.symm y).val = _
      rw [← he]
      exact (hread u).1
    exact ⟨u,he,hs,hv,hheight⟩
  have heq (y : Model 4) (hy : y ∈ O) : L y = (J y).1 := by
    obtain ⟨_,_,_,hv,hheight⟩ := hphys y hy
    exact hheight.trans (congrArg Prod.fst hv).symm
  obtain ⟨hsmooth,hder⟩ := height_derivatives χ χ' hχ hd O hO J hJO L heq
  refine ⟨O,J,hO,hzO,hC,hJO,hmap.mono_left hW,hl.mono hC,hZO,hval,htime,hspace,
    ht,hlv,hrv,hsign,hlt,hls,?_,?_,spatial_covector e w.1,hinj.mono hW,
    (fun y hy => hinv y (hW hy)),hnearO,
    hsmooth,hr.mono hC,hrt,hrs,?_⟩
  · intro v s d
    have hdJ : fderiv ℝ J z d = (s, mfderiv (𝓡 3) (𝓡 3) ξ w.1 v) := hcenter v s
    refine ⟨hdJ,?_⟩
    have hdl : fderiv ℝ l z d = -((fderiv ℝ J z d).1 * r z) := (hder z hzO d).2.1
    have hv : r z = ρ := hrv
    rw [hdl,hdJ,hv]
  · intro y hy
    obtain ⟨a,ha,hx,hE,hcoord,hvelocity⟩ := hall y (hW hy)
    obtain ⟨u,hu,hs,hju,_⟩ := hphys y hy
    have hcy := recover_cylinder G e c w.1 (C.symm y) u hu hs a ha hx
      (hcoord.symm.trans hju)
    have hheight : L y = a.2.val := (heq y hy).trans (congrArg Prod.fst hcoord)
    refine ⟨a,ha,hx,hE,hcoord,⟨ha,hcy⟩,hheight,?_⟩
    intro v s d
    have hdJ : fderiv ℝ J y d = (s, mfderiv (𝓡 3) (𝓡 3) ξ a.1 v) := hvelocity v s
    have hdl : fderiv ℝ l y d = -((fderiv ℝ J y d).1 * r y) := (hder y hy d).2.1
    have hv : r y = χ' a.2.val := congrArg χ' hheight
    exact ⟨hdJ,by rw [hdl,hdJ,hv]⟩
  · intro y hy
    obtain ⟨u,_,_,_,hu⟩ := hphys y hy
    have hgt : 1 < L y := by rw [hu]; exact u.2.property
    exact ⟨hgt,heq y hy,hder y hy,
      at_plateau χ χ' L y J hlo hhi (fun d => (hder y hy d).2.1)⟩

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
