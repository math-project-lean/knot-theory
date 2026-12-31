import KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open private actual_axis_ball_branch from KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart

universe u

private theorem smooth_composite_row
    {U V : Set (Model 4)} (hV : IsOpen V)
    (A : Model 4 → Model 4 →L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A V)
    (f : Model 4 → Model 4) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hmap : MapsTo f U V) :
    ContDiffOn ℝ ∞ (fun x => (A (f x)).comp (fderiv ℝ f x)) U := by
  intro x hx
  have h₁ : ContDiffAt ℝ ∞ (A ∘ f) x :=
    (hA.contDiffAt (hV.mem_nhds (hmap hx))).comp x (hf x hx)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    (hf x hx).fderiv_right (by simp)
  exact (h₁.clm_comp h₂).contDiffWithinAt

-- Keep the physical point as well as the derivative. The two covectors
-- can only be evaluated in a common fiber after identifying their bases.
private theorem scalar_on_equal_germs
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    {f g : Model 4 → P} {x : Model 4} (h : f =ᶠ[𝓝 x] g)
    (v : TangentSpace 𝓘(ℝ, Model 4) x) :
    α (f x) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f x v) =
      α (g x) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) g x v) := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [hd, ContinuousLinearMap.comp_apply]
  have hcast (p q : P) (hp : p = q) (w : TangentSpace (𝓡 4) q) :
      α p (tangentSpaceCast (𝓡 4) q p w) = α q w := by
    subst p
    rfl
  exact hcast (f x) (g x) h.eq_of_nhds _

theorem the_actual_scalar_pullback_is_smooth_at_every_regular_point_of_the_axis_chart :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ z : D, ∃ O : Set E, ∃ F : E → E →L[ℝ] ℝ,
          IsOpen O ∧ z.val ∈ O ∧ O ⊆ D ∧ ContDiffOn ℝ ∞ F O ∧
          ∀ t : D, t.val ∈ O → ∀ v : E, F t.val v = α (φ t) (j t v) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c α hα hν s C D φ j E z
  obtain ⟨e, L, hL, hzL, hLD, _, _, he, hez, _, _, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C univ isOpen_univ z (mem_univ _)
  let p := φ z
  let d := c p
  have hopen : IsOpen d.source := isOpen_extChartAt_source (I := 𝓡 4) p
  have htarget : IsOpen d.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have hzsrc : e z.val ∈ d.source := by
    rw [he z hzL]
    exact mem_extChartAt_source (I := 𝓡 4) p
  obtain ⟨O, hOsub, hO, hzO⟩ := mem_nhds_iff.mp
    (inter_mem (hL.mem_nhds hzL) (hez.continuousAt (hopen.mem_nhds hzsrc)))
  have hOL : O ⊆ L := fun _ h => (hOsub h).1
  have hOD : O ⊆ D := hOL.trans hLD
  have hsrc (x : E) (hx : x ∈ O) : e x ∈ d.source := (hOsub hx).2
  let f : E → E := d ∘ e
  have hmap : MapsTo f O d.target :=
    fun x hx => d.map_source (hsrc x hx)
  have hf (x : E) (hx : x ∈ O) : ContDiffAt ℝ ∞ f x := by
    let t : D := ⟨x,hOD hx⟩
    obtain ⟨g, J, hJ, htJ, _, _, _, hg, hgSm, _, _, _⟩ :=
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C O hO t hx
    have hsame : (e : E → P) =ᶠ[𝓝 x] g := by
      filter_upwards [hO.mem_nhds hx, hJ.mem_nhds htJ] with y hy hyJ
      let w : D := ⟨y,hOD hy⟩
      exact (he w (hOL hy)).trans (hg w hyJ).symm
    have hes : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ e x :=
      hgSm.congr_of_eventuallyEq hsame
    have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ d (e x) :=
      contMDiffAt_extChartAt' (I := 𝓡 4) (x := p) (by
        rw [← extChartAt_source (𝓡 4) p]
        exact hsrc x hx)
    exact (hd.comp x hes).contDiffAt
  let A : E → E →L[ℝ] ℝ := fun y =>
    (α (d.symm y)).comp (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) d.symm y)
  refine ⟨O, fun x => (A (f x)).comp (fderiv ℝ f x), hO, hzO, hOD,
    smooth_composite_row htarget A (hα p) f hf hmap, ?_⟩
  intro t ht v
  obtain ⟨g, J, hJ, htJ, _, _, _, hg, _, _, hgTan, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C O hO t ht
  have hsame : (d.symm ∘ f) =ᶠ[𝓝 t.val] g := by
    filter_upwards [hO.mem_nhds ht, hJ.mem_nhds htJ] with y hy hyJ
    let w : D := ⟨y,hOD hy⟩
    exact (d.left_inv (hsrc y hy)).trans
      ((he w (hOL hy)).trans (hg w hyJ).symm)
  have hd : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ d.symm (f t.val) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p (f t.val) (hmap ht)).contMDiffAt
      (htarget.mem_nhds (hmap ht))
  have hc := scalar_on_equal_germs α hsame
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val).symm v)
  have hfs : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ f t.val :=
    (hf t.val ht).contMDiffAt
  rw [mfderiv_comp_apply t.val (hd.mdifferentiableAt (by simp))
    (hfs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hgTan v, hg t htJ] at hc
  exact hc

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ z : D, ∃ O : Set E, ∃ F : E → E →L[ℝ] ℝ,
          IsOpen O ∧ z.val ∈ O ∧ O ⊆ D ∧ ContDiffOn ℝ ∞ F O ∧
          ∀ t : D, t.val ∈ O → ∀ v : E, F t.val v = α (φ t) (j t v) := the_actual_scalar_pullback_is_smooth_at_every_regular_point_of_the_axis_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart
