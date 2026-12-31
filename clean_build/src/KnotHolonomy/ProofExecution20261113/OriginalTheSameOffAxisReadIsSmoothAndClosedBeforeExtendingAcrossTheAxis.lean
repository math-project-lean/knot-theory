import KnotHolonomy.ProofExecution20261113.OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart
import KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric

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

open MeasureTheory

open private actual_axis_ball_branch from KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive
open private component_ibp from KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOffAxisReadIsSmoothAndClosedBeforeExtendingAcrossTheAxis

universe u

private theorem weak_rows_of_symmetry
    {D : Set (Model 4)} {a : Model 4 → Model 4 →L[ℝ] ℝ}
    (hD : IsOpen D) (ha : ContDiffOn ℝ ∞ a D)
    (hsym : ∀ x ∈ D, ∀ v w : Model 4, fderiv ℝ a x v w = fderiv ℝ a x w v)
    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ D) (v w : Model 4) :
    (∫ z, a z w * fderiv ℝ f z v) = (∫ z, a z v * fderiv ℝ f z w) := by
  apply neg_injective
  rw [← component_ibp hD ha hf hc hs v w, ← component_ibp hD ha hf hc hs w v]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport f
  · exact congrArg (fun r : ℝ => f z * r) (hsym z (hs hz) v w)
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem the_same_off_axis_read_is_smooth_and_closed_before_extending_across_the_axis :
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
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0
        let b := EuclideanSpace.basisFun (Fin 4) ℝ
        IsOpen (D : Set E) ∧ ContDiffOn ℝ ∞ a D ∧
        (∀ x ∈ D, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
          ∀ i k : Fin 4, (∫ z, a z (b k) * fderiv ℝ f z (b i)) =
            (∫ z, a z (b i) * fderiv ℝ f z (b k)) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c α hα hLoc hν s C D φ j E a b
  have hRead (t : D) (v : E) : a t.val v = α (φ t) (j t v) := by
    simp only [a, dite_eq_left t.property, ContinuousLinearMap.comp_apply]
    rfl
  have hlocal (x : E) (hx : x ∈ D) : D ∈ 𝓝 x ∧ ContDiffAt ℝ ∞ a x := by
    obtain ⟨O, F, hO, hxO, hOD, hF, hrow⟩ :=
      OriginalTheActualScalarPullbackIsSmoothAtEveryRegularPointOfTheAxisChart.the_actual_scalar_pullback_is_smooth_at_every_regular_point_of_the_axis_chart.{u}
        S α hα hν s ⟨x,hx⟩
    refine ⟨mem_of_superset (hO.mem_nhds hxO) hOD, ?_⟩
    apply ((hF x hxO).contDiffAt (hO.mem_nhds hxO)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hxO] with y hy
    let t : D := ⟨y,hOD hy⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (hRead t v).trans (hrow t hy v).symm
  have hD : IsOpen (D : Set E) := isOpen_iff_mem_nhds.mpr fun x hx => (hlocal x hx).1
  have ha : ContDiffOn ℝ ∞ a D := fun x hx => (hlocal x hx).2.contDiffWithinAt
  have hsym : ∀ x ∈ D, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v := by
    intro x hxD v w
    let z : D := ⟨x, hxD⟩
    obtain ⟨V, f, hV, hzV, hf⟩ := hLoc (φ z)
    obtain ⟨e, L, hL, hzL, hLD, hLW, _, he, heSm, _, _, _⟩ :=
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C univ isOpen_univ z (mem_univ _)
    have hxV : e z.val ∈ V := by
      rw [he z hzL]
      exact hzV
    have hSmooth : ContDiffAt ℝ ∞ (f ∘ e) x :=
      ((hf (e x) hxV).1.comp x heSm).contDiffAt
    have hEV : ∀ᶠ y in 𝓝 x, e y ∈ V :=
      heSm.continuousAt.eventually_mem (hV.mem_nhds hxV)
    have hGerm : fderiv ℝ (f ∘ e) =ᶠ[𝓝 x] a := by
      filter_upwards [hL.mem_nhds hzL, hEV] with y hy hyV
      let t : D := ⟨y, hLD hy⟩
      obtain ⟨g, J, hJ, htJ, _, _, _, hg, hgSm, _, hgTan, _⟩ :=
        actual_axis_ball_branch G (Nat.ne_of_gt hν) C univ isOpen_univ t (hLW hy)
      -- Compare the scalar germs before differentiating, so that the
      -- tangent formula is required only at the center of each branch.
      have hSame : (f ∘ e) =ᶠ[𝓝 y] (f ∘ g) := by
        filter_upwards [hL.mem_nhds hy, hJ.mem_nhds htJ] with b hb hbJ
        let p : D := ⟨b, hLD hb⟩
        exact congrArg f ((he p hb).trans (hg p hbJ).symm)
      have htV : φ t ∈ V := by
        have ht : e t.val = φ t := he t hy
        rw [← ht]
        exact hyV
      have hPoint : g t.val = φ t := hg t htJ
      have hDiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f (g t.val) := by
        rw [hPoint]
        exact (hf (φ t) htV).1.mdifferentiableAt (by simp)
      rw [hSame.fderiv_eq]
      apply ContinuousLinearMap.ext
      intro u
      have hc := mfderiv_comp_apply t.val hDiff (hgSm.mdifferentiableAt (by simp))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val).symm u)
      rw [mfderiv_eq_fderiv, hgTan u, hPoint, (hf (φ t) htV).2] at hc
      exact hc.trans (hRead t u).symm
    rw [← hGerm.fderiv_eq]
    exact hSmooth.isSymmSndFDerivAt (by simp) v w
  refine ⟨hD, ha, hsym, ?_⟩
  intro f hf hc hs i k
  exact weak_rows_of_symmetry hD ha hsym f hf hc hs (b i) (b k)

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
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0
        let b := EuclideanSpace.basisFun (Fin 4) ℝ
        IsOpen (D : Set E) ∧ ContDiffOn ℝ ∞ a D ∧
        (∀ x ∈ D, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
          ∀ i k : Fin 4, (∫ z, a z (b k) * fderiv ℝ f z (b i)) =
            (∫ z, a z (b i) * fderiv ℝ f z (b k)) := the_same_off_axis_read_is_smooth_and_closed_before_extending_across_the_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOffAxisReadIsSmoothAndClosedBeforeExtendingAcrossTheAxis
