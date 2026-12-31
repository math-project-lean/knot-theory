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

namespace KnotHolonomy.ProofExecution20261113.OriginalAnyLinearMapPreservingThePhysicalProjectionIntertwinesTheTrueCoverTangent

universe u

private theorem read_equal_germs
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (U : ∀ p : P, TangentSpace (𝓡 4) p)
    {f g : Model 4 → P} {x : Model 4} (h : f =ᶠ[𝓝 x] g)
    (v : TangentSpace 𝓘(ℝ, Model 4) x) :
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f x v = U (f x) ↔
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) g x v = U (g x)) := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [hd, ContinuousLinearMap.comp_apply]
  have hcast (p q : P) (hp : p = q) (w : TangentSpace (𝓡 4) q) :
      (tangentSpaceCast (𝓡 4) q p w = U p ↔ w = U q) := by
    subst p
    rfl
  exact hcast (f x) (g x) h.eq_of_nhds _

private theorem read_linear_precomposition
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (U : ∀ p : P, TangentSpace (𝓡 4) p)
    {f g : Model 4 → P} {x : Model 4}
    (A : Model 4 →L[ℝ] Model 4) (h : f =ᶠ[𝓝 x] (g ∘ A))
    (hg : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ g (A x))
    (v : Model 4) :
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = U (f x) ↔
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) g (A x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (A x)).symm (A v)) = U (g (A x))) := by
  have ha : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ A x :=
    A.contDiff.contDiffAt.contMDiffAt
  have hc := read_equal_germs U h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, A.fderiv] at hc
  exact hc

theorem any_linear_map_preserving_the_physical_projection_intertwines_the_true_cover_tangent :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ L : E ≃ₗᵢ[ℝ] E,
          (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
          ∀ z w : D, w.val = L z.val → ∀ v : E, ∀ U : ∀ p : P, TangentSpace (𝓡 4) p,
            (j z v = U (φ z) ↔ j w (L v) = U (φ w)) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν s C D φ j E L hL z w hw v U
  obtain ⟨e, H, hH, hzH, hHD, _, _, he, _, _, hdz, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C univ isOpen_univ z (mem_univ _)
  obtain ⟨g, J, hJ, hwJ, _, _, _, hg, hgs, _, hdw, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C univ isOpen_univ w (mem_univ _)
  let A : E →L[ℝ] E := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hx : A z.val = w.val := hw.symm
  have hxJ : A z.val ∈ J := hx.symm ▸ hwJ
  have hsame : (e : E → P) =ᶠ[𝓝 z.val] (g ∘ A) := by
    filter_upwards [hH.mem_nhds hzH,
      A.continuous.continuousAt.eventually_mem (hJ.mem_nhds hxJ)] with y hy hyJ
    let t : D := ⟨y, hHD hy⟩
    obtain ⟨q, hq, hφ⟩ := hL t
    have hqy : q.val = A y := hq
    have hqJ : q.val ∈ J := hqy.symm ▸ hyJ
    change e t.val = g (A y)
    rw [← hqy, he t hy, hg q hqJ]
    exact hφ.symm
  have hdiff : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ g (A z.val) := by
    rw [hx]
    exact hgs
  have hr := read_linear_precomposition U A hsame hdiff v
  rw [hx, hdz v, hdw (A v), he z hzH, hg w hwJ] at hr
  exact hr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        ∀ L : E ≃ₗᵢ[ℝ] E,
          (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
          ∀ z w : D, w.val = L z.val → ∀ v : E, ∀ U : ∀ p : P, TangentSpace (𝓡 4) p,
            (j z v = U (φ z) ↔ j w (L v) = U (φ w)) := any_linear_map_preserving_the_physical_projection_intertwines_the_true_cover_tangent.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnyLinearMapPreservingThePhysicalProjectionIntertwinesTheTrueCoverTangent
