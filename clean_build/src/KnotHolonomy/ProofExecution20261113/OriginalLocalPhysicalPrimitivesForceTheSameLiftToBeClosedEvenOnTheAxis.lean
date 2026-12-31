import KnotHolonomy.ProofExecution20261113.OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall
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

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_off_axis_source_eq)

open private dense_normal_nonzero from KnotHolonomy.ProofExecution20261113.OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall
open private actual_axis_ball_branch from KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPrimitivesForceTheSameLiftToBeClosedEvenOnTheAxis

universe u

private theorem extend_symmetry
    (W : Set (Model 4)) (hW : IsOpen W)
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (ha : ContDiffOn ℝ ∞ a W)
    (h : ∀ x ∈ W, ASDGeometry.normalProjection x ≠ 0 →
      ∀ v w : Model 4, fderiv ℝ a x v w = fderiv ℝ a x w v) :
    ∀ x ∈ W, ∀ v w : Model 4, fderiv ℝ a x v w = fderiv ℝ a x w v := by
  intro x hx v w
  have hd := (ha.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hx)
  have hc (u t : Model 4) : ContinuousAt (fun y => fderiv ℝ a y u t) x :=
    (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
  by_contra hne
  have hN : {y | fderiv ℝ a y v w ≠ fderiv ℝ a y w v} ∈ 𝓝 x :=
    ((hc v w).ne_iff_eventually_ne (hc w v)).mp hne
  obtain ⟨y, hn, hy, hbad⟩ :=
    dense_normal_nonzero.inter_nhds_nonempty (inter_mem (hW.mem_nhds hx) hN)
  exact hbad (h y hy hn v w)

theorem local_physical_primitives_force_the_same_lift_to_be_closed_even_on_the_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    ∀ s : Completion.Surface disk,
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, W ⊆ U → ContDiffOn ℝ ∞ a W →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α hLoc s C U D φ j E x₀ r₁ _hr₁ W a hWU ha hRead
  have hW : IsOpen W := Metric.isOpen_ball
  have hOff : D = U ∩ {y | ASDGeometry.normalProjection y ≠ 0} :=
    original_off_axis_source_eq ν C
  refine extend_symmetry W hW a ha ?_
  intro x hx hn v w
  have hxD : x ∈ D := by
    rw [hOff]
    exact ⟨hWU hx, hn⟩
  let z : D := ⟨x, hxD⟩
  obtain ⟨V, f, hV, hzV, hf⟩ := hLoc (φ z)
  obtain ⟨e, L, hL, hzL, hLD, hLW, _, he, heSm, _, _, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C W hW z hx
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
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C W hW t (hLW hy)
    -- Compare the scalar germs before differentiating, so that the
    -- tangent formula is required only at the center of each branch.
    have hSame : (f ∘ e) =ᶠ[𝓝 y] (f ∘ g) := by
      filter_upwards [hL.mem_nhds hy, hJ.mem_nhds htJ] with b hb hbJ
      let p : D := ⟨b, hLD hb⟩
      exact congrArg f ((he p hb).trans (hg p hbJ).symm)
    have htV : φ t ∈ V := by
      have hePoint : e t.val = φ t := he t hy
      rw [← hePoint]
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
    exact hc.trans (hRead t (hLW hy) u).symm
  rw [← hGerm.fderiv_eq]
  exact hSmooth.isSymmSndFDerivAt (by simp) v w

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    ∀ s : Completion.Surface disk,
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, W ⊆ U → ContDiffOn ℝ ∞ a W →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∀ x ∈ W, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v := local_physical_primitives_force_the_same_lift_to_be_closed_even_on_the_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPrimitivesForceTheSameLiftToBeClosedEvenOnTheAxis
