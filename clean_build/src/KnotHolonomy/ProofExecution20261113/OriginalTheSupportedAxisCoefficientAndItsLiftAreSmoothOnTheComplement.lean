import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators Classical InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement

universe u

private theorem smooth_pairing
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let ad := ASDAdjoint.AdjointModel
    ∀ (q : P) (a b : ∀ x : P, ASDAdjoint.Fiber S.bundle x),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, a x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun x => (⟨x, b x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => ⟪a x,b x⟫_ℝ) q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro P ad q a b ha hb
  let t := trivializationAt ad (ASDAdjoint.Fiber S.bundle) q
  have hq : q ∈ t.baseSet := mem_baseSet_trivializationAt _ _ q
  rw [Bundle.contMDiffAt_section (IB := 𝓡 4) (E := ASDAdjoint.Fiber S.bundle) q] at ha hb
  have hp := (contDiff_inner (𝕜 := ℝ) (E := ad) (n := ∞)).comp_contMDiffAt
    (ha.prodMk_space hb)
  apply hp.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hq] with x hx
  exact (same_original_anchored_adjoint_coordinates_preserve_inner
    S q x hx (a x) (b x)).symm

theorem the_supported_axis_coefficient_and_its_lift_are_smooth_on_the_complement :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let ad := ASDAdjoint.AdjointModel
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
        (F : ASDClosedGraph.TwoForm S.bundle) (φ η ξ : P → ℝ)
        (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η →
      (∀ q v, γ q v = -(φ q * (η q ^ 2 * ξ q)) * ⟪j q 0,F q v⟫_ℝ) →
      let H := fun q : P => ((γ q).smulRight (j q 0)).toContinuousMultilinearMap
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x,W x]) q) ∧
      CovariantSobolev.SmoothTensor ad H ∧
      IsCompact (tsupport η) ∧
      ∀ q ∉ tsupport η, γ q = 0 ∧ H q = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro ad VF smooth good j F φ η ξ γ hj hF hφ hη hξ hc hγ H
  have hs : ∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x,W x]) q := by
    intro q V W hV hW
    have hp := smooth_pairing S q (fun x => j x 0) (fun x => F x ![V x,W x])
      (hj q) (hF q V W hV hW)
    have hw := ((hφ q).mul (((hη q).mul (hη q)).mul (hξ q))).neg
    apply (hw.mul hp).congr_of_eventuallyEq
    filter_upwards with x
    change γ x ![V x,W x] =
      -(φ x * (η x * η x * ξ x)) * ⟪j x 0,F x ![V x,W x]⟫_ℝ
    rw [hγ x ![V x,W x], pow_two]
  refine ⟨hs, ?_, hc, ?_⟩
  · apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
      S.bundle S.adjoint H).mpr
    intro U hU Y hY q hq
    have he := hs q (Y 0) (Y 1)
      ((hY 0 q hq).contMDiffAt (hU.mem_nhds hq))
      ((hY 1 q hq).contMDiffAt (hU.mem_nhds hq))
    apply ContMDiffAt.contMDiffWithinAt
    apply (he.smul_section (hj q)).congr_of_eventuallyEq
    filter_upwards with x
    have hv : (fun i => Y i x) = ![Y 0 x,Y 1 x] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun v => (⟨x, H x v⟩ :
      TotalSpace ad (ASDAdjoint.Fiber S.bundle))) hv
  · intro q hq
    have he : η q = 0 := (notMem_tsupport_iff_eventuallyEq.mp hq).self_of_nhds
    have hz : γ q = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp [hγ q v, he]
    refine ⟨hz, ?_⟩
    apply ContinuousMultilinearMap.ext
    intro v
    change γ q v • j q 0 = 0
    simp [hz]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let ad := ASDAdjoint.AdjointModel
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
          (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
      ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
        (F : ASDClosedGraph.TwoForm S.bundle) (φ η ξ : P → ℝ)
        (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η →
      (∀ q v, γ q v = -(φ q * (η q ^ 2 * ξ q)) * ⟪j q 0,F q v⟫_ℝ) →
      let H := fun q : P => ((γ q).smulRight (j q 0)).toContinuousMultilinearMap
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x,W x]) q) ∧
      CovariantSobolev.SmoothTensor ad H ∧
      IsCompact (tsupport η) ∧
      ∀ q ∉ tsupport η, γ q = 0 ∧ H q = 0 := the_supported_axis_coefficient_and_its_lift_are_smooth_on_the_complement.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement
