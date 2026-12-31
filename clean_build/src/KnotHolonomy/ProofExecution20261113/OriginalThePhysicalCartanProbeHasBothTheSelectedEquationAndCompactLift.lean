import KnotHolonomy.ProofExecution20261113.OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement
import KnotHolonomy.ProofExecution20261113.OriginalTheCompactScalarLoadIsForcedOnEveryActualPhysicalFiber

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

open OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement
open OriginalTheCompactScalarLoadIsForcedOnEveryActualPhysicalFiber

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCartanProbeHasBothTheSelectedEquationAndCompactLift

universe u

theorem the_physical_cartan_probe_has_both_the_selected_equation_and_compact_lift :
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
        (F : ASDClosedGraph.TwoForm S.bundle) (φ η ξ : P → ℝ),
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η →
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      ∀ I : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
      (∀ᵐ q ∂μ,
        SU2HilbertTrace.toMatrix (I q (j q 0)) * SU2HilbertTrace.toMatrix (I q (j q 0)) = -1 ∧
        ∀ b, ⟪I q (j q 0),I q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) →
      ∃ γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        (let H := fun q : P => ((γ q).smulRight (j q 0)).toContinuousMultilinearMap
         (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
           ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x,W x]) q) ∧
         CovariantSobolev.SmoothTensor ad H ∧
         IsCompact (tsupport η) ∧
         ∀ q ∉ tsupport η, γ q = 0 ∧ H q = 0) ∧
        ∀ᵐ q ∂μ,
          let j₀ := I q (j q 0)
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
          let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
          ∀ x w, γ q ![x,w] • j₀ =
            -(φ q * (η q ^ 2 * ξ q)) • (I q (F q ![x,w]) - Q (I q (F q ![x,w]))) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro ad VF smooth good j F φ η ξ hj hF hφ hη hξ hc
  let _ : MeasurableSpace P := borel P
  intro μ I hI
  let _ : ∀ q : P, NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model 4))
  let _ : ∀ q : P, NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (Model 4))
  obtain ⟨γ, hγ, _, _, he⟩ :=
    the_compact_scalar_load_is_forced_on_every_actual_physical_fiber
      P μ (fun q : P => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle)
      I (fun q => j q 0) F φ η ξ hI
  exact ⟨γ, the_supported_axis_coefficient_and_its_lift_are_smooth_on_the_complement
    S j F φ η ξ γ hj hF hφ hη hξ hc hγ, he⟩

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
        (F : ASDClosedGraph.TwoForm S.bundle) (φ η ξ : P → ℝ),
      (∀ q : P, good (fun x => j x 0) q) →
      (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
        good (fun x => F x ![V x,W x]) q) →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ξ →
      HasCompactSupport η →
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      ∀ I : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
      (∀ᵐ q ∂μ,
        SU2HilbertTrace.toMatrix (I q (j q 0)) * SU2HilbertTrace.toMatrix (I q (j q 0)) = -1 ∧
        ∀ b, ⟪I q (j q 0),I q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) →
      ∃ γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        (let H := fun q : P => ((γ q).smulRight (j q 0)).toContinuousMultilinearMap
         (∀ q : P, ∀ V W : VF, smooth V q → smooth W q →
           ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x,W x]) q) ∧
         CovariantSobolev.SmoothTensor ad H ∧
         IsCompact (tsupport η) ∧
         ∀ q ∉ tsupport η, γ q = 0 ∧ H q = 0) ∧
        ∀ᵐ q ∂μ,
          let j₀ := I q (j q 0)
          let C := fun (b c : SU2HilbertTrace.HilbertSU2) =>
            SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual b) c
          let K := fun b : SU2HilbertTrace.HilbertSU2 => (1 / 2 : ℝ) • C j₀ b
          let Q := fun b : SU2HilbertTrace.HilbertSU2 => -K (K b)
          ∀ x w, γ q ![x,w] • j₀ =
            -(φ q * (η q ^ 2 * ξ q)) • (I q (F q ![x,w]) - Q (I q (F q ![x,w]))) := the_physical_cartan_probe_has_both_the_selected_equation_and_compact_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCartanProbeHasBothTheSelectedEquationAndCompactLift
