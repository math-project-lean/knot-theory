import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvaturePreservesItsSameProjection
import KnotHolonomy.ProofExecution20261113.OriginalCartanCurvatureHasItsActualScalarTrace

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvatureHasItsActualScalarForm

universe u

def ExpectedSameCorrectedReferenceCurvatureHasItsScalarForm : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Aref := S.reference.val.val
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) →
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q)) →
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      ∃ a0 : ASDAdjoint.CovariantTensor E 1,
        let A0 := ASDAdjoint.addToConnection E Aref a0
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        (∀ (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G)),
          ASDAdjoint.SmoothOriginalSection E s → ASDConfiguration.SmoothVectorField W →
          ASDAdjoint.SmoothOriginalSection E (fun q => A0 s q (W q))) ∧
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, A0 (fun p => J p (s p)) q v = J q (A0 s q v)) ∧
        (∀ B : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A0 B →
          ∃! b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
            ∀ q v,
              let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
              b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
              F = (b q v : ℂ) • J q) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v)


private theorem assembleSameCorrectedCurvatureScalarForm
    (corrected :
      OriginalCorrectedReferenceCurvaturePreservesItsSameProjection.ExpectedSameCorrectedReferenceCurvatureCommutes.{u})
    (scalar : OriginalCartanCurvatureHasItsActualScalarTrace.ExpectedActualAdjointTwoFormHasItsScalarTrace.{u}) :
    ExpectedSameCorrectedReferenceCurvatureHasItsScalarForm.{u} := by
  intro K disk nu omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Aref P X hProj hRank hX hPSmooth hDiff J
  obtain ⟨a0, hRead, hSmooth, hJParallel, hComm, hZero⟩ :=
    corrected S P X hProj hRank hX hPSmooth hDiff
  refine ⟨a0, hRead, hSmooth, hJParallel, ?_, hZero⟩
  intro B hB
  obtain ⟨b, hb, hUnique⟩ := scalar S P B hProj hRank (hComm B hB)
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  exact hUnique b' (fun q v => (hb' q v).2)

/-- The curvature of the same corrected reference has its unique real scalar two-form. -/
theorem the_same_corrected_reference_curvature_has_its_actual_scalar_form :
    ExpectedSameCorrectedReferenceCurvatureHasItsScalarForm.{u} :=
  assembleSameCorrectedCurvatureScalarForm
    OriginalCorrectedReferenceCurvaturePreservesItsSameProjection.the_same_corrected_reference_curvature_preserves_its_original_projection
    OriginalCartanCurvatureHasItsActualScalarTrace.the_actual_cartan_adjoint_two_form_has_its_unique_scalar_trace

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvatureHasItsActualScalarForm

