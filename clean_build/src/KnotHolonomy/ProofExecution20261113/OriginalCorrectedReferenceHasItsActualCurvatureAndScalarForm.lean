import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsActualSmoothAdjointTensor
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvatureHasItsActualScalarForm

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsActualCurvatureAndScalarForm

universe u

def ExpectedSameCorrectedReferenceHasItsActualCurvatureAndScalarForm : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let adj := S.adjoint
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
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
      ∃ (a0 : ASDAdjoint.CovariantTensor E 1) (A : ASDConfiguration.SmoothSU2Connection E)
        (Fref B : ASDClosedGraph.TwoForm E),
        let A0 := ASDAdjoint.addToConnection E Aref a0
        A.val.val = A0 ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 ∧
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        (∀ (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G)),
          ASDAdjoint.SmoothOriginalSection E s → ASDConfiguration.SmoothVectorField W →
          ASDAdjoint.SmoothOriginalSection E (fun q => A0 s q (W q))) ∧
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, A0 (fun p => J p (s p)) q v = J q (A0 s q v)) ∧
        ASDClosedGraph.CurvatureRepresents E Aref Fref ∧
        ASDClosedGraph.CurvatureRepresents E A0 B ∧
        (∀ B' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A0 B' → B' = B) ∧
        (∀ (U V : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
          ASDConfiguration.SmoothVectorField U →
          ASDConfiguration.SmoothVectorField V →
          ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
            let tU := a0 q ![U q]
            let tV := a0 q ![V q]
            let dt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a0 1 q ![U q,V q] -
              CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a0 1 q ![V q,U q]
            ASDAdjoint.AdjointFiber.toEnd _ (B q ![U q,V q]) (s q) =
              ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![U q,V q]) (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ tU (ASDAdjoint.AdjointFiber.toEnd _ tV (s q)) -
                ASDAdjoint.AdjointFiber.toEnd _ tV (ASDAdjoint.AdjointFiber.toEnd _ tU (s q))) ∧
        (∃! b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          ∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
            F = (b q v : ℂ) • J q) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v)


/-- The same correction yields the actual native curvature and its unique
real scalar form, with the literal reference and first-jet formula. -/
theorem the_same_corrected_reference_has_its_actual_curvature_and_scalar_form :
    ExpectedSameCorrectedReferenceHasItsActualCurvatureAndScalarForm.{u} := by
  unfold ExpectedSameCorrectedReferenceHasItsActualCurvatureAndScalarForm
  intro K disk nu omega S G E adj g Aref D
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := adj.fiberBundle
  let _ := adj.vectorBundle
  let _ := adj.smoothBundle
  intro P X hProj hRank hNormal hPSmooth hDiff J
  obtain ⟨aSmooth, hSmoothRead, hSmooth⟩ :=
    OriginalCorrectedReferenceHasItsActualSmoothAdjointTensor.the_same_corrected_reference_has_its_actual_smooth_adjoint_correction
      S P X hProj hRank hNormal hPSmooth hDiff
  obtain ⟨a0, hRead, hAction, hParallel, hScalar, hZero⟩ :=
    OriginalCorrectedReferenceCurvatureHasItsActualScalarForm.the_same_corrected_reference_curvature_has_its_actual_scalar_form
      S P X hProj hRank hNormal hPSmooth hDiff
  have hSame : aSmooth = a0 := by
    funext q
    apply DFunLike.ext
    intro v
    have hv : v = fun _ => v 0 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
    rw [hv]
    exact Subtype.ext ((hSmoothRead q (v 0)).trans (hRead q (v 0)).symm)
  have ha : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 := hSame ▸ hSmooth
  obtain ⟨A, Fref, B, hA, hFref, hB, hBUnique, hJets⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature
      S a0 ha
  exact ⟨a0, A, Fref, B, hA, ha, hRead, hAction, hParallel, hFref, hB, hBUnique,
    hJets, hScalar B hB, hZero⟩


end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsActualCurvatureAndScalarForm

