import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvaturePreservesItsSameProjection

universe u

def ExpectedSameCorrectedReferenceCurvatureCommutes : Prop :=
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
          ∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            F.comp (P q) = (P q).comp F) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v)


section SameNativeCurvature

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

open private smooth_test_through from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

set_option maxHeartbeats 1500000 in
private theorem assembleSameCorrectedReferenceCurvatureCommutes
    (corrected :
      OriginalCorrectedReferencePreservesItsSameCartanGenerator.ExpectedSameCorrectedReferenceCartanGenerator.{u}) :
    ExpectedSameCorrectedReferenceCurvatureCommutes.{u} := by
  intro K disk nu omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Aref P X hProj hRank hX hPSmooth hDiff J
  obtain ⟨a0, hRead, _, hJParallel, hZero⟩ := corrected S P X hProj hRank hX hPSmooth hDiff
  let A0 := ASDAdjoint.addToConnection E Aref a0
  let _ := originalFiberSmooth E

  have hArefSmooth (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G))
      (hs : ASDAdjoint.SmoothOriginalSection E s) (hW : ASDConfiguration.SmoothVectorField W) :
      ASDAdjoint.SmoothOriginalSection E (fun q => Aref s q (W q)) := by
    have h := S.reference.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    exact (contMDiffOn_univ.mp h).clm_bundle_apply hW

  have hXSmooth (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G))
      (hs : ASDAdjoint.SmoothOriginalSection E s) (hW : ASDConfiguration.SmoothVectorField W) :
      ASDAdjoint.SmoothOriginalSection E (fun q => X q (W q) (s q)) := by
    have hEq : (fun q => X q (W q) (s q)) =
        (fun q => Aref (fun p => P p (s p)) q (W q) - P q (Aref s q (W q))) :=
      funext fun q => (hDiff s hs q (W q)).symm
    rw [hEq]
    have lhs := hArefSmooth (fun p => P p (s p)) W (hPSmooth s hs) hW
    have rhs := hPSmooth (fun p => Aref s p (W p)) (hArefSmooth s W hs hW)
    unfold ASDAdjoint.SmoothOriginalSection at lhs rhs ⊢
    exact lhs.sub_section rhs

  have hApply (s : ASDAdjoint.OriginalSection E) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q) :
      A0 s q v = Aref s q v + P q (X q v (s q)) - X q v (P q (s q)) := by
    change ASDAdjoint.addToConnection E Aref a0 s q v = _
    rw [ASDAdjoint.addToConnection_apply, hRead q v]
    change Aref s q v + (P q (X q v (s q)) - X q v (P q (s q))) = _
    abel

  have hA0Smooth (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G))
      (hs : ASDAdjoint.SmoothOriginalSection E s) (hW : ASDConfiguration.SmoothVectorField W) :
      ASDAdjoint.SmoothOriginalSection E (fun q => A0 s q (W q)) := by
    have hEq : (fun q => A0 s q (W q)) =
        (fun q => Aref s q (W q) + P q (X q (W q) (s q)) - X q (W q) (P q (s q))) :=
      funext fun q => hApply s q (W q)
    rw [hEq]
    have hNative := hArefSmooth s W hs hW
    have hPX := hPSmooth (fun p => X p (W p) (s p)) (hXSmooth s W hs hW)
    have hXP := hXSmooth (fun p => P p (s p)) W (hPSmooth s hs) hW
    unfold ASDAdjoint.SmoothOriginalSection at hNative hPX hXP ⊢
    exact (hNative.add_section hPX).sub_section hXP

  have hParallelP (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      A0 (fun p => P p (s p)) q v = P q (A0 s q v) := by
    have hPAt (x : E.Fiber q) : P q (P q x) = P q x := DFunLike.congr_fun (hProj q).2 x
    have hOff (x : E.Fiber q) : X q v (P q x) + P q (X q v x) = X q v x :=
      DFunLike.congr_fun (hX q v).2 x
    have hPX (x : E.Fiber q) : P q (X q v (P q x)) = 0 := by
      have h := hOff (P q x)
      rw [hPAt] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have hRef : Aref (fun p => P p (s p)) q v = X q v (s q) + P q (Aref s q v) :=
      (sub_eq_iff_eq_add).mp (hDiff s hs q v)
    rw [hApply (fun p => P p (s p)) q v, hApply s q v]
    simp only [map_sub, map_add, hPAt, hPX, add_zero, sub_zero]
    rw [← hOff (s q)] at hRef
    rw [hRef]
    abel

  have hNativeCurvature (U V : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
      (hU : ASDConfiguration.SmoothVectorField U) (hV : ASDConfiguration.SmoothVectorField V)
      (hs : ASDAdjoint.SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
      ASDClosedGraph.nativeCurvatureAction E A0 U V (fun p => P p (s p)) q =
        P q (ASDClosedGraph.nativeCurvatureAction E A0 U V s q) := by
    let alongU : ASDAdjoint.OriginalSection E := fun p => A0 s p (U p)
    let alongV : ASDAdjoint.OriginalSection E := fun p => A0 s p (V p)
    have hAlongU : (fun p => A0 (fun x => P x (s x)) p (U p)) =
        (fun p => P p (alongU p)) := funext fun p => hParallelP s hs p (U p)
    have hAlongV : (fun p => A0 (fun x => P x (s x)) p (V p)) =
        (fun p => P p (alongV p)) := funext fun p => hParallelP s hs p (V p)
    change A0 (fun p => A0 (fun x => P x (s x)) p (V p)) q (U q) -
        A0 (fun p => A0 (fun x => P x (s x)) p (U p)) q (V q) -
        A0 (fun x => P x (s x)) q (_root_.VectorField.mlieBracket (𝓡 4) U V q) =
      P q (A0 alongV q (U q) - A0 alongU q (V q) -
        A0 s q (_root_.VectorField.mlieBracket (𝓡 4) U V q))
    rw [hAlongV, hAlongU, hParallelP alongV (hA0Smooth s V hs hV),
      hParallelP alongU (hA0Smooth s U hs hU), hParallelP s hs, map_sub, map_sub]

  refine ⟨a0, hRead, hA0Smooth, hJParallel, ?_, hZero⟩
  intro B hB q v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨U, hU, hUq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨V, hV, hVq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  have h := hNativeCurvature U V s hU hV hs q
  rw [hB U V (fun p => P p (s p)) hU hV (hPSmooth s hs) q, hB U V s hU hV hs q,
    hUq, hVq, hv, hsq] at h
  exact h

end SameNativeCurvature

/-- Every curvature representing this exact corrected connection commutes with the same projection. -/
theorem the_same_corrected_reference_curvature_preserves_its_original_projection :
    ExpectedSameCorrectedReferenceCurvatureCommutes.{u} :=
  assembleSameCorrectedReferenceCurvatureCommutes
    OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_same_corrected_reference_connection_preserves_its_cartan_generator

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceCurvaturePreservesItsSameProjection

