import KnotHolonomy.ContractRevision20261020.NativePerturbedAdjointAction
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution

/-! Smoothness of the SAME curvature representing Aref+a. The existing
native Cartan polynomial identifies its contractions with the SAME Fref,
the actual Cartan derivative of a, and its actual fiber commutator. No
regularity of the supplied curvature is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeWeakCurvatureConstruction
open NativeCurvatureUniqueness NativeReferenceCurvatureFromSolution
open NativeReferenceCurvatureSmoothness

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

include Dref in
/-- Every actual curvature of the same smooth Aref+a has smooth
contractions. Its reference curvature and nonlinear terms are determined
by the original native representation, without any regularity input on F. -/
theorem originalPerturbedCurvature_contraction_smooth
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X)
    (hY : ASDConfiguration.SmoothVectorField Y) :
    SmoothSection E J (fun q => F q ![X q,Y q]) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have href : subtractCoreCurvature E J Aref Dref a ha F = Fref :=
    curvatureRepresents_unique E Aref.val.val _ _
      (subtractCoreCurvature_represents E J Aref Dref a ha F hF) hFref
  have heq : (fun q => F q ![X q,Y q]) =
      (fun q => Fref q ![X q,Y q] + cartanDerivativeAction AdjointModel Dref.val a X Y q +
        actualCommutator (E.Fiber q) (a q (fun _ => X q)) (a q (fun _ => Y q))) := by
    funext q
    have hq := congrArg (fun H : ASDClosedGraph.TwoForm E => H q ![X q,Y q]) href
    simp only [subtractCoreCurvature, ContinuousAlternatingMap.sub_apply,
      connectionCommutator_apply] at hq
    rw [nativeCartanForm_apply E J Aref Dref a ha X Y hX hY q] at hq
    simp only [Matrix.cons_fin_one] at hq
    have hvec : Matrix.vecCons (X q) (fun _ : Fin 1 => Y q) = ![X q,Y q] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec] at hq
    calc
      F q ![X q,Y q] =
          (F q ![X q,Y q] - cartanDerivativeAction AdjointModel Dref.val a X Y q -
            actualCommutator (E.Fiber q) (a q (fun _ => X q)) (a q (fun _ => Y q))) +
          cartanDerivativeAction AdjointModel Dref.val a X Y q +
            actualCommutator (E.Fiber q) (a q (fun _ => X q)) (a q (fun _ => Y q)) := by
        abel
      _ = _ := by rw [hq]
  have haX : SmoothSection E J (fun q => a q (fun _ => X q)) := by
    simpa only [oneFormLinear_apply] using originalOneForm_contraction_smooth E J a ha X hX
  have haY : SmoothSection E J (fun q => a q (fun _ => Y q)) := by
    simpa only [oneFormLinear_apply] using originalOneForm_contraction_smooth E J a ha Y hY
  have hcomm := originalAdjointCommutator_section_smooth E J
    (fun q => a q (fun _ => X q)) (fun q => a q (fun _ => Y q)) haX haY
  have hR := originalReferenceCurvature_contraction_smooth E J Aref Dref Fref hFref X Y hX hY
  have hC := originalOneFormCartan_section_smooth E J Aref Dref a ha X Y hX hY
  rw [heq]
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun q => (⟨q,Fref q ![X q,Y q] + cartanDerivativeAction AdjointModel Dref.val a X Y q +
      actualCommutator (E.Fiber q) (a q (fun _ => X q)) (a q (fun _ => Y q))⟩ :
        TotalSpace AdjointModel (Fiber E)))
  exact (hR.add_section hC).add_section hcomm

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
