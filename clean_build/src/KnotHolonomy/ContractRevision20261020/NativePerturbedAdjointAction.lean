import KnotHolonomy.ContractRevision20261020.NativeSmoothBianchiOperators
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeAdjointProductRule

/-! The literal induced adjoint action at the SAME connection Aref+a.
Its derivative part is the originally given Dref and its perturbation is
the original fiber endomorphism commutator. This identity follows from
native connection addition, with no separately chosen induced connection. -/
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

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Native addition identifies the actual induced action at Aref+a.
The background a can be arbitrary; only the section differentiated by
the original induced-connection law is required to be genuinely smooth. -/
theorem nativePerturbedAdjoint_action
    (a : ASDAdjoint.CovariantTensor E 1)
    (T : Section E) (hT : SmoothSection E J T)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    AdjointFiber.toEnd _
      (Dref.val T q v + actualCommutator (E.Fiber q) (a q (fun _ => v)) (T q)) (s q) =
      derivativeAction E (addToConnection E Aref.val.val a) T s q v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have h := Dref.property.2 T s hT hs q v
  simp only [derivativeAction] at h
  simp only [derivativeAction, addToConnection_apply,
    originalAdjointEnd_add_apply, actualCommutator_apply, map_add]
  rw [h]
  abel

/-- The actual adjoint Cartan derivative of a genuine smooth original
one-form has smooth contractions on the ordinary complement. -/
theorem originalOneFormCartan_section_smooth
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X)
    (hY : ASDConfiguration.SmoothVectorField Y) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothSection E J (fun q => cartanDerivativeAction AdjointModel Dref.val a X Y q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hXY : ASDConfiguration.SmoothVectorField
      (_root_.VectorField.mlieBracket (𝓡 4) X Y) :=
    (smoothLieBracket (⟨X,hX⟩ : SmoothField (G := G))
      (⟨Y,hY⟩ : SmoothField (G := G))).contMDiff
  have haY : SmoothSection E J (fun q => a q (fun _ => Y q)) := by
    simpa only [oneFormLinear_apply] using
      originalOneForm_contraction_smooth E J a ha Y hY
  have haX : SmoothSection E J (fun q => a q (fun _ => X q)) := by
    simpa only [oneFormLinear_apply] using
      originalOneForm_contraction_smooth E J a ha X hX
  have haXY : SmoothSection E J
      (fun q => a q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Y q)) := by
    simpa only [oneFormLinear_apply] using
      originalOneForm_contraction_smooth E J a ha
        (_root_.VectorField.mlieBracket (𝓡 4) X Y) hXY
  have h1 := NativeAdjointCartanCurvature.originalAdjointCovariantContraction_smooth
    E J Aref Dref (fun q => a q (fun _ => Y q)) haY X hX
  have h2 := NativeAdjointCartanCurvature.originalAdjointCovariantContraction_smooth
    E J Aref Dref (fun q => a q (fun _ => X q)) haX Y hY
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun q => (⟨q,cartanDerivativeAction AdjointModel Dref.val a X Y q⟩ :
      TotalSpace AdjointModel (Fiber E)))
  simpa only [cartanDerivativeAction, oneFormLinear_apply, Pi.sub_apply] using
    (h1.sub_section h2).sub_section haXY

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
