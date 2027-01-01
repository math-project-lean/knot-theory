import KnotHolonomy.ContractRevision20261020.NativeJetCartan
import KnotHolonomy.ContractRevision20261020.NativeCurvatureParameter

/-! Identification of the literal native curvature variation with the
ORIGINAL covariantAction at the SAME Aref+a. The induced connection law,
actual LC-corrected jet and original Cartan curvature all enter the proof. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Two literal additions of original one-forms equal their literal sum. -/
theorem nativeAdd_add (A : E.NativeConnection)
    (a b : ASDAdjoint.CovariantTensor E 1) :
    ASDAdjoint.addToConnection E A (fun p => a p + b p) =
      ASDAdjoint.addToConnection E (ASDAdjoint.addToConnection E A a) b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext s q v
  simp only [ASDAdjoint.addToConnection_apply, ContinuousMultilinearMap.add_apply,
    originalAdjointEnd_add_apply]
  abel

/-- The actual perturbed connection applied to the actual smooth test
section and field is smooth, using only the original tensor hypotheses. -/
theorem originalPerturbedCovariantContraction_smooth
    (A : E.SmoothConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
    (X : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) :
    ASDAdjoint.SmoothOriginalSection E
      (fun q => ASDAdjoint.addToConnection E A.val a s q (X q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hA := originalCovariantContraction_smooth E A s hs X hX
  have haX := originalAdjointEnd_section_smooth E J
    (fun q => oneFormLinear a q (X q))
    (originalOneForm_contraction_smooth E J a ha X hX) s hs
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => (⟨q, ASDAdjoint.addToConnection E A.val a s q (X q)⟩ :
      TotalSpace ASDSectors.SU2Model E.Fiber))
  simpa only [ASDAdjoint.addToConnection_apply, oneFormLinear_apply, Pi.add_apply] using
    ContMDiff.add_section hA haX

variable (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The defining ORIGINAL induced-connection law identifies the actual
reference-connection variation with the same Cartan adjoint derivative. -/
theorem nativeReferenceVariation_eq_cartan
    (b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hs : ASDAdjoint.SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
    nativeConnectionVariationAction E Aref.val.val b X Y s q =
      (letI := G.ambientCharts; letI := G.ambientManifold
        letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
        ASDAdjoint.AdjointFiber.toEnd _
          (cartanDerivativeAction ASDAdjoint.AdjointModel Dref.val b X Y q) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hDX := Dref.property.2 (fun p => oneFormLinear b p (X p)) s
    (originalOneForm_contraction_smooth E J b hb X hX) hs q (Y q)
  have hDY := Dref.property.2 (fun p => oneFormLinear b p (Y p)) s
    (originalOneForm_contraction_smooth E J b hb Y hY) hs q (X q)
  simp only [ASDAdjoint.derivativeAction, oneFormLinear_apply] at hDX hDY
  simp only [nativeConnectionVariationAction, cartanDerivativeAction,
    originalAdjointEnd_sub_apply, oneFormLinear_apply]
  rw [hDY, hDX]
  abel

/-- Pure native addition algebra gives precisely the original commutator
terms at Aref+a, without differentiating the background one-form. -/
theorem nativeVariation_perturbation
    (a b : ASDAdjoint.CovariantTensor E 1)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (q : ASDGeometry.Complement G) :
    nativeConnectionVariationAction E (ASDAdjoint.addToConnection E Aref.val.val a)
      b X Y s q =
    nativeConnectionVariationAction E Aref.val.val b X Y s q +
      (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => X q))
        (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q)) (s q)) -
       ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q))
        (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => X q)) (s q))) -
      (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => Y q))
        (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q)) (s q)) -
       ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q))
        (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => Y q)) (s q))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  simp only [nativeConnectionVariationAction, ASDAdjoint.addToConnection_apply, map_add]
  abel

/-- The ORIGINAL operator's antisymmetrized covariantAction equals the
ACTUAL native curvature variation at the SAME Aref+a and on the SAME tests. -/
theorem nativeCovariantAction_antisymm_eq_nativeVariation
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hs : ASDAdjoint.SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
    ASDLinearization.covariantAction E J g Aref Dref a b q (X q) (Y q) (s q) -
      ASDLinearization.covariantAction E J g Aref Dref a b q (Y q) (X q) (s q) =
      nativeConnectionVariationAction E (ASDAdjoint.addToConnection E Aref.val.val a)
        b X Y s q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hjet := jetAt_one_antisymm_eq_cartan_of_smoothTensor
    ASDAdjoint.AdjointModel g Dref.val b hb X Y q
    ((hX q).mdifferentiableAt (by simp)) ((hY q).mdifferentiableAt (by simp))
  have hend := congrArg (fun T : ASDAdjoint.Fiber E q =>
    ASDAdjoint.AdjointFiber.toEnd _ T (s q)) hjet
  simp only [originalAdjointEnd_sub_apply] at hend
  rw [nativeVariation_perturbation E Aref a b X Y s q,
    nativeReferenceVariation_eq_cartan E J Aref Dref b hb X Y s hX hY hs q, ← hend]
  simp only [ASDLinearization.covariantAction, Matrix.cons_fin_one]
  abel

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
