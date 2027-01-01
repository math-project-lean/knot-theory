import KnotHolonomy.ContractRevision20261020.PositiveWeightCovariantLeibniz

/-! Exact scalar conjugation at the original native deformation expression.
The background, actual bundle endomorphisms and LC-corrected first jet stay
fixed. This is a pointwise identity, not a replacement operator definition.
-/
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
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

private theorem adjointToEnd_add_apply (q : ASDGeometry.Complement G)
    (a b : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (a + b) s =
      ASDAdjoint.AdjointFiber.toEnd _ a s + ASDAdjoint.AdjointFiber.toEnd _ b s := rfl

private theorem adjointToEnd_smul_apply (q : ASDGeometry.Complement G)
    (r : ℝ) (a : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (r • a) s =
      r • ASDAdjoint.AdjointFiber.toEnd _ a s := by
  have h := congrArg (fun L : E.Fiber q →L[ℝ] E.Fiber q => L s)
    ((ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)).map_smul r a)
  convert h using 1 <;> rfl

private theorem adjointToEnd_apply_smul (q : ASDGeometry.Complement G)
    (a : ASDAdjoint.Fiber E q) (r : ℝ) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ a (r • s) =
      r • ASDAdjoint.AdjointFiber.toEnd _ a s := by
  exact (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) a).map_smul r s

/-- The native derivative and commutator give precisely the ordinary scalar
Leibniz correction. No derivative of the rough background is introduced. -/
theorem nativeCovariantAction_smul
    (a b : ASDAdjoint.CovariantTensor E 1)
    (phi : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q)
    (hphi : letI := G.ambientCharts; letI := G.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) phi q)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, b x ![FiberBundle.extend (Model 4) Y x]⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q) :
    ASDLinearization.covariantAction E J g Aref Dref a (fun x => phi x • b x) q X Y s =
      phi q • ASDLinearization.covariantAction E J g Aref Dref a b q X Y s +
        (letI := G.ambientCharts; letI := G.ambientManifold
          mvfderiv (𝓡 4) phi q X) • ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hj := jetAt_one_smul ASDAdjoint.AdjointModel g Dref.val b phi q ![X,Y]
    hphi (by
      simpa only [Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.cons_fin_one] using hb)
  simp only [ASDLinearization.covariantAction, ContinuousMultilinearMap.smul_apply]
  rw [hj]
  simp only [adjointToEnd_add_apply, adjointToEnd_smul_apply, adjointToEnd_apply_smul,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    Matrix.cons_fin_one]
  module

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
