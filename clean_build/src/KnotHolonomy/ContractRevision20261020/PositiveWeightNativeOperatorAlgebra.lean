import KnotHolonomy.ContractRevision20261020.PositiveWeightCoreAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeConjugation

/-!
Real linearity in the variation of the literal original native deformation
expressions. The rough background is fixed and not differentiated. First-jet
additivity is used only on genuinely smooth actual variation tensors.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Additivity of the actual first-order covariant expression in its
variation, on the same background, fiber, directions and test vector. -/
theorem nativeCovariantAction_add_input
    (a b c : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (hc : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    ASDLinearization.covariantAction E J g Aref Dref a (fun x => b x + c x) q X Y s =
      ASDLinearization.covariantAction E J g Aref Dref a b q X Y s +
      ASDLinearization.covariantAction E J g Aref Dref a c q X Y s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  simp only [ASDLinearization.covariantAction,
    jetAt_one_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val b c hb hc,
    ContinuousMultilinearMap.add_apply, nativeAdjointToEnd_add_apply, map_add]
  abel

theorem nativeCovariantAction_smul_input
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (c : ℝ) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    ASDLinearization.covariantAction E J g Aref Dref a (fun x => c • b x) q X Y s =
      c • ASDLinearization.covariantAction E J g Aref Dref a b q X Y s := by
  simpa [mvfderiv] using nativeCovariantAction_smul_of_smoothTensor E J g Aref Dref
    a b hb (fun _ => c) q X Y s mdifferentiableAt_const

theorem nativeNegativeCodifferentialAction_add_input
    (a b c : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (hc : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    ASDLinearization.negativeCodifferentialAction E J g Aref Dref a (fun x => b x + c x) q s =
      ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s +
      ASDLinearization.negativeCodifferentialAction E J g Aref Dref a c q s := by
  simp only [ASDLinearization.negativeCodifferentialAction,
    nativeCovariantAction_add_input E J g Aref Dref a b c hb hc,
    smul_add, Finset.sum_add_distrib]

theorem nativeNegativeCodifferentialAction_smul_input
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (c : ℝ) (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    ASDLinearization.negativeCodifferentialAction E J g Aref Dref a (fun x => c • b x) q s =
      c • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s := by
  simp only [ASDLinearization.negativeCodifferentialAction,
    nativeCovariantAction_smul_input E J g Aref Dref a b hb c,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm c]

variable (mu : ASDGeometry.VolumeMeasure G)

/-- The sum uses a single actual alternating form F+H for the summed
variation, retaining the actual a.e. original exterior equation. -/
theorem nativeExteriorDerivativeRepresents_add_input
    (a b c : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (hc : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c)
    (F H : ASDClosedGraph.TwoForm E)
    (hF : ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a b F)
    (hH : ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a c H) :
    ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a
      (fun x => b x + c x) (fun x => F x + H x) := by
  filter_upwards [hF, hH] with q hFq hHq
  intro X Y s
  simp only [ContinuousAlternatingMap.add_apply, nativeAdjointToEnd_add_apply,
    hFq, hHq, nativeCovariantAction_add_input E J g Aref Dref a b c hb hc]
  abel

theorem nativeExteriorDerivativeRepresents_smul_input
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (c : ℝ) (F : ASDClosedGraph.TwoForm E)
    (hF : ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a b F) :
    ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a
      (fun x => c • b x) (fun x => c • F x) := by
  filter_upwards [hF] with q hFq
  intro X Y s
  simp only [ContinuousAlternatingMap.smul_apply, nativeAdjointToEnd_smul_apply,
    hFq, nativeCovariantAction_smul_input E J g Aref Dref a b hb c, smul_sub]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
