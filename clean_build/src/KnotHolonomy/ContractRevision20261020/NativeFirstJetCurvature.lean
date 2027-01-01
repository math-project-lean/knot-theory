import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorReconstruction

/-! The exact metric reconstruction of the original first jet has the
same actual exterior derivative.  Only the evaluations proved below are
used: metric-frame values agree with the literal jetAt, and their
antisymmetrization agrees on every actual tangent pair.  No full jet
tensoriality or weak derivative is assumed in this identification. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDAdjoint
open NativeMetricCoordinates NativeCovariantCalculus NativeWeakCurvatureConstruction
open NativeReferenceCurvatureFromSolution NativeCurvatureUniqueness

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The actual first tensor reconstructed from the original first-jet
coefficient array, using the original metric frame and fiber metric. -/
def actualFirstJetTensor (a : Tensor (n := n) (V := V) 1) :
    Tensor (n := n) (V := V) 2 := fun q =>
  actualTensorFromMetricCoefficients F g b q 2
    (weightedJet F g A b (fun _ => 1) a 1 q)

theorem actualFirstJetTensor_frame (a : Tensor (n := n) (V := V) 1)
    (q : M) (index : Fin 2 → Fin n) :
    actualFirstJetTensor F g A b a q (fun j => metricFrame g q (index j)) =
      jetAt F g A a 1 q (fun j => metricFrame g q (index j)) := by
  rw [actualFirstJetTensor, actualTensorFromMetricCoefficients_frame]
  change (actualMetricFiberEquiv F b q).symm
    (fun i => 1 * metricFiberCoefficient F b q
      (jetAt F g A a 1 q (fun j => metricFrame g q (index j))) i) = _
  simp only [one_mul]
  change (actualMetricFiberEquiv F b q).symm
    ((actualMetricFiberEquiv F b q)
      (jetAt F g A a 1 q (fun j => metricFrame g q (index j)))) = _
  exact (actualMetricFiberEquiv F b q).symm_apply_apply _

theorem actualFirstJetTensor_weighted (a : Tensor (n := n) (V := V) 1) :
    CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (actualFirstJetTensor F g A b a) =
      weightedJet F g A b (fun _ => 1) a 1 := by
  funext q
  apply PiLp.ext
  intro index
  change 1 * metricFiberCoefficient F b q
      (actualFirstJetTensor F g A b a q
        (fun j => metricFrame g q (index.1 j))) index.2 = _
  rw [actualFirstJetTensor_frame]
  rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The tensorial Cartan form has the original native-extension value. -/
theorem nativeCartanForm_native_extensions
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (v : Fin 2 → TangentSpace (𝓡 4) q),
      nativeCartanForm E J Aref Dref a ha q v =
        cartanDerivativeAction AdjointModel Dref.val a
          (FiberBundle.extend (Model 4) (v 0))
          (FiberBundle.extend (Model 4) (v 1)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro v
  rfl

/-- The actual exterior derivative is the antisymmetrization of the
literal metric reconstruction of the SAME original first jet. -/
theorem nativeCartanForm_eq_firstJet_antisymmetric
    (g : ASDGeometry.Metric G) (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    nativeCartanForm E J Aref Dref a ha =
      fun q => antisymmetricDerivative (E.Fiber q)
        (actualFirstJetTensor AdjointModel g Dref.val
          KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis a q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  funext q
  have hcm : (nativeCartanForm E J Aref Dref a ha q).toContinuousMultilinearMap =
      (antisymmetricDerivative (E.Fiber q)
        (actualFirstJetTensor AdjointModel g Dref.val
          KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis a q)).toContinuousMultilinearMap := by
    apply tensor_eq_of_metricFrame_eq g q
    intro index
    change nativeCartanForm E J Aref Dref a ha q (fun j => metricFrame g q (index j)) =
      actualFirstJetTensor AdjointModel g Dref.val
          KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis a q
          (fun j => metricFrame g q (index j)) -
        actualFirstJetTensor AdjointModel g Dref.val
          KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis a q
          (fun j => metricFrame g q (index (Equiv.swap 0 1 j)))
    rw [nativeCartanForm_native_extensions, actualFirstJetTensor_frame,
      actualFirstJetTensor_frame]
    have h := (jetAt_one_antisymm_eq_cartan_native_extensions AdjointModel g Dref.val
      a q (metricFrame g q (index 0)) (metricFrame g q (index 1))).symm
    have hv : (fun j : Fin 2 => metricFrame g q (index j)) =
        ![metricFrame g q (index 0), metricFrame g q (index 1)] := by
      funext j
      fin_cases j <;> rfl
    have hw : (fun j : Fin 2 => metricFrame g q (index (Equiv.swap 0 1 j))) =
        ![metricFrame g q (index 1), metricFrame g q (index 0)] := by
      funext j
      fin_cases j <;> simp
    exact h.trans (congrArg₂ (fun x y : Fiber E q => x-y)
      (congrArg (jetAt AdjointModel g Dref.val a 1 q) hv.symm)
      (congrArg (jetAt AdjointModel g Dref.val a 1 q) hw.symm))
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun T => T v) hcm

/-- A genuine original curvature of Aref+a is exactly the same polynomial
constructed from its genuine reference curvature and actual first-jet array. -/
theorem smoothCurvature_eq_actualWeakCurvature
    (g : ASDGeometry.Metric G) (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (Fref Fcurv : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hFcurv : ASDClosedGraph.CurvatureRepresents E
      (addToConnection E Aref.val.val a) Fcurv) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Fcurv = actualWeakCurvature E a
      (actualFirstJetTensor AdjointModel g Dref.val
        KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis a) Fref := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have href : subtractCoreCurvature E J Aref Dref a ha Fcurv = Fref :=
    curvatureRepresents_unique E Aref.val.val _ _
      (subtractCoreCurvature_represents E J Aref Dref a ha Fcurv hFcurv) hFref
  funext q
  have hq := congrFun href q
  change Fcurv q - nativeCartanForm E J Aref Dref a ha q -
    connectionCommutator (E.Fiber q) (a q) = Fref q at hq
  have hcart := congrFun
    (nativeCartanForm_eq_firstJet_antisymmetric E J Aref Dref g a ha) q
  rw [hcart] at hq
  change Fcurv q = Fref q + _ + _
  rw [← hq]
  abel

#print axioms actualFirstJetTensor_frame
#print axioms nativeCartanForm_eq_firstJet_antisymmetric
#print axioms smoothCurvature_eq_actualWeakCurvature

end KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
