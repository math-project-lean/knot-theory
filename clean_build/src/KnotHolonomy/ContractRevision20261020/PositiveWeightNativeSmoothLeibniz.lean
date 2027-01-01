import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCoreRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeAction

/-! Product formulas now consume the original SmoothTensor condition itself.
The prior local differentiability adapter is discharged by the original
coordinate coefficients; no extra analytic input remains in these identities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Original smoothness suffices for the exact original first-jet rule. -/
theorem jetAt_one_smul_of_smoothTensor {p : ℕ}
    (a : CovariantSobolev.Tensor (n := n) (V := V) p)
    (ha : CovariantSobolev.SmoothTensor F a) (phi : M → ℝ) (q : M)
    (v : Fin (p + 1) → TangentSpace (𝓡 n) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q) :
    CovariantSobolev.jetAt F g A (fun x => phi x • a x) 1 q v =
      phi q • CovariantSobolev.jetAt F g A a 1 q v +
        mvfderiv (𝓡 n) phi q (v 0) • a q (fun i => v i.succ) := by
  exact jetAt_one_smul F g A a phi q v hphi
    (smoothTensor_nativeExtension_mdifferentiableAt F a ha q (fun i => v i.succ))

end Generic

section NativeOperator
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The native deformation expression's product rule uses only the actual
core smoothness of b, with no differentiated-contraction assumption. -/
theorem nativeCovariantAction_smul_of_smoothTensor
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q)
    (hphi : letI := G.ambientCharts; letI := G.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) phi q) :
    ASDLinearization.covariantAction E J g Aref Dref a (fun x => phi x • b x) q X Y s =
      phi q • ASDLinearization.covariantAction E J g Aref Dref a b q X Y s +
        (letI := G.ambientCharts; letI := G.ambientManifold
          mvfderiv (𝓡 4) phi q X) • ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  apply nativeCovariantAction_smul E J g Aref Dref a b phi q X Y s hphi
  have h := smoothTensor_nativeExtension_mdifferentiableAt
    ASDAdjoint.AdjointModel b hb q ![Y]
  convert h using 1 <;>
    first | rfl | (simp only [Matrix.cons_val_fin_one, Matrix.cons_fin_one] <;> rfl)

/-- Taking the actual inverse-metric trace preserves the scalar product rule.
This is the literal original negativeCodifferentialAction and its explicit
zeroth-order correction, on the same background and metric. -/
theorem nativeNegativeCodifferentialAction_smul_of_smoothTensor
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (phi : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (s : E.Fiber q)
    (hphi : letI := G.ambientCharts; letI := G.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) phi q) :
    ASDLinearization.negativeCodifferentialAction E J g Aref Dref a
      (fun x => phi x • b x) q s =
      phi q • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s +
        (letI := G.ambientCharts; letI := G.ambientManifold
          ∑ i : Fin 4, ∑ j : Fin 4,
            ((CovariantSobolev.metricGram g q)⁻¹ i j) •
              (mvfderiv (𝓡 4) phi q (CovariantSobolev.tangentFrame q i) •
                ASDAdjoint.AdjointFiber.toEnd _
                  (b q ![CovariantSobolev.tangentFrame q j]) s)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hact (X Y : TangentSpace (𝓡 4) q) :=
    nativeCovariantAction_smul_of_smoothTensor E J g Aref Dref a b hb phi q X Y s hphi
  simp only [ASDLinearization.negativeCodifferentialAction]
  simp_rw [hact]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

end NativeOperator
end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
