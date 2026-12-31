import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open private modelRows preferredOrientationSign actual_core_pair_sub_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeFreezeNorm
universe u

theorem actual_core_pair_has_the_same_uniform_norm_majorant
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q, y.ofLp.2.ofLp (0 : Fin 1) q);
    (∀ q, 0 < φ q) → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
    ∀ (C : ∀ q : P, ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q),
      (∀ (q : P) (x y : ASDAdjoint.Fiber E q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (C q x y) s =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) →
      ∃ C0 : ℝ, 0 < C0 ∧
      ∀ (a a₀ : ASDAdjoint.CovariantTensor E 1) (b : Core) (ya y₀ : TY),
      (jet b, ya) ∈ CG a → (jet b, y₀) ∈ CG a₀ →
        ∀ᵐ q ∂μ, ‖R (ya - y₀) q‖ ≤ C0 * ‖(CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis ((a q - a₀ q)))‖ * ‖(jet b).ofLp (0 : Fin 2) q‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D ad φ μ TY Core jet CG R hpos hφ C hC
  let pos := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis 1
  let neg := modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis (-1)
  let C0 := max ‖pos‖ ‖neg‖ + 1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C0, hC0, ?_⟩
  intro a a₀ b ya y₀ hga hg₀
  have hread := actual_core_pair_sub_readout S hpos hφ C hC a a₀ b ya y₀ hga hg₀
  filter_upwards [hread] with q hq
  dsimp only [R]
  rw [hq]
  have hm : ‖modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
      (preferredOrientationSign G q)‖ ≤ C0 := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left ‖pos‖ ‖neg‖).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right ‖pos‖ ‖neg‖).trans (le_add_of_nonneg_right zero_le_one)
  exact ((modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
      (preferredOrientationSign G q)).le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeFreezeNorm
