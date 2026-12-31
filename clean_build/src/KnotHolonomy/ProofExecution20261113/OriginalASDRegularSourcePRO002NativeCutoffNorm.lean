import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open private modelRows actual_core_cutoff_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffNorm
universe u

/-- The same original native CoreGraph cutoff identity has its uniform
pointwise bound. It calls the original physical cutoff readout and requires no
additional measurability of preferred frame changes. -/
theorem actual_core_cutoff_has_the_same_uniform_norm_majorant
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
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q, y.ofLp.2.ofLp (0 : Fin 1) q);
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
        let dχ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
          fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q;
        ∀ (a : ASDAdjoint.CovariantTensor E 1) (b bχ : Core) (yχ y : TY),
          bχ.val.val = (fun q => χ q • b.val.val q) →
          (jet bχ, yχ) ∈ CG a → (jet b, y) ∈ CG a →
          ∀ᵐ q ∂μ,
            ‖R yχ q - χ q • R y q‖ ≤
              C0 * ‖fun i : Fin 4 => dχ q (CovariantSobolev.metricFrame g q i)‖ *
                ‖(jet b).ofLp (0 : Fin 2) q‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D φ μ TY Core jet CG R hGeom hφ hpos
  let C0 : ℝ := max ‖modelRows 1‖ ‖modelRows (-1)‖ + 1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C0, hC0, ?_⟩
  intro χ hχ dχ a b bχ yχ y hbχ hgχ hg
  have hRead := actual_core_cutoff_readout S hGeom hφ hpos χ hχ a b bχ yχ y hbχ hgχ hg
  filter_upwards [hRead] with q hq
  dsimp only [R]
  rw [hq]
  have hModel : ‖modelRows (preferredOrientationSign G q)‖ ≤ C0 := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left ‖modelRows 1‖ ‖modelRows (-1)‖).trans
        (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right ‖modelRows 1‖ ‖modelRows (-1)‖).trans
        (le_add_of_nonneg_right zero_le_one)
  exact ((modelRows (preferredOrientationSign G q)).le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hModel (norm_nonneg _)) (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffNorm
