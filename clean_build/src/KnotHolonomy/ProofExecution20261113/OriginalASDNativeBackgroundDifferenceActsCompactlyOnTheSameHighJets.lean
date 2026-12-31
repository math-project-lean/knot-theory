import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeBackgroundDifferenceActsCompactlyOnTheSameHighJets
universe u

def ExpectedWholeB2280 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun p k => ASDDomains.OrbifoldCore E J S.atlas g μ A D p k;
  let jet := fun p k (b : Core p k) => ASDDomains.jetMap E J S.atlas g μ A D p k b;
  letI targetModule : Module ℝ (X 2 (m-1)) := Submodule.module (X 2 (m-1));
  letI : MulAction ℝ (X 2 (m-1)) := targetModule.toDistribMulAction.toMulAction;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (B : X 1 (m-1) →L[ℝ] X 1 m →L[ℝ] X 2 (m-1))
      (block : Tensor 1 → Tensor 1 → Tensor 2),
    (∀ (a b : Tensor 1) (q : P) (e f : Fin 1 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) →
    (∀ (a : Core 1 (m-1)) (b : Core 1 m) (x : X 1 (m-1)) (y : X 1 m),
      x.val = jet 1 (m-1) a → y.val = jet 1 m b →
      ∃ c : Core 2 (m-1), (B x y).val = jet 2 (m-1) c ∧ c.val.val = block a.val.val b.val.val) →
    ∀ d : X 1 (m-1), IsCompactOperator (B d : X 1 m → X 2 (m-1))


open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets
open OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace

set_option linter.style.haveILetI false in
/-- Every coefficient in the original native Sobolev space gives a compact
multiplication operator between the same high jet spaces. -/
theorem the_original_asd_native_background_difference_acts_compactly_on_the_same_high_jets
    : ExpectedWholeB2280.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ m Tensor Tan X Core jet hGeom hAdj hTan B block hBlock hCore d
  have hClosed : IsClosed (X 2 (m - 1) : Set (ASDDomains.JetSpace μ 2 (m - 1))) := by
    change IsClosed ((originalNativeSobolevSubmodule S 2 (m - 1) :
      Submodule ℝ (ASDDomains.JetSpace μ 2 (m - 1))) : Set (ASDDomains.JetSpace μ 2 (m - 1)))
    rw [originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    exact isClosed_closure
  letI : CompleteSpace (X 2 (m - 1)) := hClosed.completeSpace_coe
  have hDense := the_same_original_compact_smooth_coefficients_are_dense_in_their_actual_native_space S hGeom hAdj hTan (m - 1)
  obtain ⟨x, hx, ht⟩ := (mem_closure_iff_seq_limit (a := d)).mp (hDense d)
  have hLimit : Tendsto (fun n : ℕ => B (x n)) atTop (𝓝 (B d)) :=
    (B.continuous.tendsto d).comp ht
  refine isCompactOperator_of_tendsto hLimit (Eventually.of_forall fun n => ?_)
  obtain ⟨a, Q, C, ha, hQ, hC, hRows⟩ := hx n
  exact the_original_asd_compact_smooth_coefficient_acts_compactly_on_the_actual_high_jets S hGeom B block hBlock hCore a (x n) ha Q hQ C hC hRows

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeBackgroundDifferenceActsCompactlyOnTheSameHighJets
