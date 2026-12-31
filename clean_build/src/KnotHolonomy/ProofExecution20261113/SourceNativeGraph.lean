import KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
import KnotHolonomy.ProofExecution20261113.SourceTensorNormL2
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.GaugeGeometry
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.SourceTensorNormL2
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd Lean.logInfo "SOURCE_NATIVE_GRAPH:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceNativeGraph
local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

 def nativeOrbifoldJetLpMap (k : ℕ) (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    BoundaryOrbifoldSobolev.ExtendedJetL2 K n k :=
  WithLp.toLp 2 (BoundaryOrbifoldSobolev.physicalValue K n ell hn u.val u.property.1,
    WithLp.toLp 2 fun j => WithLp.toLp 2
      ((scalarJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.1 j)).toLp
        (scalarNativeJet K n hn A hA hreg u.val (j.val + 1)),
       (oneJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.2 j)).toLp
        (oneNativeJet K n hn A hA hreg u.val (j.val + 1))))

theorem nativeOrbifoldJetLpMap_full_value (k : ℕ) :
    nativeOrbifoldJetLpMap K n ell hn A hA hreg k = fun (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) =>
      WithLp.toLp 2 (BoundaryOrbifoldSobolev.physicalValue K n ell hn u.val u.property.1,
        WithLp.toLp 2 fun (j : Fin k) => WithLp.toLp 2
          ((scalarJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.1 j)).toLp
            (scalarNativeJet K n hn A hA hreg u.val (j.val + 1)),
           (oneJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.2 j)).toLp
            (oneNativeJet K n hn A hA hreg u.val (j.val + 1)))) := rfl

private theorem pair_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a b : WithLp 2 (E × F)) : ‖a - b‖ ^ 2 = ‖a.fst - b.fst‖ ^ 2 + ‖a.snd - b.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]

private theorem graph_norm {H : Type*} [NormedAddCommGroup H] {k : ℕ}
    {E F : Fin k → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedAddCommGroup (F j)]
    (h₁ h₂ : H) (a b c d : ∀ j, WithLp 2 (E j × F j))
    (hs : ∀ j, ‖(a j).fst - (b j).fst‖ = ‖(c j).fst - (d j).fst‖)
    (ht : ∀ j, ‖(a j).snd - (b j).snd‖ = ‖(c j).snd - (d j).snd‖) :
    ‖WithLp.toLp 2 (h₁, WithLp.toLp 2 a) - WithLp.toLp 2 (h₂, WithLp.toLp 2 b)‖ =
      ‖WithLp.toLp 2 (h₁, WithLp.toLp 2 c) - WithLp.toLp 2 (h₂, WithLp.toLp 2 d)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pair_sq, pair_sq]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [PiLp.sub_apply, PiLp.toLp_apply]
  rw [pair_sq, pair_sq, hs j, ht j]

theorem nativeOrbifoldJetLpMap_isometry (k : ℕ) : Isometry (nativeOrbifoldJetLpMap K n ell hn A hA hreg k) := by
  apply Isometry.of_dist_eq
  intro u v
  change dist (nativeOrbifoldJetLpMap K n ell hn A hA hreg k u)
    (nativeOrbifoldJetLpMap K n ell hn A hA hreg k v) =
      dist (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k u)
        (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k v)
  rw [dist_eq_norm, dist_eq_norm]
  apply graph_norm
  · intro j
    exact (scalarJet_native_lp_distance K n hn A hA hreg u.val v.val (j.val + 1)
      (u.property.2.1 j) (v.property.2.1 j)).symm
  · intro j
    exact (oneJet_native_lp_distance K n hn A hA hreg u.val v.val (j.val + 1)
      (u.property.2.2 j) (v.property.2.2 j)).symm

run_cmd Lean.logInfo "SOURCE_NATIVE_GRAPH:CORE_NOT_PASS"
def nativeCompletionMap (k : ℕ) : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k →
    BoundaryOrbifoldSobolev.ExtendedJetL2 K n k :=
  UniformSpace.Completion.extension (nativeOrbifoldJetLpMap K n ell hn A hA hreg k)

theorem nativeCompletionMap_coe (k : ℕ) (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    nativeCompletionMap K n ell hn A hA hreg k (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      nativeOrbifoldJetLpMap K n ell hn A hA hreg k u :=
  UniformSpace.Completion.extension_coe (nativeOrbifoldJetLpMap_isometry K n ell hn A hA hreg k).uniformContinuous u

theorem nativeCompletionMap_isometry (k : ℕ) : Isometry (nativeCompletionMap K n ell hn A hA hreg k) :=
  (nativeOrbifoldJetLpMap_isometry K n ell hn A hA hreg k).completion_extension

theorem nativeCompletionMap_injective (k : ℕ) : Function.Injective (nativeCompletionMap K n ell hn A hA hreg k) :=
  (nativeCompletionMap_isometry K n ell hn A hA hreg k).injective

theorem nativeCompletionMap_fst_eq_realization (k : ℕ)
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    (nativeCompletionMap K n ell hn A hA hreg k x).fst =
      BoundaryOrbifoldSobolev.realization K n ell hn A hA k x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((WithLp.fstL 2 ℝ (H K (n : ℝ))
      (BoundaryOrbifoldSobolev.HigherJetL2 K n k)).continuous.comp
        (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous)
      (BoundaryOrbifoldSobolev.realization_continuous K n ell hn A hA k)
  | ih u =>
    rw [nativeCompletionMap_coe, BoundaryOrbifoldSobolev.realization_coe]
    rfl
run_cmd Lean.logInfo "SOURCE_NATIVE_GRAPH:COMPLETION_NOT_PASS"

def combinedZeroNativeReadout (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : Complement K → CombinedValue :=
  fun q => WithLp.toLp 2 (nativeReadout K nu hnu (BoundaryOrbifoldSobolev.scalarTensor K u) q,
    nativeReadout K nu hnu (BoundaryOrbifoldSobolev.oneTensor K u.2) q)

theorem combinedZeroNativeReadout_full_value : combinedZeroNativeReadout =
    fun (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (u : SmoothExtended K) (q : Complement K) =>
      WithLp.toLp 2 (nativeReadout K nu hnu (BoundaryOrbifoldSobolev.scalarTensor K u) q,
        nativeReadout K nu hnu (BoundaryOrbifoldSobolev.oneTensor K u.2) q) := rfl

private theorem native_global_norm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (p : ℕ)
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p) (q : Complement K) :
    ‖nativeReadout K nu hnu T q‖ =
      ‖globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB T q‖ := by
  rw [nativeReadout_point_norm K nu hnu p T q]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  obtain ⟨a, hs, hg⟩ := globalReadout_selected_norm_sq
    (BoundaryConeMetric.metric K nu hnu) coefficientONB T q
  let b := (((extChartAt (𝓡 3) a).left_inv hs ▸
    physicalONB (BoundaryConeMetric.metric K nu hnu) a (extChartAt (𝓡 3) a q)
      ((extChartAt (𝓡 3) a).map_source hs)) :
        OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q))
  rw [originalTensorReadout_norm_sq HilbertSU2 (BoundaryConeMetric.metric K nu hnu) q
    BoundaryOrbifoldSobolev.coefficientBasis b (T q), hg]

private theorem combinedZeroNativeReadout_point_norm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) (q : Complement K) :
    ‖combinedZeroNativeReadout K nu hnu u q‖ = ‖combinedReadout K nu hnu u q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show ‖combinedZeroNativeReadout K nu hnu u q‖ ^ 2 =
    ‖nativeReadout K nu hnu (BoundaryOrbifoldSobolev.scalarTensor K u) q‖ ^ 2 +
    ‖nativeReadout K nu hnu (BoundaryOrbifoldSobolev.oneTensor K u.2) q‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 _,
    show ‖combinedReadout K nu hnu u q‖ ^ 2 =
      ‖scalarReadout K nu hnu u q‖ ^ 2 + ‖oneReadout K nu hnu u q‖ ^ 2 from
      WithLp.prod_norm_sq_eq_of_L2 _]
  rw [native_global_norm K nu hnu 0 (BoundaryOrbifoldSobolev.scalarTensor K u) q,
    native_global_norm K nu hnu 1 (BoundaryOrbifoldSobolev.oneTensor K u.2) q]
  rfl

private theorem combinedZeroNativeReadout_aesm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : AEStronglyMeasurable (combinedZeroNativeReadout K nu hnu u)
      (patchedConeMeasure K nu) := by
  have hm : letI : MeasurableSpace (Complement K) := borel (Complement K);
      StronglyMeasurable (combinedZeroNativeReadout K nu hnu u) := by
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    letI : BorelSpace (Complement K) := ⟨rfl⟩
    have hs := (nativeReadout_contMDiff K nu hnu 0 (BoundaryOrbifoldSobolev.scalarTensor K u)
      (scalarTensor_smooth K u)).continuous.stronglyMeasurable
    have ho := (nativeReadout_contMDiff K nu hnu 1 (BoundaryOrbifoldSobolev.oneTensor K u.2)
      (oneTensor_smooth K u)).continuous.stronglyMeasurable
    exact (WithLp.prod_continuous_toLp 2 _ _).comp_stronglyMeasurable (hs.prodMk ho)
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) := BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hm.aestronglyMeasurable

theorem combinedZeroNativeReadout_memLp (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (hu : BoundaryOrbifoldSobolev.OrbifoldSmooth K n ell u) :
    MemLp (combinedZeroNativeReadout K (n : ℝ) hn u) 2 (patchedConeMeasure K (n : ℝ)) := by
  exact (combinedReadout_memLp K n ell hn u hu).congr_norm
    (combinedZeroNativeReadout_aesm K (n : ℝ) hn u)
    (Filter.Eventually.of_forall (fun q => (combinedZeroNativeReadout_point_norm K (n : ℝ) hn u q).symm))

theorem combinedZeroNativeReadout_toLp_norm (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (hu : BoundaryOrbifoldSobolev.OrbifoldSmooth K n ell u) :
    ‖(combinedZeroNativeReadout_memLp K n ell hn u hu).toLp (combinedZeroNativeReadout K (n : ℝ) hn u)‖ =
      ‖BoundaryOrbifoldSobolev.physicalValue K n ell hn u hu‖ := by
  rw [← combinedReadout_toLp_norm K n ell hn u hu, Lp.norm_toLp, Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae (combinedZeroNativeReadout_aesm K (n : ℝ) hn u)
    (combinedReadout_memLp K n ell hn u hu).aestronglyMeasurable
    (Filter.Eventually.of_forall (combinedZeroNativeReadout_point_norm K (n : ℝ) hn u))
run_cmd Lean.logInfo "SOURCE_NATIVE_GRAPH:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceNativeGraph

