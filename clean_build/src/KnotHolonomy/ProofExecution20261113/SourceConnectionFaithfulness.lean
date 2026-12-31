import KnotHolonomy.ProofExecution20261113.SourceNativeFaithfulness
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
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd Lean.logInfo "SOURCE_CONNECTION_FAITHFULNESS:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceConnectionFaithfulness

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)

private theorem zero_iterated (p j : ℕ) :
    iteratedCovariantJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
      (BoundaryOrbifoldSobolev.normConnection K A hA)
      (0 : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p) j = 0 := by
  induction j with
  | zero =>
    funext X q
    simp [iteratedCovariantJet]
  | succ j ih =>
    rw [iteratedCovariantJet, ih]
    funext X q
    simp [covariantStep, CovariantDerivative.zero]

private theorem zero_weighted (p j : ℕ) :
    weightedJet HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn)
      (BoundaryOrbifoldSobolev.normConnection K A hA)
      BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1)
      (0 : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p) j = 0 := by
  funext q
  apply (WithLp.toLp_eq_zero 2).2
  funext i
  simp [weightedJet, metricFiberCoefficient, jetAt, zero_iterated]

theorem scalarJet_oneAsExtended_zero (a : ConeSmoothOneForm K HilbertSU2) (j : ℕ) :
    BoundaryOrbifoldSobolev.scalarJet K n hn A hA
      (BoundaryOrbifoldSobolev.oneAsExtended K a) j = 0 := by
  have hs : BoundaryOrbifoldSobolev.scalarTensor K
      (BoundaryOrbifoldSobolev.oneAsExtended K a) = 0 := by
    funext q
    ext v
    simp [BoundaryOrbifoldSobolev.scalarTensor, BoundaryOrbifoldSobolev.oneAsExtended]
  simp only [BoundaryOrbifoldSobolev.scalarJet, hs]
  exact zero_weighted K n hn A hA 0 j

private theorem scalar_mem (k : ℕ) (a : BoundaryOrbifoldSobolev.OneFormCore K n ell hn A hA k)
    (j : Fin k) : MemLp (BoundaryOrbifoldSobolev.scalarJet K n hn A hA
      (BoundaryOrbifoldSobolev.oneAsExtended K a.val) (j.val + 1)) 2
      (patchedConeMeasure K (n : ℝ)) := by
  rw [scalarJet_oneAsExtended_zero]
  exact MemLp.zero

def oneFormCoreToOrbifoldCore (k : ℕ) :
    BoundaryOrbifoldSobolev.OneFormCore K n ell hn A hA k →
      BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k :=
  fun a => ⟨BoundaryOrbifoldSobolev.oneAsExtended K a.val, a.property.1,
    scalar_mem K n ell hn A hA k a, a.property.2⟩

theorem oneFormCoreToOrbifoldCore_full_value (k : ℕ) :
    oneFormCoreToOrbifoldCore K n ell hn A hA k = fun (a : BoundaryOrbifoldSobolev.OneFormCore K n ell hn A hA k) =>
      ⟨BoundaryOrbifoldSobolev.oneAsExtended K a.val, a.property.1,
        (fun (j : Fin k) => by
          rw [scalarJet_oneAsExtended_zero]
          exact MemLp.zero), a.property.2⟩ := rfl

private theorem scalar_lp_zero (k : ℕ)
    (a : BoundaryOrbifoldSobolev.OneFormCore K n ell hn A hA k) (j : Fin k) :
    (scalar_mem K n ell hn A hA k a j).toLp
      (BoundaryOrbifoldSobolev.scalarJet K n hn A hA
        (BoundaryOrbifoldSobolev.oneAsExtended K a.val) (j.val + 1)) = 0 := by
  simpa only [MemLp.toLp_zero] using
    (MemLp.toLp_congr (scalar_mem K n ell hn A hA k a j) MemLp.zero
      (Filter.Eventually.of_forall (fun q => congrFun
        (scalarJet_oneAsExtended_zero K n hn A hA a.val (j.val + 1)) q)))

private theorem pair_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a b : WithLp 2 (E × F)) : ‖a - b‖ ^ 2 = ‖a.fst - b.fst‖ ^ 2 + ‖a.snd - b.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]

run_cmd Lean.logInfo "SOURCE_CONNECTION_FAITHFULNESS:CORE_ISOMETRY_BEGIN_NOT_PASS"
theorem oneFormCoreToOrbifoldCore_isometry (k : ℕ) :
    Isometry (oneFormCoreToOrbifoldCore K n ell hn A hA k) := by
  apply Isometry.of_dist_eq
  intro a b
  change dist (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k
      (oneFormCoreToOrbifoldCore K n ell hn A hA k a))
    (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k
      (oneFormCoreToOrbifoldCore K n ell hn A hA k b)) =
    dist (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A hA k a)
      (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A hA k b)
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pair_sq, pair_sq]
  simp only [BoundaryOrbifoldSobolev.orbifoldJetLpMap,
    BoundaryOrbifoldSobolev.oneFormJetLpMap, oneFormCoreToOrbifoldCore,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [PiLp.sub_apply, PiLp.toLp_apply]
  rw [pair_sq]
  have ha := scalar_lp_zero K n ell hn A hA k a j
  have hb := scalar_lp_zero K n ell hn A hA k b j
  simp only [BoundaryOrbifoldSobolev.oneAsExtended] at ha hb
  simp [WithLp.fst, WithLp.snd, BoundaryOrbifoldSobolev.oneAsExtended, ha, hb]

run_cmd Lean.logInfo "SOURCE_CONNECTION_FAITHFULNESS:COMPLETION_BEGIN_NOT_PASS"
def connectionToSobolev (k : ℕ) :
    BoundaryOrbifoldSobolev.ConnectionPerturbations K n ell hn A hA k →
      BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k :=
  UniformSpace.Completion.map (oneFormCoreToOrbifoldCore K n ell hn A hA k)

theorem connectionToSobolev_full_value (k : ℕ) :
    connectionToSobolev K n ell hn A hA k =
      UniformSpace.Completion.map (oneFormCoreToOrbifoldCore K n ell hn A hA k) := rfl

theorem connectionToSobolev_coe (k : ℕ)
    (a : BoundaryOrbifoldSobolev.OneFormCore K n ell hn A hA k) :
    connectionToSobolev K n ell hn A hA k a =
      (oneFormCoreToOrbifoldCore K n ell hn A hA k a :
        BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) := by
  exact UniformSpace.Completion.map_coe
    (oneFormCoreToOrbifoldCore_isometry K n ell hn A hA k).uniformContinuous a

theorem connectionToSobolev_isometry (k : ℕ) :
    Isometry (connectionToSobolev K n ell hn A hA k) :=
  (oneFormCoreToOrbifoldCore_isometry K n ell hn A hA k).completion_map

theorem connectionToSobolev_realization (k : ℕ)
    (x : BoundaryOrbifoldSobolev.ConnectionPerturbations K n ell hn A hA k) :
    BoundaryOrbifoldSobolev.realization K n ell hn A hA k
      (connectionToSobolev K n ell hn A hA k x) =
    BoundaryOrbifoldSobolev.connectionRealization K n ell hn A hA k x := by
  refine UniformSpace.Completion.induction_on (p := fun z =>
    BoundaryOrbifoldSobolev.realization K n ell hn A hA k
      (connectionToSobolev K n ell hn A hA k z) =
    BoundaryOrbifoldSobolev.connectionRealization K n ell hn A hA k z) x ?_ ?_
  · exact isClosed_eq
      ((BoundaryOrbifoldSobolev.realization_continuous K n ell hn A hA k).comp
        (connectionToSobolev_isometry K n ell hn A hA k).continuous)
      (BoundaryOrbifoldSobolev.connectionRealization_continuous K n ell hn A hA k)
  · intro a
    rw [connectionToSobolev_coe, BoundaryOrbifoldSobolev.realization_coe,
      BoundaryOrbifoldSobolev.connectionRealization_coe]
    rfl

run_cmd Lean.logInfo "SOURCE_CONNECTION_FAITHFULNESS:FINAL_BEGIN_NOT_PASS"
theorem connectionRealization_injective
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (k : ℕ) :
    Function.Injective (BoundaryOrbifoldSobolev.connectionRealization K n ell hn A hA k) := by
  intro x y hxy
  apply (connectionToSobolev_isometry K n ell hn A hA k).injective
  apply SourceNativeFaithfulness.realization_injective K n ell hn A hA hreg k
  rw [connectionToSobolev_realization, connectionToSobolev_realization, hxy]

run_cmd Lean.logInfo "SOURCE_CONNECTION_FAITHFULNESS:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceConnectionFaithfulness





