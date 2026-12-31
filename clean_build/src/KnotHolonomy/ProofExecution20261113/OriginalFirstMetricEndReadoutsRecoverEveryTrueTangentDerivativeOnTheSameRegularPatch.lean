import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

namespace KnotHolonomy.ProofExecution20261113.OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch

universe u

theorem a_local_first_readout_limit_selects_one_subsequence_reading_the_actual_end_derivative_on_every_tangent_and_fiber :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeEnd
    let R := fun A : T 1 => globalReadout E H g standardEndBasis A
    ∀ (W : Set P) (A : ℕ → T 0) (hA : ∀ n, CovariantSobolev.SmoothTensor F (A n)) (J : T 1),
      let B := fun n => endFirstTensor E H g D.val (A n) (hA n)
      let s := fun (n : ℕ) (p : P) => A n p Fin.elim0
      (∀ n, MemLp (R (B n)) 2 (μ.restrict W)) →
      MemLp (R J) 2 (μ.restrict W) →
      Tendsto (fun n => eLpNorm (fun p => R (B n) p - R J p) 2 (μ.restrict W))
        atTop (𝓝 0) →
      (∀ n, ASDWeightedGauge.SmoothEndSection E H (s n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ p ∂μ.restrict W,
        ∀ (v : TangentSpace (𝓡 4) p) (x : E.Fiber p),
          Tendsto (fun n => ASDAdjoint.FrobeniusEnd.toEnd _ (D.val (s (φ n)) p v) x)
            atTop (𝓝 (ASDAdjoint.FrobeniusEnd.toEnd _ (J p (fun _ => v)) x)) := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro F V T g μ D R W A hA J B s _ _ hlim
  constructor
  · intro n
    apply contMDiffOn_univ.mp
    refine (tensorEvaluation_contMDiffOn E H (A n) (hA n) Set.univ isOpen_univ
      Fin.elim0 (fun j => Fin.elim0 j)).congr ?_
    intro q _
    apply congrArg (fun y : V q => (⟨q,y⟩ : TotalSpace F V))
    exact congrArg (fun args : Fin 0 → TangentSpace (𝓡 4) q => A n q args)
      (Subsingleton.elim _ _)
  have hm : TendstoInMeasure (μ.restrict W) (fun n => R (B n)) atTop (R J) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hlim
  obtain ⟨φ, hφ, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae] with p hp
  intro v x
  let I := pointInverse E H (p := 1) g standardEndBasis p
  let L : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDWeightedGauge.endCoefficientDimension 1)
      →ₗ[ℝ] E.Fiber p :=
    { toFun := fun z => ASDAdjoint.FrobeniusEnd.toEnd _ (I z (fun _ => v)) x
      map_add' := by
        intro a b
        rw [map_add]
        rfl
      map_smul' := by
        intro c a
        rw [map_smul]
        change (algebraMap ℝ ℂ) c • ASDAdjoint.FrobeniusEnd.toEnd _
          (I a (fun _ => v)) x = _
        exact IsScalarTower.algebraMap_smul ℂ c _ }
  have read (U : T 1) :
      L (R U p) = ASDAdjoint.FrobeniusEnd.toEnd _ (U p (fun _ => v)) x := by
    change ASDAdjoint.FrobeniusEnd.toEnd _ (I (R U p) (fun _ => v)) x = _
    have hi : I (R U p) = U p := congrFun (recover_tensor_full_function E H g standardEndBasis U) p
    rw [hi]
  have first (n : ℕ) : B n p (fun _ => v) = D.val (s n) p v := by
    have e := congrFun (endFirstTensor_full_value E H g D.val (A n) (hA n) p)
      (fun _ : Fin 1 => v)
    refine e.trans ?_
    change D.val (fun q => A n q (fun _ : Fin 0 => FiberBundle.extend (Model 4) v q)) p
      (FiberBundle.extend (Model 4) v p) - (∑ _ : Fin 0, _) = _
    simp only [FiberBundle.extend_apply_self, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    apply congrArg (fun t => D.val t p v)
    funext q
    exact congrArg (fun args : Fin 0 → TangentSpace (𝓡 4) q => A n q args)
      (Subsingleton.elim _ _)
  have ht : Tendsto (fun n => L (R (B (φ n)) p)) atTop (𝓝 (L (R J p))) :=
    (L.continuous_of_finiteDimensional.tendsto _).comp hp
  rw [read J] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n =>
    (read (B (φ n))).trans (congrArg
      (fun y : V p => ASDAdjoint.FrobeniusEnd.toEnd _ y x) (first (φ n)))

end KnotHolonomy.ProofExecution20261113.OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch
