import KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothSections
import KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothTotalSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4OriginalTwistedDeckActionSmoothTotal

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B570:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

run_cmd recordBoundary "PLUS_BEGIN"

theorem original_plus_fiber_action_smooth_and_continuous_on_same_total :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let F := ASDSectors.SU2Model;
    ∀ (d : ∀ p : S4, E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : ∀ p : S4, TwistedPlus E p →ₗ[ℂ] TwistedPlus E (R p)),
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)) →
      (∀ (p : S4) (z : NativePlus p) (s : E.Fiber p),
        L p (z ⊗ₜ[ℂ] s) = (S4NativeSpinLift.liftPlus θ p z) ⊗ₜ[ℂ] (d p s)) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
          Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) ∧ Continuous (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
          Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) := by
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d L hd hL
  have hSections :=
    S4NativeTwistedRotationSmoothSections.original_twisted_plus_action_preserves_smooth_sections
      E θ d L hd hL
  have hTotal :=
    S4NativeTwistedRotationSmoothTotalSpace.same_smooth_plus_rotation_sections_give_smooth_total_action
      E θ L hSections
  exact ⟨hTotal, hTotal.continuous⟩

run_cmd recordBoundary "PLUS_DONE"

run_cmd recordBoundary "MINUS_BEGIN"

theorem original_minus_fiber_action_smooth_and_continuous_on_same_total :
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let F := ASDSectors.SU2Model;
    ∀ (d : ∀ p : S4, E.Fiber p →L[ℂ] E.Fiber (R p))
      (L : ∀ p : S4, TwistedMinus E p →ₗ[ℂ] TwistedMinus E (R p)),
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q : Bundle.TotalSpace F E.Fiber => Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)) →
      (∀ (p : S4) (z : NativeMinus p) (s : E.Fiber p),
        L p (z ⊗ₜ[ℂ] s) = (S4NativeSpinLift.liftMinus θ p z) ⊗ₜ[ℂ] (d p s)) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
          Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) ∧ Continuous (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
          Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) := by
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d L hd hL
  have hSections :=
    S4NativeTwistedRotationSmoothSections.original_twisted_minus_action_preserves_smooth_sections
      E θ d L hd hL
  have hTotal :=
    S4NativeTwistedRotationSmoothTotalSpace.same_smooth_minus_rotation_sections_give_smooth_total_action
      E θ L hSections
  exact ⟨hTotal, hTotal.continuous⟩

run_cmd recordBoundary "MINUS_DONE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalTwistedDeckActionSmoothTotal
