import KnotHolonomy.ProofExecution20261113.S4OriginalRotationCliffordContraction
import KnotHolonomy.ProofExecution20261113.S4OriginalTwistedConnectionRotationCovariance
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac

noncomputable section
open Set Function Filter Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal


open scoped _root_.Topology

private def b577Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B577:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ec63ce0d8ed1_B577_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B577" then
    IO.FS.withFile "B577_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b577Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameOriginalRawDiracRotationCovariance

private theorem original_fiber_contraction.{u}
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (θ : ℝ) (p : S4StereographicMetric.S4) :
    let q := RoundS4CyclicGeometry.sphereRotate θ p
    let dR := mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p
    ∀ (d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q)
      (P : TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E q)
      (M : TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E q),
      (∀ (z : NativePlus p) (x : E.Fiber p),
        P (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d x) →
      (∀ (z : NativeMinus p) (x : E.Fiber p),
        M (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d x) →
      (∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p)
          (K : TangentSpace (𝓡 4) q →L[ℝ] TwistedPlus E q),
        (∀ v : TangentSpace (𝓡 4) p, K (dR v) = P (J v)) →
        M (S4TwistedDiracContraction.cliffordContractPlus E p J) =
          S4TwistedDiracContraction.cliffordContractPlus E q K) ∧
      (∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p)
          (K : TangentSpace (𝓡 4) q →L[ℝ] TwistedMinus E q),
        (∀ v : TangentSpace (𝓡 4) p, K (dR v) = M (J v)) →
        P (S4TwistedDiracContraction.cliffordContractMinus E p J) =
          S4TwistedDiracContraction.cliffordContractMinus E q K) := by
  intro q dR d P M hP hM
  obtain ⟨P₀, M₀, hP₀, hM₀, _, _, hCPlus, hCMinus⟩ :=
    S4OriginalRotationCliffordContraction.same_original_rotation_preserves_twisted_clifford_contraction
      E θ p d
  have hEqP : P₀ = P := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro z x
    exact (hP₀ z x).trans (hP z x).symm
  have hEqM : M₀ = M := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro z x
    exact (hM₀ z x).trans (hM z x).symm
  subst P₀
  subst M₀
  exact ⟨hCPlus, hCMinus⟩

run_cmd b577Boundary "ACTUAL_FIBER_MAP_IDENTIFICATION"

theorem original_raw_dirac_plus_covariant_under_same_twisted_rotation.{u} :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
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
  let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
  let SmoothPlus := fun s : (p : S4) → TwistedPlus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  let SmoothMinus := fun s : (p : S4) → TwistedMinus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (R p))
    (M : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (R p)),
    (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun x => f x • t x) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun z : Bundle.TotalSpace F E.Fiber =>
        Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
    (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
      ∃ tR : (p : S4) → E.Fiber p,
        SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A tR (R p) (dR p v) = d p (A t p v))) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    ∀ (σ : (p : S4) → TwistedPlus E p), SmoothPlus σ →
      ∃ σR : (p : S4) → TwistedPlus E p,
        SmoothPlus σR ∧ (∀ p : S4, σR (R p) = P p (σ p)) ∧
        (∀ p : S4, S4TwistedDirac.diracPlus E A σR (R p) =
          M p (S4TwistedDirac.diracPlus E A σ p))
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d P M hLeib hTotal hFund hP hM σ hσ
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let dLinear (p : S4StereographicMetric.S4) := (d p).toLinearIsometry.toContinuousLinearMap
  let L (p : S4StereographicMetric.S4) := (P p).toLinearEquiv.toLinearMap
  obtain ⟨σR, hσR, hValue, hJet⟩ :=
    S4OriginalTwistedConnectionRotationCovariance.original_plus_twisted_rotation_preserves_same_tensor_connection
      E A θ dLinear L hLeib hTotal hFund hP σ hσ
  run_tac do
    liftM (b577Boundary "SAME_PLUS_TENSOR_JET")
  refine ⟨σR, hσR, hValue, ?_⟩
  intro p
  let J := S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p
  let K := S4TwistedCovariantDerivative.tensorConnectionPlus E A σR (R p)
  have hApply :
      ∀ v : TangentSpace (𝓡 4) p, K (mfderiv (𝓡 4) (𝓡 4) R p v) = P p (J v) :=
    hJet p
  have hContraction :=
    (original_fiber_contraction E θ p (d p) (P p) (M p) (hP p) (hM p)).1 J K hApply
  rw [S4TwistedDirac.dirac_data_values.1 E A]
  exact hContraction.symm

run_cmd b577Boundary "DECLARATION_1"

theorem original_raw_dirac_minus_covariant_under_same_twisted_rotation.{u} :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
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
  let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
  let SmoothPlus := fun s : (p : S4) → TwistedPlus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  let SmoothMinus := fun s : (p : S4) → TwistedMinus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (R p))
    (M : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (R p)),
    (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun x => f x • t x) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun z : Bundle.TotalSpace F E.Fiber =>
        Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
    (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
      ∃ tR : (p : S4) → E.Fiber p,
        SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A tR (R p) (dR p v) = d p (A t p v))) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    ∀ (σ : (p : S4) → TwistedMinus E p), SmoothMinus σ →
      ∃ σR : (p : S4) → TwistedMinus E p,
        SmoothMinus σR ∧ (∀ p : S4, σR (R p) = M p (σ p)) ∧
        (∀ p : S4, S4TwistedDirac.diracMinus E A σR (R p) =
          P p (S4TwistedDirac.diracMinus E A σ p))
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d P M hLeib hTotal hFund hP hM σ hσ
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let dLinear (p : S4StereographicMetric.S4) := (d p).toLinearIsometry.toContinuousLinearMap
  let L (p : S4StereographicMetric.S4) := (M p).toLinearEquiv.toLinearMap
  obtain ⟨σR, hσR, hValue, hJet⟩ :=
    S4OriginalTwistedConnectionRotationCovariance.original_minus_twisted_rotation_preserves_same_tensor_connection
      E A θ dLinear L hLeib hTotal hFund hM σ hσ
  run_tac do
    liftM (b577Boundary "SAME_MINUS_TENSOR_JET")
  refine ⟨σR, hσR, hValue, ?_⟩
  intro p
  let J := S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p
  let K := S4TwistedCovariantDerivative.tensorConnectionMinus E A σR (R p)
  have hApply :
      ∀ v : TangentSpace (𝓡 4) p, K (mfderiv (𝓡 4) (𝓡 4) R p v) = M p (J v) :=
    hJet p
  have hContraction :=
    (original_fiber_contraction E θ p (d p) (P p) (M p) (hP p) (hM p)).2 J K hApply
  rw [S4TwistedDirac.dirac_data_values.2 E A]
  exact hContraction.symm

run_cmd b577Boundary "DECLARATION_2"

run_cmd b577Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameOriginalRawDiracRotationCovariance
