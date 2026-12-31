import KnotHolonomy.ProofExecution20261113.S4ExactTwistedDeckFiberIsometry
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction

noncomputable section
open Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open scoped _root_.Topology

private def b571Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B571:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9317d374f764_B571_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B571" then
    IO.FS.withFile "B571_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b571Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4OriginalRotationCliffordContraction

private theorem transported_round_basis (θ : ℝ) (p : RoundS4CyclicGeometry.S4) :
    let q := RoundS4CyclicGeometry.sphereRotate θ p
    let dR := mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p
    ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
      (c : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)),
      (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 4, S4StereographicMetric.roundInner q (c i) (c j) = if i = j then 1 else 0) ∧
      ∀ i : Fin 4, c i = dR (b i) := by
  classical
  intro q dR
  let E5 := S4StereographicMetric.E5
  let ambient := S4NativeProjectedConnection.ambientTangentEquiv
  have hAmbient (z : TangentSpace (𝓡 4) p) :
      (ambient q (dR z) : E5) =
        RoundS4CyclicGeometry.ambientRotate θ (ambient p z : E5) :=
    RoundS4CyclicGeometry.sphereRotate_mfderiv_coe θ p z
  have hInj : Function.Injective dR.toLinearMap := by
    intro v w h
    have hz : (ambient q (dR v) : E5) = (ambient q (dR w) : E5) :=
      congrArg (fun z : TangentSpace (𝓡 4) q => (ambient q z : E5)) h
    rw [hAmbient v, hAmbient w] at hz
    exact (ambient p).injective (Subtype.ext ((RoundS4CyclicGeometry.rotationIsometry θ).injective hz))
  obtain ⟨b, hb⟩ := S4TwistedDiracContraction.round_orthonormal_basis_exists p
  obtain ⟨bq, _⟩ := S4TwistedDiracContraction.round_orthonormal_basis_exists q
  have hDimension : Module.finrank ℝ (TangentSpace (𝓡 4) p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) q) :=
    (Module.finrank_eq_card_basis b).trans (Module.finrank_eq_card_basis bq).symm
  have hSurj : Function.Surjective dR.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDimension).mp hInj
  let e := LinearEquiv.ofBijective dR.toLinearMap ⟨hInj, hSurj⟩
  let c := b.map e
  have hImage (i : Fin 4) : c i = dR (b i) :=
    Module.Basis.map_apply b e i
  have hRound (v w : TangentSpace (𝓡 4) p) :
      S4StereographicMetric.roundInner q (dR v) (dR w) =
        S4StereographicMetric.roundInner p v w := by
    change inner ℝ (ambient q (dR v) : E5) (ambient q (dR w) : E5) =
      inner ℝ (ambient p v : E5) (ambient p w : E5)
    rw [hAmbient v, hAmbient w, RoundS4CyclicGeometry.rotation_inner]
  refine ⟨b, c, hb, ?_, hImage⟩
  intro i j
  rw [hImage i, hImage j, hRound, hb i j]

run_cmd b571Boundary "ACTUAL_TRANSPORTED_ROUND_BASIS"


theorem same_original_rotation_preserves_twisted_clifford_contraction.{u} :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := RoundS4CyclicGeometry.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ) (p : S4),
  let q := RoundS4CyclicGeometry.sphereRotate θ p;
  let dR := mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p;
  ∀ (D : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q),
    ∃ (P : S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E q)
      (M : S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E q),
      (∀ (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p),
        P (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] D s) ∧
      (∀ (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p),
        M (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] D s) ∧
      (∀ (v : TangentSpace (𝓡 4) p) (s : S4LocalTwistedCharts.TwistedPlus E p),
        M (S4TwistedClifford.twistedCliffordPlus E p v s) =
          S4TwistedClifford.twistedCliffordPlus E q (dR v) (P s)) ∧
      (∀ (v : TangentSpace (𝓡 4) p) (s : S4LocalTwistedCharts.TwistedMinus E p),
        P (S4TwistedClifford.twistedCliffordMinus E p v s) =
          S4TwistedClifford.twistedCliffordMinus E q (dR v) (M s)) ∧
      (∀ (J : TangentSpace (𝓡 4) p →L[ℝ] S4LocalTwistedCharts.TwistedPlus E p)
          (K : TangentSpace (𝓡 4) q →L[ℝ] S4LocalTwistedCharts.TwistedPlus E q),
        (∀ v : TangentSpace (𝓡 4) p, K (dR v) = P (J v)) →
        M (S4TwistedDiracContraction.cliffordContractPlus E p J) =
          S4TwistedDiracContraction.cliffordContractPlus E q K) ∧
      (∀ (J : TangentSpace (𝓡 4) p →L[ℝ] S4LocalTwistedCharts.TwistedMinus E p)
          (K : TangentSpace (𝓡 4) q →L[ℝ] S4LocalTwistedCharts.TwistedMinus E q),
        (∀ v : TangentSpace (𝓡 4) p, K (dR v) = M (J v)) →
        P (S4TwistedDiracContraction.cliffordContractMinus E p J) =
          S4TwistedDiracContraction.cliffordContractMinus E q K)
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E θ p D
  let q := RoundS4CyclicGeometry.sphereRotate θ p
  let dR := mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p
  obtain ⟨P, M, hP, hM, hPlus, hMinus⟩ :=
    S4ExactTwistedDeckFiberIsometry.same_original_spin_and_fundamental_action_isometric_and_clifford E θ p D
  obtain ⟨b, c, hb, hc, hImage⟩ := transported_round_basis θ p
  run_tac do
    liftM (b571Boundary "SAME_CHIRAL_ISOMETRIES")
  refine ⟨P, M, hP, hM, hPlus, hMinus, ?_, ?_⟩
  · intro J K hJet
    have hFrom := S4TwistedDiracContraction.contraction_frame_independent.1 E p b hb J
    have hTo := S4TwistedDiracContraction.contraction_frame_independent.1 E q c hc K
    rw [hFrom, hTo]
    have hSum := map_sum M.toLinearEquiv.toLinearMap
      (fun i : Fin 4 => S4TwistedClifford.twistedCliffordPlus E p (b i) (J (b i)))
      Finset.univ
    rw [show M (∑ i : Fin 4, S4TwistedClifford.twistedCliffordPlus E p (b i) (J (b i))) =
      ∑ i : Fin 4, M (S4TwistedClifford.twistedCliffordPlus E p (b i) (J (b i))) from hSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPlus (b i) (J (b i)), hImage i, hJet (b i)]
  · run_tac do
      liftM (b571Boundary "ACTUAL_PLUS_CONTRACTION")
    intro J K hJet
    have hFrom := S4TwistedDiracContraction.contraction_frame_independent.2 E p b hb J
    have hTo := S4TwistedDiracContraction.contraction_frame_independent.2 E q c hc K
    rw [hFrom, hTo]
    have hSum := map_sum P.toLinearEquiv.toLinearMap
      (fun i : Fin 4 => S4TwistedClifford.twistedCliffordMinus E p (b i) (J (b i)))
      Finset.univ
    rw [show P (∑ i : Fin 4, S4TwistedClifford.twistedCliffordMinus E p (b i) (J (b i))) =
      ∑ i : Fin 4, P (S4TwistedClifford.twistedCliffordMinus E p (b i) (J (b i))) from hSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hMinus (b i) (J (b i)), hImage i, hJet (b i)]

run_cmd b571Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalRotationCliffordContraction
