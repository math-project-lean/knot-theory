import KnotHolonomy.ProofExecution20261113.S4NativeSpinLift
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordNamespaced
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.S4ExactTwistedDeckFiberIsometry

universe u

open Set
open Function
open Bundle
open Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B563:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b9740a09a1bd_B563_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B563" then
    IO.FS.withFile "B563_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem same_original_spin_and_fundamental_action_isometric_and_clifford :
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
              S4TwistedClifford.twistedCliffordMinus E q (dR v) (M s)) := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E θ p D
  let q := RoundS4CyclicGeometry.sphereRotate θ p
  let dR := mfderiv (𝓡 4) (𝓡 4) (RoundS4CyclicGeometry.sphereRotate θ) p
  have rotateInverse :
      Function.LeftInverse (RoundS4CyclicGeometry.sphereRotate (-θ))
        (RoundS4CyclicGeometry.sphereRotate θ) := by
    intro x
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel,
      RoundS4CyclicGeometry.sphereRotate_zero]
  have fiberSurjective {V : RoundS4CyclicGeometry.S4 → Type}
      (lift : ∀ x, V x → V (RoundS4CyclicGeometry.sphereRotate θ x))
      (hTotal : Function.Surjective (fun z : Bundle.TotalSpace S4NativeSpinBundles.H2 V =>
        Bundle.TotalSpace.mk' S4NativeSpinBundles.H2
          (RoundS4CyclicGeometry.sphereRotate θ z.proj) (lift z.proj z.snd))) :
      Function.Surjective (lift p) := by
    intro w
    obtain ⟨⟨x, z⟩, hz⟩ := hTotal (Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 q w)
    have hxp : x = p := rotateInverse.injective (congrArg Bundle.TotalSpace.proj hz)
    subst x
    exact ⟨z, Bundle.TotalSpace.mk_inj.mp hz⟩
  have plusSurj : Function.Surjective (S4NativeSpinLift.liftPlus θ p) :=
    fiberSurjective (fun x z => S4NativeSpinLift.liftPlus θ x z)
      (S4NativeSpinLift.total_inverse θ).2.1.surjective
  have minusSurj : Function.Surjective (S4NativeSpinLift.liftMinus θ p) :=
    fiberSurjective (fun x z => S4NativeSpinLift.liftMinus θ x z)
      (S4NativeSpinLift.total_inverse θ).2.2.2.surjective
  let plusLift : S4NativeSpinBundles.NativePlus p →ₗᵢ[ℂ] S4NativeSpinBundles.NativePlus q :=
    { toLinearMap := S4NativeSpinLift.liftPlus θ p
      norm_map' := (S4NativeSpinLift.fiber_norm θ p).1 }
  let minusLift : S4NativeSpinBundles.NativeMinus p →ₗᵢ[ℂ] S4NativeSpinBundles.NativeMinus q :=
    { toLinearMap := S4NativeSpinLift.liftMinus θ p
      norm_map' := (S4NativeSpinLift.fiber_norm θ p).2 }
  let plusEquiv := LinearIsometryEquiv.ofSurjective plusLift plusSurj
  let minusEquiv := LinearIsometryEquiv.ofSurjective minusLift minusSurj
  run_tac do
    liftM (recordBoundary "ORIGINAL_SPIN_FIBER_ISOMETRIES")
  let P : S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E q :=
    TensorProduct.congrIsometry plusEquiv D
  let M : S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E q :=
    TensorProduct.congrIsometry minusEquiv D
  have hP (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p) :
      P (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] D s :=
    TensorProduct.congr_tmul plusEquiv.toLinearEquiv D.toLinearEquiv z s
  have hM (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p) :
      M (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] D s :=
    TensorProduct.congr_tmul minusEquiv.toLinearEquiv D.toLinearEquiv z s
  refine ⟨P, M, hP, hM, ?_, ?_⟩
  · intro v s
    let left : S4LocalTwistedCharts.TwistedPlus E p →ₗ[ℂ] S4LocalTwistedCharts.TwistedMinus E q :=
      M.toLinearEquiv.toLinearMap.comp (S4TwistedClifford.twistedCliffordPlus E p v).toLinearMap
    let right : S4LocalTwistedCharts.TwistedPlus E p →ₗ[ℂ] S4LocalTwistedCharts.TwistedMinus E q :=
      (S4TwistedClifford.twistedCliffordPlus E q (dR v)).toLinearMap.comp P.toLinearEquiv.toLinearMap
    have intertwines : left = right := by
      apply TensorProduct.ext'
      intro z w
      change M (S4TwistedClifford.twistedCliffordPlus E p v (z ⊗ₜ[ℂ] w)) =
        S4TwistedClifford.twistedCliffordPlus E q (dR v) (P (z ⊗ₜ[ℂ] w))
      rw [S4TwistedClifford.twisted_clifford_tmul.1 E p v z w, hM, hP,
        S4TwistedClifford.twisted_clifford_tmul.1]
      exact congrArg (fun t : S4NativeSpinBundles.NativeMinus q => t ⊗ₜ[ℂ] D w)
        (S4NativeSpinLift.clifford_intertwining.1 θ p v z)
    exact DFunLike.congr_fun intertwines s
  · run_tac do
      liftM (recordBoundary "ACTUAL_PLUS_CLIFFORD_INTERTWINES")
    intro v s
    let left : S4LocalTwistedCharts.TwistedMinus E p →ₗ[ℂ] S4LocalTwistedCharts.TwistedPlus E q :=
      P.toLinearEquiv.toLinearMap.comp (S4TwistedClifford.twistedCliffordMinus E p v).toLinearMap
    let right : S4LocalTwistedCharts.TwistedMinus E p →ₗ[ℂ] S4LocalTwistedCharts.TwistedPlus E q :=
      (S4TwistedClifford.twistedCliffordMinus E q (dR v)).toLinearMap.comp M.toLinearEquiv.toLinearMap
    have intertwines : left = right := by
      apply TensorProduct.ext'
      intro z w
      change P (S4TwistedClifford.twistedCliffordMinus E p v (z ⊗ₜ[ℂ] w)) =
        S4TwistedClifford.twistedCliffordMinus E q (dR v) (M (z ⊗ₜ[ℂ] w))
      rw [S4TwistedClifford.twisted_clifford_tmul.2 E p v z w, hP, hM,
        S4TwistedClifford.twisted_clifford_tmul.2]
      exact congrArg (fun t : S4NativeSpinBundles.NativePlus q => t ⊗ₜ[ℂ] D w)
        (S4NativeSpinLift.clifford_intertwining.2 θ p v z)
    exact DFunLike.congr_fun intertwines s

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ExactTwistedDeckFiberIsometry






