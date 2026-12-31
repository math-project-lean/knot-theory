import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4StereographicCotangentFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open Set Function Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts
open scoped BigOperators Manifold TensorProduct InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

namespace KnotHolonomy.ProofExecution20261113.S4StereographicDiracContraction

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B301:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f11ae58e6e85_B301_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B301" then
    IO.FS.withFile "B301_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem native_normalized_stereographic_basis (c : Bool) (x : E4) :
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (sphereMap c x)),
      ⇑b = nativeFrame c x := by
  let p := sphereMap c x
  let lift : TangentSpace (𝓡 4) p →ₗ[ℝ] E5 :=
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap
  have hOrtho : Orthonormal ℝ (lift ∘ nativeFrame c x) := by
    rw [orthonormal_iff_ite]
    intro i j
    change roundInner p (nativeFrame c x i) (nativeFrame c x j) = _
    exact (physical_frame_energy c x 0).1 i j
  have hIndependent : LinearIndependent ℝ (nativeFrame c x) :=
    LinearIndependent.of_comp lift hOrtho.linearIndependent
  let W := Submodule.span ℝ (range (nativeFrame c x))
  have hFactor : conformalFactor x ≠ 0 := (conformalFactor_positive x).ne'
  have hY (i : Fin 4) : nativeTangent c x (basis i) ∈ W := by
    have hFrame : nativeFrame c x i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hScale : conformalFactor x • nativeFrame c x i = nativeTangent c x (basis i) := by
      rw [nativeFrame, smul_smul, mul_inv_cancel₀ hFactor, one_smul]
    rw [← hScale]
    exact Submodule.smul_mem W _ hFrame
  have hSpan : ⊤ ≤ W := by
    intro v _
    have hReconstruct := (S4StereographicCotangentFrame.actual_stereographic_tangent_reconstruction_and_cotangent_energy
      c x).1 v
    rw [← hReconstruct]
    exact Submodule.sum_mem W (fun i _ => Submodule.smul_mem W _ (hY i))
  exact ⟨Basis.mk hIndependent hSpan, Basis.coe_mk hIndependent hSpan⟩

run_cmd recordBoundary "ORIGINAL_NORMALIZED_STEREOGRAPHIC_BASIS_END"

private theorem contraction_term_double_scale {T F G : Type*}
    [TopologicalSpace T] [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    (D : T → F →L[ℂ] G)
    (hLinear : ∀ (v w : T) (s : ℝ) (z : F), D (v + s • w) z = D v z + s • D w z)
    (J : T →L[ℝ] F) (r : ℝ) (v : T) :
    D (r • v) (J (r • v)) = D ((r * r) • v) (J v) := by
  have hZero (z : F) : D 0 z = 0 := by
    have h : D 0 z + 0 = D 0 z + D 0 z := by
      simpa only [one_smul, add_zero] using hLinear 0 0 1 z
    exact (add_left_cancel h).symm
  have hScale (s : ℝ) (w : T) (z : F) : D (s • w) z = s • D w z := by
    simpa only [zero_add, hZero] using hLinear 0 w s z
  calc
    _ = r • D (r • v) (J v) := by
      rw [J.map_smul]
      exact (D (r • v)).toLinearMap.map_smul_of_tower r (J v)
    _ = (r * r) • D v (J v) := by rw [hScale, smul_smul]
    _ = _ := (hScale (r * r) v (J v)).symm

run_cmd recordBoundary "EXACT_TANGENT_AND_SECTION_DOUBLE_SCALING_END"

theorem actual_chiral_dirac_contraction_in_stereographic_directions :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (c : Bool) (x : E4),
      let p := sphereMap c x;
      let Y := fun i : Fin 4 => nativeTangent c x (basis i);
      let q := (conformalFactor x ^ 2)⁻¹;
      (∀ J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p,
        S4TwistedDiracContraction.cliffordContractPlus E p J =
          ∑ i : Fin 4, S4TwistedClifford.twistedCliffordPlus E p (q • Y i) (J (Y i))) ∧
      (∀ J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p,
        S4TwistedDiracContraction.cliffordContractMinus E p J =
          ∑ i : Fin 4, S4TwistedClifford.twistedCliffordMinus E p (q • Y i) (J (Y i))) := by
  intro E c x p Y q
  obtain ⟨frame, hFrame⟩ := native_normalized_stereographic_basis c x
  have hFrameAt (i : Fin 4) : frame i = (conformalFactor x)⁻¹ • Y i :=
    congrFun hFrame i
  have hGram (i j : Fin 4) : roundInner p (frame i) (frame j) = if i = j then 1 else 0 := by
    rw [congrFun hFrame i, congrFun hFrame j]
    exact (physical_frame_energy c x 0).1 i j
  have hFactor : (conformalFactor x)⁻¹ * (conformalFactor x)⁻¹ = q := by
    change _ = (conformalFactor x ^ 2)⁻¹
    rw [← pow_two, inv_pow]
  constructor
  · intro J
    refine (S4TwistedDiracContraction.contraction_frame_independent.1 E p frame hGram J).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [hFrameAt i]
    have hLinear (v w : TangentSpace (𝓡 4) p) (s : ℝ) (z : TwistedPlus E p) :
        S4TwistedClifford.twistedCliffordPlus E p (v + s • w) z =
          S4TwistedClifford.twistedCliffordPlus E p v z +
            s • S4TwistedClifford.twistedCliffordPlus E p w z := by
      simpa only [_root_.add_apply, _root_.smul_apply] using DFunLike.congr_fun
        (S4TwistedClifford.twisted_clifford_real_tangent_linearity.1 E p v w s) z
    have hScaled := contraction_term_double_scale
      (T := TangentSpace (𝓡 4) p) (F := TwistedPlus E p) (G := TwistedMinus E p)
      (S4TwistedClifford.twistedCliffordPlus E p) hLinear J (conformalFactor x)⁻¹ (Y i)
    simpa only [hFactor] using hScaled
  · intro J
    refine (S4TwistedDiracContraction.contraction_frame_independent.2 E p frame hGram J).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [hFrameAt i]
    have hLinear (v w : TangentSpace (𝓡 4) p) (s : ℝ) (z : TwistedMinus E p) :
        S4TwistedClifford.twistedCliffordMinus E p (v + s • w) z =
          S4TwistedClifford.twistedCliffordMinus E p v z +
            s • S4TwistedClifford.twistedCliffordMinus E p w z := by
      simpa only [_root_.add_apply, _root_.smul_apply] using DFunLike.congr_fun
        (S4TwistedClifford.twisted_clifford_real_tangent_linearity.2 E p v w s) z
    have hScaled := contraction_term_double_scale
      (T := TangentSpace (𝓡 4) p) (F := TwistedMinus E p) (G := TwistedPlus E p)
      (S4TwistedClifford.twistedCliffordMinus E p) hLinear J (conformalFactor x)⁻¹ (Y i)
    simpa only [hFactor] using hScaled

run_cmd recordBoundary "BOTH_ACTUAL_STEREOGRAPHIC_JET_CONTRACTIONS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StereographicDiracContraction
