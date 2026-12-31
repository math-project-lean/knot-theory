import KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector
import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section

open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff Manifold TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4GaugeCliffordPositiveASDSelector

private abbrev S4 := S4StereographicMetric.S4
private abbrev H4 := S4NativeSpinBundles.H4
private abbrev GaugeModel := ASDSectors.SU2Model
private abbrev SpinMatrix := S4ChiralCurvatureSelector.M
private abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev AmbientTensor := H4 ⊗[ℂ] GaugeModel
private abbrev PositiveFiber (p : S4) :=
  S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B205:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d20c7d21c2d3_B205_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B205" then
    IO.FS.withFile "B205_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def spinAction : SpinMatrix →ₗ[ℂ] H4 →ₗ[ℂ] H4 :=
  Matrix.toEuclideanLin.toLinearMap

private def gaugeAction : GaugeMatrix →ₗ[ℂ] GaugeModel →ₗ[ℂ] GaugeModel :=
  (ContinuousLinearMap.coeLM ℂ).comp S4NativeSpinBundles.matrixActionComplex.toLinearMap

private def framePair (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (i j : Fin 4) : SpinMatrix :=
  S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)

private theorem spinAction_projected (p : S4) (a : SpinMatrix) (s : PositiveFiber p) :
    spinAction (a * S4AmbientClifford.Pplus p) (s : H4) = spinAction a (s : H4) := by
  have hs : Matrix.toLpLin 2 2 (S4AmbientClifford.Pplus p) (s : H4) = (s : H4) := s.property
  change Matrix.toLpLin 2 2 (a * S4AmbientClifford.Pplus p) (s : H4) =
    Matrix.toLpLin 2 2 a (s : H4)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hs]

private theorem positive_spin_pairs (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (s : PositiveFiber p) :
    (spinAction (framePair p b 0 1) (s : H4) = spinAction (framePair p b 2 3) (s : H4)) ∧
    (spinAction (framePair p b 0 2) (s : H4) = -spinAction (framePair p b 1 3) (s : H4)) ∧
    (spinAction (framePair p b 0 3) (s : H4) = spinAction (framePair p b 1 2) (s : H4)) := by
  let P := S4AmbientClifford.Pplus p
  have hp := S4ChiralCurvatureSelector.positive_chirality_selectors p b ho hb
  change (framePair p b 0 1 * P = framePair p b 2 3 * P) ∧
    (framePair p b 0 2 * P = -(framePair p b 1 3 * P)) ∧
    (framePair p b 0 3 * P = framePair p b 1 2 * P) at hp
  exact ⟨by
    simpa only [P, spinAction_projected] using
      congrArg (fun a : SpinMatrix => spinAction a (s : H4)) hp.1,
    by
      simpa only [P, map_neg, LinearMap.neg_apply, spinAction_projected] using
        congrArg (fun a : SpinMatrix => spinAction a (s : H4)) hp.2.1,
    by
      simpa only [P, spinAction_projected] using
        congrArg (fun a : SpinMatrix => spinAction a (s : H4)) hp.2.2⟩

run_cmd recordBoundary "PROJECTOR_ACTION_END"

private theorem sum_upper_triangle {R : Type*} [AddCommMonoid R] (q : Fin 4 → Fin 4 → R) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then q i j else 0) =
      q 0 1 + q 0 2 + q 0 3 + q 1 2 + q 1 3 + q 2 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.lt_def, Fin.val_zero, Fin.val_succ,
    Fin.isValue, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, zero_add, add_zero]
  have fi1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have fi2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
  have fi3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
  simp only [fi1, fi2, fi3] <;> abel

private def gaugeTerm (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (F : Fin 4 → Fin 4 → GaugeMatrix) (i j : Fin 4) : AmbientTensor →ₗ[ℂ] AmbientTensor :=
  TensorProduct.map (spinAction (framePair p b i j)) (gaugeAction (F i j))

private theorem pure_positive_sum (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (F : Fin 4 → Fin 4 → GaugeMatrix)
    (h01 : F 0 1 + F 2 3 = 0) (h02 : F 0 2 - F 1 3 = 0) (h03 : F 0 3 + F 1 2 = 0)
    (s : PositiveFiber p) (t : GaugeModel) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then gaugeTerm p b F i j else 0)
      ((s : H4) ⊗ₜ[ℂ] t) = 0 := by
  have hp := positive_spin_pairs p b ho hb s
  have hf01 : F 0 1 = -F 2 3 := add_eq_zero_iff_eq_neg.mp h01
  have hf02 : F 0 2 = F 1 3 := sub_eq_zero.mp h02
  have hf03 : F 0 3 = -F 1 2 := add_eq_zero_iff_eq_neg.mp h03
  rw [sum_upper_triangle]
  simp only [LinearMap.add_apply, gaugeTerm, TensorProduct.map_tmul]
  rw [hp.1, hp.2.1, hp.2.2, hf01, hf02, hf03]
  simp only [map_neg, LinearMap.neg_apply, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  abel

run_cmd recordBoundary "PURE_TENSOR_CANCELLATION_END"

theorem positive_ASD_tensor_contraction_eq_zero :
  ∀ (p : S4StereographicMetric.S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h01 : F 0 1 + F 2 3 = 0) (h02 : F 0 2 - F 1 3 = 0)
    (h03 : F 0 3 + F 1 2 = 0),
  let P := S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p);
  let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model;
  let J : (P ⊗[ℂ] ASDSectors.SU2Model) →ₗ[ℂ] W :=
    TensorProduct.map P.subtype LinearMap.id;
  let C : Fin 4 → Fin 4 → W →ₗ[ℂ] W := fun i j =>
    TensorProduct.map
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)))
      (S4NativeSpinBundles.matrixActionComplex (F i j)).toLinearMap;
  ∀ z : P ⊗[ℂ] ASDSectors.SU2Model,
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then C i j else 0) (J z) = 0 := by
  intro p b ho hb F h01 h02 h03
  dsimp only
  let J : (PositiveFiber p ⊗[ℂ] GaugeModel) →ₗ[ℂ] AmbientTensor :=
    TensorProduct.map (PositiveFiber p).subtype LinearMap.id
  let U : AmbientTensor →ₗ[ℂ] AmbientTensor :=
    ∑ i : Fin 4, ∑ j : Fin 4, if i < j then gaugeTerm p b F i j else 0
  intro z
  change U (J z) = 0
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    simp only [J, TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
    exact pure_positive_sum p b ho hb F h01 h02 h03 s t
  | add z w hz hw =>
    rw [map_add, map_add, hz, hw, add_zero]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4GaugeCliffordPositiveASDSelector
