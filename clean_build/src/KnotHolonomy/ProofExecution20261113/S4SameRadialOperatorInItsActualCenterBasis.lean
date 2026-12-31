import KnotHolonomy.ProofExecution20261113.S4SameHeatFrameSplitsIntoAmbientSpinAndFundamentalConnection
import KnotHolonomy.ProofExecution20261113.S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge
import KnotHolonomy.ProofExecution20261113.S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module Manifold
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Manifold Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameRadialOperatorInItsActualCenterBasis

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B730:{stage}:NOT_PASS {stamp}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b7e17ca51c33_B730_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Input := EuclideanSpace ℂ (Fin 8)
private abbrev TensorIndex := (Fin 2 ⊕ Fin 2) × Fin 2
private abbrev TensorSpace := EuclideanSpace ℂ TensorIndex
private abbrev AmbientEnd := Input →L[ℂ] Input
private abbrev NativeEnd := TensorSpace →L[ℂ] TensorSpace
private abbrev Frame := Input →L[ℂ] TensorSpace
private abbrev NativeMatrix := Matrix TensorIndex TensorIndex ℂ

private def nativeEnd : NativeMatrix →L[ℝ] NativeEnd :=
  ((Matrix.toEuclideanLin.trans
    LinearMap.toContinuousLinearMap).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private theorem nativeEnd_mul (A B : NativeMatrix) (v : TensorSpace) :
    nativeEnd (A * B) v = nativeEnd A (nativeEnd B v) := by
  change Matrix.toLpLin 2 2 (A * B) v = (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) v)
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private def composeFrame : Frame →L[ℝ] AmbientEnd →L[ℝ] Frame := by
  letI : FiniteDimensional ℂ Frame :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ)
      (fun _ _ h => ContinuousLinearMap.coe_injective h)
  letI : FiniteDimensional ℝ Frame := FiniteDimensional.trans ℝ ℂ Frame
  letI : FiniteDimensional ℂ AmbientEnd :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ)
      (fun _ _ h => ContinuousLinearMap.coe_injective h)
  letI : FiniteDimensional ℝ AmbientEnd := FiniteDimensional.trans ℝ ℂ AmbientEnd
  exact (LinearMap.mk₂ ℝ (fun J R => J.comp R)
    (fun _ _ _ => by ext; rfl) (fun _ _ _ => by ext; rfl)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)).toContinuousBilinearMap

private def centerRead (B : Basis TensorIndex ℂ Input) : AmbientEnd ≃L[ℝ] NativeMatrix := by
  let e : AmbientEnd ≃ₗ[ℂ] NativeMatrix := LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrixAlgEquiv B).toLinearEquiv
  letI : FiniteDimensional ℝ AmbientEnd :=
    FiniteDimensional.of_injective (e.toLinearMap.restrictScalars ℝ) e.injective
  exact (e.restrictScalars ℝ).toContinuousLinearEquiv

private theorem read_center_matrix (e : Input ≃L[ℂ] TensorSpace) (T : AmbientEnd)
    (C : NativeMatrix) (h : ∀ v : Input, e (T v) = nativeEnd C (e v)) :
    centerRead ((EuclideanSpace.basisFun TensorIndex ℂ).toBasis.map e.symm.toLinearEquiv) T =
      C := by
  let B := (EuclideanSpace.basisFun TensorIndex ℂ).toBasis
  have hC : LinearMap.toMatrix B B (Matrix.toEuclideanLin C) = C := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix B B).apply_symm_apply C
  ext i j
  conv_rhs => rw [← hC]
  change (LinearMap.toMatrixAlgEquiv (B.map e.symm.toLinearEquiv) T.toLinearMap) i j = _
  simp only [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Basis.map_apply]
  change B.repr (e (T (e.symm (B j)))) i = B.repr (nativeEnd C (B j)) i
  rw [h, e.apply_symm_apply]

private def nativeMul : NativeMatrix →L[ℝ] NativeMatrix →L[ℝ] NativeMatrix :=
  (LinearMap.mk₂ ℝ (fun A B : NativeMatrix => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem smooth_native_mul {O : Set E4} {f g : E4 → NativeMatrix}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  change ContDiffOn ℝ ∞ (fun x => nativeMul (f x) (g x)) O
  exact (nativeMul.contDiff.comp_contDiffOn hf).clm_apply hg

private theorem smooth_direction {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set E4} (hO : IsOpen O) {f : E4 → Y} (hf : ContDiffOn ℝ ∞ f O)
    (v : E4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) O := by
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x) O :=
    hf.fderiv_of_isOpen hO (by simp)
  exact hd.clm_apply contDiffOn_const

private theorem read_direction {O : Set E4} (hO : IsOpen O)
    (Φ : AmbientEnd ≃L[ℝ] NativeMatrix) {f : E4 → AmbientEnd} {g : E4 → NativeMatrix}
    (hfg : EqOn (fun x => Φ (f x)) g O) (hg : ContDiffOn ℝ ∞ g O)
    {x : E4} (hx : x ∈ O) (v : E4) :
    Φ (fderiv ℝ f x v) = fderiv ℝ g x v := by
  have hEq : f =ᶠ[𝓝 x] fun y => Φ.symm (g y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact Φ.injective ((hfg hy).trans (Φ.apply_symm_apply (g y)).symm)
  have hg' : DifferentiableAt ℝ g x :=
    ((hg.differentiableOn (by norm_num) x hx).differentiableAt (hO.mem_nhds hx))
  have hChain := (Φ.symm.toContinuousLinearMap.hasFDerivAt.comp x hg'.hasFDerivAt).fderiv
  have hDerivative : fderiv ℝ f x = Φ.symm.toContinuousLinearMap.comp (fderiv ℝ g x) :=
    (hEq.fderiv_eq (𝕜 := ℝ)).trans hChain
  rw [hDerivative]
  exact Φ.apply_symm_apply (fderiv ℝ g x v)

run_cmd recordBoundary "CONSTANT_CENTER_READ_AND_DERIVATIVES"

theorem the_same_local_radial_jet_uses_its_actual_fixed_center_matrix_basis :
let E4 := S4StereographicMetric.E4;
let b := S4StereographicMetric.basis;
let F₈ := EuclideanSpace ℂ (Fin 8);
let M := F₈ →L[ℂ] F₈;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let H := EuclideanSpace ℂ I;
let W := Matrix I I ℂ;
let Vh := (EuclideanSpace.basisFun I ℂ).toBasis;
let dM := fun (i : Fin 4) (f : E4 → M) (x : E4) => fderiv ℝ f x (b i);
let dW := fun (i : Fin 4) (f : E4 → W) (x : E4) => fderiv ℝ f x (b i);
let dR := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) => fderiv ℝ f x (b i);
∀ (O : Set E4), IsOpen O → (0 : E4) ∈ O →
∀ (J : E4 → F₈ →L[ℂ] H) (Jinv : E4 → H →L[ℂ] F₈)
  (J₀ : F₈ ≃L[ℂ] H),
  (∀ v : F₈, J₀ v = J 0 v) →
  (∀ x ∈ O, ∀ v : F₈, Jinv x (J x v) = v) →
  (∀ x ∈ O, ∀ v : H, J x (Jinv x v) = v) →
∀ (Γ : Fin 4 → E4 → M) (Rpar V : E4 → M)
  (Λ : Fin 4 → E4 → W) (Rn Rni Vn : E4 → W),
  ContDiffOn ℝ ∞ J O →
  (∀ i, ContDiffOn ℝ ∞ (Γ i) O ∧ ContDiffOn ℝ ∞ (Λ i) O) →
  ContDiffOn ℝ ∞ Rpar O → ContDiffOn ℝ ∞ V O →
  ContDiffOn ℝ ∞ Rn O → ContDiffOn ℝ ∞ Rni O → ContDiffOn ℝ ∞ Vn O →
  (∀ x ∈ O, ∀ (i : Fin 4) (v : F₈),
    (fderiv ℝ J x (b i)) v + Matrix.toEuclideanLin (Λ i x) (J x v) = J x (Γ i x v)) →
  (∀ x ∈ O, ∀ v : H,
    J x (Rpar x (Jinv 0 v)) = Matrix.toEuclideanLin (Rn x) v ∧
    J 0 ((Rpar x).adjoint (Jinv x v)) = Matrix.toEuclideanLin (Rni x) v) →
  (∀ x ∈ O, ∀ v : F₈, J x (V x v) = Matrix.toEuclideanLin (Vn x) (J x v)) →
∀ (a : E4 → ℝ) (gInv : Fin 4 → Fin 4 → E4 → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  ContDiffOn ℝ ∞ a O → (∀ x ∈ O, a x ≠ 0) →
  (∀ i j, ContDiffOn ℝ ∞ (gInv i j) O) →
  (∀ k i j, ContDiffOn ℝ ∞ (LC k i j) O) →
let fBasis := Vh.map J₀.symm.toLinearEquiv;
let readM := fun T : M => LinearMap.toMatrixAlgEquiv fBasis T.toLinearMap;
let A := fun (i : Fin 4) (x : E4) => (Rpar x).adjoint * (dM i Rpar x + Γ i x * Rpar x);
let Vr := fun (x : E4) => (Rpar x).adjoint * V x * Rpar x;
let An := fun (i : Fin 4) (x : E4) => Rni x * (dW i Rn x + Λ i x * Rn x);
let Vnr := fun (x : E4) => Rni x * Vn x * Rn x;
let L := fun (x : E4) => ∑ i : Fin 4, ∑ j : Fin 4, gInv i j x •
  (dM i (A j) x + ((a x)⁻¹ * dR i a x) • A j x + ((a x)⁻¹ * dR j a x) • A i x -
    ∑ k : Fin 4, LC k i j x • A k x);
let Ln := fun (x : E4) => ∑ i : Fin 4, ∑ j : Fin 4, gInv i j x •
  (dW i (An j) x + ((a x)⁻¹ * dR i a x) • An j x + ((a x)⁻¹ * dR j a x) • An i x -
    ∑ k : Fin 4, LC k i j x • An k x);
  (∀ i, ContDiffOn ℝ ∞ (An i) O) ∧ ContDiffOn ℝ ∞ Vnr O ∧ ContDiffOn ℝ ∞ Ln O ∧
  (∀ x ∈ O, (∀ i, readM (A i x) = An i x) ∧ readM (Vr x) = Vnr x ∧ readM (L x) = Ln x) ∧
  (∀ x ∈ O, ∀ i j, readM ((2 : ℝ) • dM i (A j) x) = (2 : ℝ) • dW i (An j) x) ∧
  readM (∑ i : Fin 4, dM i (dM i Vr) 0) = ∑ i : Fin 4, dW i (dW i Vnr) 0 ∧
  readM (∑ i : Fin 4, dM i (dM i L) 0) = ∑ i : Fin 4, dW i (dW i Ln) 0 := by
  intro E4 b F₈ M I H W Vh dM dW dR O hO hZero J Jinv J₀ hCenter hLeft _hRight
    Γ Rpar V Λ Rn Rni Vn hJ hConnections hR _hV hRn hRni hVn hFrame hTransport hVNative
    a gInv LC ha haNonzero hgInv hLC fBasis readM A Vr An Vnr L Ln
  let Φ : M ≃L[ℝ] W := centerRead fBasis
  let afterCenter : W →L[ℝ] Frame :=
    (((ContinuousLinearMap.compL ℂ F₈ H H).flip J₀.toContinuousLinearMap).restrictScalars ℝ).comp
      nativeEnd
  have hForward (x : E4) (hx : x ∈ O) (v : F₈) :
      J x (Rpar x v) = nativeEnd (Rn x) (J₀ v) := by
    have hv := (hTransport x hx (J₀ v)).1
    rw [hCenter v, hLeft 0 hZero v] at hv
    exact hv.trans (congrArg (nativeEnd (Rn x)) (hCenter v).symm)
  have hReverse (x : E4) (hx : x ∈ O) (v : F₈) :
      J₀ ((Rpar x).adjoint v) = nativeEnd (Rni x) (J x v) := by
    have hv := (hTransport x hx (J x v)).2
    rw [hLeft x hx v] at hv
    exact (hCenter _).trans hv
  have hForwardEq : EqOn (fun x => composeFrame (J x) (Rpar x)) (fun x => afterCenter (Rn x)) O := by
    intro x hx
    apply ContinuousLinearMap.ext
    exact hForward x hx
  have hForwardDerivative (x : E4) (hx : x ∈ O) (i : Fin 4) (v : F₈) :
      J x (dM i Rpar x v) + (fderiv ℝ J x (b i)) (Rpar x v) =
        nativeEnd (dW i Rn x) (J₀ v) := by
    have hxN := hO.mem_nhds hx
    have hJ' := (hJ.differentiableOn (by simp) x hx).differentiableAt hxN
    have hR' := (hR.differentiableOn (by simp) x hx).differentiableAt hxN
    have hRn' := (hRn.differentiableOn (by simp) x hx).differentiableAt hxN
    have hLocal : (fun y => composeFrame (J y) (Rpar y)) =ᶠ[𝓝 x] (fun y => afterCenter (Rn y)) := by
      filter_upwards [hxN] with y hy
      exact hForwardEq hy
    have hAfter : fderiv ℝ (fun y => afterCenter (Rn y)) x =
        afterCenter.comp (fderiv ℝ Rn x) :=
      (afterCenter.hasFDerivAt.comp x hRn'.hasFDerivAt).fderiv
    have hSame := hLocal.fderiv_eq (𝕜 := ℝ)
    rw [composeFrame.fderiv_of_bilinear hJ' hR', hAfter] at hSame
    exact congrArg (fun d : E4 →L[ℝ] Frame => d (b i) v) hSame
  have hNativeAdd (P Q : W) (v : H) :
      nativeEnd (P + Q) v = nativeEnd P v + nativeEnd Q v := by
    rw [map_add, add_apply]
  -- The moving-frame derivative combines with the connection term before the reverse read.
  have hCovariantTransport (x : E4) (hx : x ∈ O) (i : Fin 4) (v : F₈) :
      J x ((dM i Rpar x + Γ i x * Rpar x) v) =
        nativeEnd (dW i Rn x + Λ i x * Rn x) (J₀ v) := by
    change J x (dM i Rpar x v + Γ i x (Rpar x v)) = _
    rw [map_add, ← hFrame x hx i (Rpar x v), ← add_assoc, hForwardDerivative x hx i v]
    change nativeEnd (dW i Rn x) (J₀ v) + nativeEnd (Λ i x) (J x (Rpar x v)) = _
    rw [hForward x hx v, hNativeAdd, nativeEnd_mul]
  have hReadA (i : Fin 4) : EqOn (fun x => Φ (A i x)) (An i) O := by
    intro x hx
    apply read_center_matrix J₀
    intro v
    change J₀ ((Rpar x).adjoint ((dM i Rpar x + Γ i x * Rpar x) v)) =
      nativeEnd (Rni x * (dW i Rn x + Λ i x * Rn x)) (J₀ v)
    rw [hReverse x hx, hCovariantTransport x hx, nativeEnd_mul]
  have hReadV : EqOn (fun x => Φ (Vr x)) Vnr O := by
    intro x hx
    apply read_center_matrix J₀
    intro v
    change J₀ ((Rpar x).adjoint (V x (Rpar x v))) = nativeEnd (Rni x * Vn x * Rn x) (J₀ v)
    rw [hReverse x hx]
    have hv : J x (V x (Rpar x v)) = nativeEnd (Vn x) (J x (Rpar x v)) :=
      hVNative x hx (Rpar x v)
    rw [hv, hForward x hx v, nativeEnd_mul, nativeEnd_mul]
  have hAn (i : Fin 4) : ContDiffOn ℝ ∞ (An i) O := by
    exact smooth_native_mul hRni ((smooth_direction hO hRn (b i)).add
      (smooth_native_mul (hConnections i).2 hRn))
  have hVnr : ContDiffOn ℝ ∞ Vnr O := smooth_native_mul (smooth_native_mul hRni hVn) hRn
  have hReadDerivative (x : E4) (hx : x ∈ O) (i j : Fin 4) :
      Φ (dM i (A j) x) = dW i (An j) x := read_direction hO Φ (hReadA j) (hAn j) hx (b i)
  have hWeight (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => (a x)⁻¹ * dR i a x) O :=
    (ha.inv haNonzero).mul (smooth_direction hO ha (b i))
  have hLn : ContDiffOn ℝ ∞ Ln O := by
    dsimp only [Ln]
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply (hgInv i j).smul
    have hChristoffel :
        ContDiffOn ℝ ∞ (fun x : E4 => ∑ k : Fin 4, LC k i j x • An k x) O := by
      apply ContDiffOn.sum
      intro k _
      exact (hLC k i j).smul (hAn k)
    exact (((smooth_direction hO (hAn j) (b i)).add ((hWeight i).smul (hAn j))).add
      ((hWeight j).smul (hAn i))).sub hChristoffel
  have hReadL : EqOn (fun x => Φ (L x)) Ln O := by
    intro x hx
    have hA (i : Fin 4) : Φ (A i x) = An i x := hReadA i hx
    simp only [L, Ln, map_sum, map_smul, map_add, map_sub, hA, hReadDerivative x hx]
  -- The first derivative agrees on O, so the same fixed read applies to its derivative.
  have hReadLaplacian {f : E4 → M} {g : E4 → W}
      (hfg : EqOn (fun x => Φ (f x)) g O) (hg : ContDiffOn ℝ ∞ g O) :
      Φ (∑ i : Fin 4, dM i (dM i f) 0) = ∑ i : Fin 4, dW i (dW i g) 0 := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hFirst : EqOn (fun x => Φ (dM i f x)) (dW i g) O :=
      fun x hx => read_direction hO Φ hfg hg hx (b i)
    exact read_direction hO Φ hFirst (smooth_direction hO hg (b i)) hZero (b i)
  refine ⟨hAn, hVnr, hLn, ?_, ?_, hReadLaplacian hReadV hVnr, hReadLaplacian hReadL hLn⟩
  · intro x hx
    exact ⟨fun i => hReadA i hx, hReadV hx, hReadL hx⟩
  · intro x hx i j
    change Φ ((2 : ℝ) • dM i (A j) x) = (2 : ℝ) • dW i (An j) x
    rw [map_smul, hReadDerivative x hx i j]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameRadialOperatorInItsActualCenterBasis
