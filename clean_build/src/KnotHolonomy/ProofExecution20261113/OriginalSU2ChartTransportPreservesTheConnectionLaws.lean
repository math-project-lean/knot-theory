import KnotHolonomy.ProofExecution20261113.OriginalSmoothSU2TransitionsBuildTheirNativeSphereBundle
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B893:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a581f3687c57_B893_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B893" then
    IO.FS.withFile "B893_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter Function
open scoped BigOperators

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev Vec (p : Sphere) := TangentSpace (𝓡 4) p
private abbrev ScalarDiff (f : Sphere → ℂ) (p : Sphere) :=
  MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p

private abbrev scalarDerivative (f : Sphere → ℂ) (p : Sphere) (v : Vec p) : ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p v

private abbrev matrixDerivative (f : Sphere → Mat) (p : Sphere) (v : Vec p) : Mat :=
  Matrix.of (fun a b : Fin 2 => scalarDerivative (fun q => f q a b) p v)

private theorem scalarDerivativeAdd {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q + g q) p v =
      scalarDerivative f p v + scalarDerivative g p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv v

private theorem scalarDerivativeSub {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q - g q) p v =
      scalarDerivative f p v - scalarDerivative g p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.sub hg.hasMFDerivAt).mfderiv v

private theorem scalarDerivativeMul {p : Sphere} {f g : Sphere → ℂ}
    (hf : ScalarDiff f p) (hg : ScalarDiff g p) (v : Vec p) :
    scalarDerivative (fun q => f q * g q) p v =
      scalarDerivative f p v * g p + f p * scalarDerivative g p v := by
  have h := DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v
  change scalarDerivative (fun q => f q * g q) p v =
    f p * scalarDerivative g p v + g p * scalarDerivative f p v at h
  exact h.trans (by ring)

private theorem scalarConjugateAt {p : Sphere} {f : Sphere → ℂ}
    (hf : ScalarDiff f p) :
    HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => star (f q)) p
      (Complex.conjCLE.toContinuousLinearMap.comp (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p)) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hC : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C (f p) C :=
    C.hasFDerivAt.hasMFDerivAt
  exact hC.comp p hf.hasMFDerivAt

private theorem matrixDerivativeProduct {p : Sphere} {f g : Sphere → Mat}
    (hf : ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p)
    (hg : ∀ a b : Fin 2, ScalarDiff (fun q => g q a b) p) (v : Vec p) :
    matrixDerivative (fun q => f q * g q) p v =
      matrixDerivative f p v * g p + f p * matrixDerivative g p v := by
  apply Matrix.ext
  intro a b
  have hfun : (fun q => (f q * g q) a b) =
      fun q => f q a 0 * g q 0 b + f q a 1 * g q 1 b := by
    funext q
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
  change scalarDerivative (fun q => (f q * g q) a b) p v = _
  rw [hfun]
  have h₀ : ScalarDiff (fun q => f q a 0 * g q 0 b) p := (hf a 0).mul (hg 0 b)
  have h₁ : ScalarDiff (fun q => f q a 1 * g q 1 b) p := (hf a 1).mul (hg 1 b)
  have hd₀ := scalarDerivativeMul (hf a 0) (hg 0 b) v
  have hd₁ := scalarDerivativeMul (hf a 1) (hg 1 b) v
  refine (scalarDerivativeAdd h₀ h₁ v).trans ((congrArg₂ (· + ·) hd₀ hd₁).trans ?_)
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
  ring

private theorem matrixDerivativeAdjoint {p : Sphere} {f : Sphere → Mat}
    (hf : ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p) (v : Vec p) :
    matrixDerivative (fun q => (f q).conjTranspose) p v =
      (matrixDerivative f p v).conjTranspose := by
  apply Matrix.ext
  intro a b
  exact DFunLike.congr_fun (scalarConjugateAt (hf b a)).mfderiv v

private theorem matrixDerivativeCongr {p : Sphere} {f g : Sphere → Mat}
    (he : f =ᶠ[𝓝 p] g) (v : Vec p) : matrixDerivative f p v = matrixDerivative g p v := by
  apply Matrix.ext
  intro a b
  have he' : (fun q => f q a b) =ᶠ[𝓝 p] fun q => g q a b :=
    he.mono (fun q hq => congrArg (fun M : Mat => M a b) hq)
  exact DFunLike.congr_fun (he'.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))) v

private theorem matrixDerivativeConstant (M : Mat) (p : Sphere) (v : Vec p) :
    matrixDerivative (fun _ => M) p v = 0 := by
  apply Matrix.ext
  intro a b
  change scalarDerivative (fun _ => M a b) p v = 0
  rw [scalarDerivative,mfderiv_const,_root_.zero_apply]
  rfl

run_cmd recordBoundary "ORIGINAL_REAL_MANIFOLD_MATRIX_DIFFERENTIAL"

private theorem unitaryLeft {M : Mat} (h : M ∈ SU) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem unitaryRight {M : Mat} (h : M ∈ SU) : M * M.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp h).1

private theorem traceAdjugateCalculation (M D : Mat) :
    Matrix.trace (M.adjugate * D) =
      D 0 0 * M 1 1 + M 0 0 * D 1 1 - (D 0 1 * M 1 0 + M 0 1 * D 1 0) := by
  rw [Matrix.adjugate_fin_two,Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  change M 1 1 * D 0 0 + (-M 0 1) * D 1 0 +
    ((-M 1 0) * D 0 1 + M 0 0 * D 1 1) = _
  ring

private theorem suDifferential {f : Sphere → Mat} {p : Sphere}
    (hf : ∀ a b : Fin 2, ScalarDiff (fun q => f q a b) p)
    (hSU : ∀ᶠ q in 𝓝 p, f q ∈ SU) (v : Vec p) :
    ((f p).conjTranspose * matrixDerivative f p v).conjTranspose =
      -((f p).conjTranspose * matrixDerivative f p v) ∧
    Matrix.trace ((f p).conjTranspose * matrixDerivative f p v) = 0 := by
  constructor
  · have hAdj (a b : Fin 2) : ScalarDiff (fun q => (f q).conjTranspose a b) p :=
      (scalarConjugateAt (hf b a)).mdifferentiableAt
    have hGerm : (fun q => (f q).conjTranspose * f q) =ᶠ[𝓝 p] fun _ => (1 : Mat) :=
      hSU.mono (fun _ hq => unitaryLeft hq)
    have hZero := (matrixDerivativeCongr hGerm v).trans (matrixDerivativeConstant 1 p v)
    rw [matrixDerivativeProduct hAdj hf, matrixDerivativeAdjoint hf] at hZero
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    exact eq_neg_of_add_eq_zero_left hZero
  · have hValue := hSU.self_of_nhds
    have hDetOne : (f p).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hValue).2
    have hGerm : (fun q => (f q).det) =ᶠ[𝓝 p] fun _ => (1 : ℂ) :=
      hSU.mono (fun _ hq => (Matrix.mem_specialUnitaryGroup_iff.mp hq).2)
    have hZero : scalarDerivative (fun q => (f q).det) p v = 0 := by
      unfold scalarDerivative
      rw [hGerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ)),mfderiv_const]
      simp
      rfl
    have hDetFormula : (fun q => (f q).det) =
        fun q => f q 0 0 * f q 1 1 - f q 0 1 * f q 1 0 :=
      funext (fun q => Matrix.det_fin_two (f q))
    rw [hDetFormula] at hZero
    have hDiag : ScalarDiff (fun q => f q 0 0 * f q 1 1) p := (hf 0 0).mul (hf 1 1)
    have hOff : ScalarDiff (fun q => f q 0 1 * f q 1 0) p := (hf 0 1).mul (hf 1 0)
    have hDeriv := (scalarDerivativeSub hDiag hOff v).symm.trans hZero
    have hParts := congrArg₂ (· - ·) (scalarDerivativeMul (hf 0 0) (hf 1 1) v)
      (scalarDerivativeMul (hf 0 1) (hf 1 0) v)
    have hDetZero := hParts.symm.trans hDeriv
    have hAdjMul : f p * (f p).adjugate = 1 := by
      rw [Matrix.mul_adjugate,hDetOne,one_smul]
    have hAdj : (f p).conjTranspose = (f p).adjugate := by
      calc
        (f p).conjTranspose = (f p).conjTranspose * (f p * (f p).adjugate) := by rw [hAdjMul,mul_one]
        _ = (f p).adjugate := by rw [←mul_assoc,unitaryLeft hValue,one_mul]
    rw [hAdj,traceAdjugateCalculation]
    exact hDetZero

run_cmd recordBoundary "UNITARY_AND_DETERMINANT_DIFFERENTIAL_IN_LIE_ALGEBRA"

private theorem affineComposition {R : Type} [Ring R] (x y ix iy dx dy B : R)
    (h : iy * y = 1) :
    ix * ((iy * (B * y + dy)) * x + dx) =
      (ix * iy) * (B * (y * x) + (dy * x + y * dx)) := by
  have hx : ix * dx = (ix * iy) * (y * dx) := by
    rw [mul_assoc ix iy,←mul_assoc iy y,h,one_mul]
  calc
    ix * ((iy * (B * y + dy)) * x + dx) =
        (ix * iy) * ((B * y + dy) * x) + ix * dx := by noncomm_ring
    _ = (ix * iy) * ((B * y + dy) * x) + (ix * iy) * (y * dx) := by rw [hx]
    _ = (ix * iy) * (B * (y * x) + (dy * x + y * dx)) := by noncomm_ring

set_option linter.unusedVariables false in
theorem the_original_SU2_chart_transport_preserves_the_connection_laws :
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K),
  (∀ i, IsOpen (U i)) → (∀ p : S, ∃ i, p ∈ U i) →
  (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ G) →
  (∀ i p, p ∈ U i → g i i p = 1) →
  (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) →
  let dg := fun (i j : ι) (p : S) (v : TangentSpace (𝓡 4) p) =>
    Matrix.of (fun a b : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g i j x a b) p v));
  let transport := fun (i j : ι) (p : S) (v : TangentSpace (𝓡 4) p) (B : K) =>
    g j i p * (B * g i j p + dg i j p v);
  (∀ i j p, p ∈ U i ∩ U j → ∀ v : TangentSpace (𝓡 4) p, ∀ B : K,
    g i j p * transport i j p v B - B * g i j p = dg i j p v) ∧
  (∀ i p, p ∈ U i → ∀ (v : TangentSpace (𝓡 4) p) (B : K), transport i i p v B = B) ∧
  (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k →
    ∀ (v : TangentSpace (𝓡 4) p) (B : K),
      transport i j p v (transport j k p v B) = transport i k p v B) ∧
  ∀ i j p, p ∈ U i ∩ U j → ∀ (v : TangentSpace (𝓡 4) p) (B : K),
    B.conjTranspose = -B → Matrix.trace B = 0 →
      (transport i j p v B).conjTranspose = -(transport i j p v B) ∧
        Matrix.trace (transport i j p v B) = 0 := by
  intro S _F K G ι U g hOpen _hCover hSmooth hSU hId hCocycle dg transport
  have hAdj (i j : ι) (p : S) (hp : p ∈ U i ∩ U j) :
      g j i p = (g i j p).conjTranspose := by
    have hinv : g j i p * g i j p = 1 :=
      (hCocycle i j i p hp.1 hp.2 hp.1).trans (hId i p hp.1)
    calc
      g j i p = g j i p * (g i j p * (g i j p).conjTranspose) := by
        rw [unitaryRight (hSU i j p hp),mul_one]
      _ = (g i j p).conjTranspose := by rw [←mul_assoc,hinv,one_mul]
  have hDiff (i j : ι) (p : S) (hp : p ∈ U i ∩ U j) (a b : Fin 2) :
      ScalarDiff (fun q => g i j q a b) p :=
    ((hSmooth i j a b).contMDiffAt (((hOpen i).inter (hOpen j)).mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j p hp v B
    change g i j p * (g j i p * (B * g i j p + dg i j p v)) - B * g i j p = _
    rw [hAdj i j p hp,←mul_assoc,unitaryRight (hSU i j p hp),one_mul]
    exact add_sub_cancel_left _ _
  · intro i p hp v B
    have he : g i i =ᶠ[𝓝 p] fun _ => (1 : K) := by
      filter_upwards [(hOpen i).mem_nhds hp] with q hq
      exact hId i q hq
    have hd : dg i i p v = 0 :=
      (matrixDerivativeCongr he v).trans (matrixDerivativeConstant 1 p v)
    change g i i p * (B * g i i p + dg i i p v) = _
    rw [hId i p hp,hd,mul_one,add_zero,one_mul]
  · intro i j k p hi hj hk v B
    have he : (fun q => g j k q * g i j q) =ᶠ[𝓝 p] g i k := by
      filter_upwards [(hOpen i).mem_nhds hi,(hOpen j).mem_nhds hj,(hOpen k).mem_nhds hk] with q hqi hqj hqk
      exact hCocycle i j k q hqi hqj hqk
    have hd :=
      (matrixDerivativeProduct (hDiff j k p ⟨hj,hk⟩) (hDiff i j p ⟨hi,hj⟩) v).symm.trans
        (matrixDerivativeCongr he v)
    have hRightInv : g k j p * g j k p = 1 :=
      (hCocycle j k j p hj hk hj).trans (hId j p hj)
    have h := affineComposition (g i j p) (g j k p) (g j i p) (g k j p)
      (dg i j p v) (dg j k p v) B hRightInv
    change dg j k p v * g i j p + g j k p * dg i j p v = dg i k p v at hd
    rw [hCocycle k j i p hk hj hi,hCocycle i j k p hi hj hk,hd] at h
    exact h
  · intro i j p hp v B hSkew hTrace
    have he : ∀ᶠ q in 𝓝 p, g i j q ∈ SU := by
      filter_upwards [((hOpen i).inter (hOpen j)).mem_nhds hp] with q hq
      exact hSU i j q hq
    have hMaurer := suDifferential (hDiff i j p hp) he v
    let M : K := g i j p
    let dM : K := dg i j p v
    have hM : M ∈ SU := hSU i j p hp
    have hSkew₁ : (M.conjTranspose * B * M).conjTranspose = -(M.conjTranspose * B * M) := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hSkew]
      simp only [mul_neg,neg_mul,mul_assoc]
    have hTrace₁ : Matrix.trace (M.conjTranspose * B * M) = 0 := by
      rw [Matrix.trace_mul_comm (M.conjTranspose * B) M,←mul_assoc,unitaryRight hM,one_mul,hTrace]
    have hTransport : transport i j p v B = M.conjTranspose * B * M + M.conjTranspose * dM := by
      change g j i p * (B * M + dM) = _
      rw [hAdj i j p hp,mul_add,←mul_assoc]
    have hSkew₂ : (M.conjTranspose * dM).conjTranspose = -(M.conjTranspose * dM) := hMaurer.1
    have hTrace₂ : Matrix.trace (M.conjTranspose * dM) = 0 := hMaurer.2
    constructor
    · rw [hTransport,Matrix.conjTranspose_add,hSkew₁,hSkew₂,neg_add]
    · rw [hTransport,Matrix.trace_add,hTrace₁,hTrace₂,add_zero]

run_cmd recordBoundary "ACTUAL_TRANSITION_SIGN_COMPOSITION_AND_SU2_PRESERVATION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws
