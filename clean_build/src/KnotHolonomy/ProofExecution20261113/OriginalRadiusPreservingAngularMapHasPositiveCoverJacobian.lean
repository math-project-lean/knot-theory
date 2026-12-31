import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
open Set Filter Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B838:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_96821dc998be_B838_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B838" then
    IO.FS.withFile "B838_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4

private def unitNormal (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private def normalMap (n : ℕ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * unitNormal z ^ n

private def normalVariation (n : ℕ) (u v : ℂ) : ℂ :=
  let a := star u * v
  u ^ n * ((a.re : ℂ) + (n : ℂ) * (a.im : ℂ) * Complex.I)

private theorem norm_unitNormal {z : ℂ} (hz : z ≠ 0) : ‖unitNormal z‖ = 1 := by
  rw [unitNormal, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

private theorem norm_normalMap (n : ℕ) (z : ℂ) : ‖normalMap n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, normalMap]
  · rw [normalMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      norm_pow, norm_unitNormal hz, one_pow, mul_one]

private theorem smooth_radiusComplex {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)

private theorem smooth_unitNormal {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ unitNormal z := by
  unfold unitNormal
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).mul
    ((smooth_radiusComplex hz).fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

private theorem smooth_normalMap (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (normalMap n) z :=
  (smooth_radiusComplex hz).mul ((smooth_unitNormal hz).pow n)

private theorem radius_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun t : ℂ => ‖t‖) z v = (star (unitNormal z) * v).re := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  rw [hs.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
  rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply']
  change 1 / (2 * ‖z‖) * (2 * (star z * v).re) = _
  have hStar : star (unitNormal z) = star z / (‖z‖ : ℂ) := by
    rw [unitNormal, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [hStar, div_mul_eq_mul_div₀ (star z) v (‖z‖ : ℂ), Complex.div_ofReal_re]
  field_simp

private theorem radiusComplex_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v =
      (((star (unitNormal z) * v).re : ℝ) : ℂ) := by
  have hd := (contDiffAt_norm (𝕜 := ℂ) (n := ∞) hz).differentiableAt (by simp)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z = _ at h
  rw [h]
  change ((fderiv ℝ (fun t : ℂ => ‖t‖) z v : ℝ) : ℂ) = _
  rw [radius_fderiv hz]

private theorem radius_mul_unitNormal (t : ℂ) : (‖t‖ : ℂ) * unitNormal t = t := by
  by_cases ht : t = 0
  · simp [ht, unitNormal]
  · rw [unitNormal, mul_comm, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)

private theorem normalMap_fderiv (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (normalMap n) z v = normalVariation n (unitNormal z) v := by
  let r : ℂ := ‖z‖
  let u : ℂ := unitNormal z
  let a : ℂ := star u * v
  let du : ℂ := fderiv ℝ unitNormal z v
  have hrDiff := (smooth_radiusComplex hz).differentiableAt (by simp)
  have huDiff := (smooth_unitNormal hz).differentiableAt (by simp)
  have hRadius : fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v = (a.re : ℂ) :=
    radiusComplex_fderiv hz v
  have hprod := (hrDiff.hasFDerivAt.mul huDiff.hasFDerivAt).fderiv
  have hFun : (fun t : ℂ => (‖t‖ : ℂ) * unitNormal t) = id := funext radius_mul_unitNormal
  change fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ) * unitNormal t) z = _ at hprod
  rw [hFun, fderiv_id] at hprod
  have hp := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hprod.symm
  change r * du + u * fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v = v at hp
  rw [hRadius] at hp
  have hUnit : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_unitNormal hz]
    norm_num
  have hv : u * a = v := by
    change u * (star u * v) = v
    rw [← mul_assoc, hUnit, one_mul]
  have hImag : a - (a.re : ℂ) = (a.im : ℂ) * Complex.I := by
    rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
  have hdu : r * du = u * ((a.im : ℂ) * Complex.I) := by
    calc
      r * du = v - u * (a.re : ℂ) := eq_sub_of_add_eq hp
      _ = u * (a - (a.re : ℂ)) := by rw [mul_sub, hv]
      _ = _ := by rw [hImag]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hD := (hrDiff.hasFDerivAt.mul (huDiff.hasFDerivAt.pow (k + 1))).fderiv
  change fderiv ℝ (normalMap (k + 1)) z = _ at hD
  rw [hD]
  change r * ((k + 1 : ℕ) • u ^ (k + 1 - 1) * du) +
    u ^ (k + 1) * fderiv ℝ (fun t : ℂ => (‖t‖ : ℂ)) z v =
      u ^ (k + 1) * ((a.re : ℂ) + ((k + 1 : ℕ) : ℂ) * (a.im : ℂ) * Complex.I)
  rw [hRadius]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, pow_succ]
  calc
    _ = ((k + 1 : ℕ) : ℂ) * u ^ k * (r * du) + u ^ k * u * (a.re : ℂ) := by ring
    _ = _ := by rw [hdu]; ring

run_cmd recordBoundary "ACTUAL_COMPLEX_NORMAL_SMOOTH_AND_DERIVATIVE"


private def normalInput (x : E4) : ℂ :=
  (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def coordinate (i : Fin 4) : E4 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def normalInputCLM : E4 →L[ℝ] ℂ :=
  (coordinate 2).smulRight (1 : ℂ) + (coordinate 3).smulRight Complex.I

private theorem normalInputCLM_coe : (normalInputCLM : E4 → ℂ) = normalInput := by
  funext x
  change (x 2 : ℝ) • (1 : ℂ) + (x 3 : ℝ) • Complex.I = _
  simp [normalInput, Complex.real_smul]

private def coverMap (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (normalMap n (normalInput x)).re, (normalMap n (normalInput x)).im]

private theorem coverMap_smooth (n : ℕ) (x : E4) (hx : normalInput x ≠ 0) :
    ContDiffAt ℝ ∞ (coverMap n) x := by
  have hZ : ContDiffAt ℝ ∞ normalInput x := by
    rw [← normalInputCLM_coe]
    exact normalInputCLM.contDiff.contDiffAt
  have hN := (smooth_normalMap n hx).comp x hZ
  refine (contDiffAt_piLp 2).2 ?_
  intro i
  fin_cases i
  · exact (coordinate 0).contDiff.contDiffAt
  · exact (coordinate 1).contDiff.contDiffAt
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hN
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hN

private theorem coverMap_norm (n : ℕ) (x : E4) : ‖coverMap n x‖ = ‖x‖ := by
  let w := normalMap n (normalInput x)
  have hN : Complex.normSq w = Complex.normSq (normalInput x) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact congrArg (fun r : ℝ => r ^ 2) (norm_normalMap n (normalInput x))
  have hre : (normalInput x).re = x 2 := by simp [normalInput, Complex.mul_re]
  have him : (normalInput x).im = x 3 := by simp [normalInput, Complex.mul_im]
  rw [Complex.normSq_apply, Complex.normSq_apply, hre, him] at hN
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Real.norm_eq_abs, sq_abs]
  change x 0 ^ 2 + (x 1 ^ 2 + (w.re ^ 2 + w.im ^ 2)) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2))
  nlinarith only [hN]

private theorem coverMap_fderiv (n : ℕ) (hn : 0 < n) (x : E4) (hx : normalInput x ≠ 0)
    (v : E4) (i : Fin 4) :
    (fderiv ℝ (coverMap n) x v) i =
      ![v 0, v 1, (normalVariation n (unitNormal (normalInput x)) (normalInput v)).re,
        (normalVariation n (unitNormal (normalInput x)) (normalInput v)).im] i := by
  have hDiff : DifferentiableAt ℝ (coverMap n) x :=
    (coverMap_smooth n x hx).differentiableAt (by simp)
  have hp (j : Fin 4) :
      fderiv ℝ (fun y => coverMap n y j) x v = (fderiv ℝ (coverMap n) x v) j := by
    have h := ((coordinate j).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L v) h
  have hR : HasFDerivAt normalInput normalInputCLM x := by
    rw [← normalInputCLM_coe]
    exact normalInputCLM.hasFDerivAt
  have hN :=
    ((smooth_normalMap n hx).differentiableAt (by simp)).hasFDerivAt.comp x hR
  fin_cases i
  · change (fderiv ℝ (coverMap n) x v) 0 = v 0
    rw [← hp 0]
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L v)
      ((coordinate 0).hasFDerivAt (x := x)).fderiv
  · change (fderiv ℝ (coverMap n) x v) 1 = v 1
    rw [← hp 1]
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L v)
      ((coordinate 1).hasFDerivAt (x := x)).fderiv
  · change (fderiv ℝ (coverMap n) x v) 2 = (normalVariation n (unitNormal (normalInput x)) (normalInput v)).re
    rw [← hp 2]
    have hd := congrArg (fun L : E4 →L[ℝ] ℝ => L v)
      (Complex.reCLM.hasFDerivAt.comp x hN).fderiv
    change fderiv ℝ (fun y => (normalMap n (normalInput y)).re) x v =
      (fderiv ℝ (normalMap n) (normalInput x) (normalInputCLM v)).re at hd
    change fderiv ℝ (fun y => (normalMap n (normalInput y)).re) x v = _
    rw [hd, normalInputCLM_coe, normalMap_fderiv n hn hx]
  · change (fderiv ℝ (coverMap n) x v) 3 = (normalVariation n (unitNormal (normalInput x)) (normalInput v)).im
    rw [← hp 3]
    have hd := congrArg (fun L : E4 →L[ℝ] ℝ => L v)
      (Complex.imCLM.hasFDerivAt.comp x hN).fderiv
    change fderiv ℝ (fun y => (normalMap n (normalInput y)).im) x v =
      (fderiv ℝ (normalMap n) (normalInput x) (normalInputCLM v)).im at hd
    change fderiv ℝ (fun y => (normalMap n (normalInput y)).im) x v = _
    rw [hd, normalInputCLM_coe, normalMap_fderiv n hn hx]

run_cmd recordBoundary "ACTUAL_ORDERED_COORDINATE_DIFFERENTIAL_AND_RADIUS"

private def normalMatrix (n : ℕ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(normalVariation n u 1).re, (normalVariation n u Complex.I).re;
    (normalVariation n u 1).im, (normalVariation n u Complex.I).im]

private theorem normalMatrix_det (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    (normalMatrix n u).det = (n : ℝ) := by
  calc
    _ = (n : ℝ) * Complex.normSq u * Complex.normSq (u ^ n) := by
      simp only [normalMatrix, Matrix.det_fin_two_of, normalVariation, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring
    _ = _ := by rw [← Complex.sq_norm, ← Complex.sq_norm, norm_pow, hu, one_pow, one_pow,
      one_pow, mul_one, mul_one]

private theorem original_basis_apply (i j : Fin 4) :
    S4StereographicMetric.basis j i = if i = j then 1 else 0 := by
  simp [S4StereographicMetric.basis, PiLp.single_apply]

private theorem ordered_det (n : ℕ) (hn : 0 < n) (x : E4) (hx : normalInput x ≠ 0) :
    (Matrix.of (fun i j : Fin 4 =>
      (fderiv ℝ (coverMap n) x (S4StereographicMetric.basis j)) i) :
      Matrix (Fin 4) (Fin 4) ℝ).det = (n : ℝ) := by
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j => (fderiv ℝ (coverMap n) x (S4StereographicMetric.basis j)) i)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let u := unitNormal (normalInput x)
  have hLeft (i : Fin 2) : e (Sum.inl i) = ![(0 : Fin 4), 1] i := by
    fin_cases i <;> rfl
  have hRight (i : Fin 2) : e (Sum.inr i) = ![(2 : Fin 4), 3] i := by
    fin_cases i <;> rfl
  have hBlock : Matrix.reindex e.symm e.symm J =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (normalMatrix n u) := by
    ext i j
    change J (e i) (e j) = _
    rcases i with i | i <;> rcases j with j | j
    all_goals simp only [hLeft, hRight, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    all_goals fin_cases i <;> fin_cases j
    all_goals norm_num [J, u, coverMap_fderiv n hn x hx, original_basis_apply,
      normalInput, normalMatrix, normalVariation, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change J.det = _
  rw [← Matrix.det_reindex_self e.symm J, hBlock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, normalMatrix_det n u (norm_unitNormal hx)]

private theorem determinant_in_original_basis (L : E4 →L[ℝ] E4) :
    LinearMap.det L.toLinearMap = (Matrix.of (fun i j : Fin 4 =>
      (L (S4StereographicMetric.basis j)) i) : Matrix (Fin 4) (Fin 4) ℝ).det := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B]
  congr 1

run_cmd recordBoundary "ACTUAL_POSITIVE_BLOCK_DETERMINANT"



theorem the_original_angular_map_has_its_positive_cover_jacobian :
let E4 := S4StereographicMetric.E4;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * unit z ^ n;
let Q := fun (n : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal n (z4 x)).re, (normal n (z4 x)).im] : E4);
let regular := {x : E4 | z4 x ≠ 0};
(∀ n : ℕ, ContDiffOn ℝ ∞ (Q n) regular ∧ (∀ x : E4, ‖Q n x‖ = ‖x‖)) ∧
∀ (n : ℕ), 0 < n →
  (∀ z : ℂ, z ≠ 0 → ∀ v : ℂ,
    let a := (star (unit z)) * v;
    fderiv ℝ (normal n) z v =
      unit z ^ n * ((a.re : ℂ) + (n : ℂ) * (a.im : ℂ) * Complex.I)) ∧
  ∀ x ∈ regular,
    let D := fderiv ℝ (Q n) x;
    let b := S4StereographicMetric.basis;
    let jac := (Matrix.of (fun i j : Fin 4 => (D (b j)) i) :
      Matrix (Fin 4) (Fin 4) ℝ).det;
    LinearMap.det D.toLinearMap = jac ∧ jac = (n : ℝ) ∧
    0 < LinearMap.det D.toLinearMap ∧
    S4StereographicMetric.conformalDensity (Q n x) *
      LinearMap.det D.toLinearMap = (n : ℝ) * S4StereographicMetric.conformalDensity x := by
  change (∀ n : ℕ, ContDiffOn ℝ ∞ (coverMap n) {x | normalInput x ≠ 0} ∧
    (∀ x : E4, ‖coverMap n x‖ = ‖x‖)) ∧ _
  refine ⟨fun n => ⟨fun x hx => (coverMap_smooth n x hx).contDiffWithinAt,
    coverMap_norm n⟩, ?_⟩
  intro n hn
  refine ⟨fun z hz v => normalMap_fderiv n hn hz v, ?_⟩
  intro x hx
  let L := fderiv ℝ (coverMap n) x
  have hJ := ordered_det n hn x hx
  have hL := determinant_in_original_basis L
  have hP : 0 < LinearMap.det L.toLinearMap := by
    rw [hL, hJ]
    exact_mod_cast hn
  have hDensity : S4StereographicMetric.conformalDensity (coverMap n x) =
      S4StereographicMetric.conformalDensity x := by
    unfold S4StereographicMetric.conformalDensity S4StereographicMetric.conformalFactor
      S4StereographicMetric.denominator
    rw [coverMap_norm]
  refine ⟨hL, hJ, hP, ?_⟩
  change S4StereographicMetric.conformalDensity (coverMap n x) *
      LinearMap.det L.toLinearMap = (n : ℝ) * S4StereographicMetric.conformalDensity x
  rw [hL, hJ, hDensity, mul_comm]


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
