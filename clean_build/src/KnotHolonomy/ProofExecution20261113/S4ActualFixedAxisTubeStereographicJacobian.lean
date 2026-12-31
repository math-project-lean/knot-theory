import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
open Set Function Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace ContDiff _root_.Topology Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeStereographicJacobian


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B728:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_87bfc5134d88_B728_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B728" then
    IO.FS.withFile "B728_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E5 := EuclideanSpace ℝ (Fin 5)
private abbrev S4 := Metric.sphere (0 : E5) 1
private abbrev Axis := ↥RoundS4CyclicGeometry.axis
private abbrev Perp (p : S4) := (ℝ ∙ (p : E5))ᗮ
private abbrev eb (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def emb (u : E2) : E4 := !₂[u 0,u 1,0,0]
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def z (x : E4) : ℝ × ℝ := (x 2,x 3)
private def rad (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1^2 + w.2^2)
private def r (x : E4) : ℝ := rad (z x)
private def normal (w : ℝ × ℝ) : E5 :=
  w.1 • EuclideanSpace.single 3 (1 : ℝ) + w.2 • EuclideanSpace.single 4 (1 : ℝ)
private def flat : E4 →L[ℝ] E4 := (show E4 →ₗ[ℝ] E4 from
  { toFun := fun x => !₂[x 0,x 1,0,0]
    map_add' := fun x y => by ext i; fin_cases i <;> simp
    map_smul' := fun a x => by ext i; fin_cases i <;> simp }).toContinuousLinearMap
private def normalL : E4 →L[ℝ] E5 := (show E4 →ₗ[ℝ] E5 from
  { toFun := fun x => normal (z x)
    map_add' := fun x y => by
      simp only [normal, z, PiLp.add_apply, add_smul]
      abel
    map_smul' := fun a x => by simp [normal, z, PiLp.smul_apply, smul_add, smul_smul] }).toContinuousLinearMap

private theorem flat_value (x : E4) : flat x = emb (base x) := by
  ext i
  fin_cases i <;> simp [flat, emb, base]

private theorem flat_on_axisDirection (i : Fin 4) (hi : i.val < 2) : flat (eb i) = eb i := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [flat, eb] at hi ⊢

private theorem flat_on_normalDirection (i : Fin 4) (hi : 2 ≤ i.val) : flat (eb i) = 0 := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [flat, eb] at hi ⊢

private theorem normal_on_axisDirection (i : Fin 4) (hi : i.val < 2) : normalL (eb i) = 0 := by
  fin_cases i <;> simp [normalL, normal, z, eb] at hi ⊢

private theorem normal_on_normalDirection (i : Fin 4) (hi : 2 ≤ i.val) :
    normalL (eb i) = EuclideanSpace.single i.succ (1 : ℝ) := by
  fin_cases i <;> simp [normalL, normal, z, eb] at hi ⊢

private theorem eb_inner (i j : Fin 4) : inner ℝ (eb i) (eb j) = if i = j then 1 else 0 := by
  simp [eb, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem normal_norm (w : ℝ × ℝ) : ‖normal w‖ = rad w := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by positivity : 0 ≤ w.1^2 + w.2^2)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [normal, PiLp.single_apply]

private theorem rad_sq (x : E4) : r x ^ 2 = x 2 ^ 2 + x 3 ^ 2 := Real.sq_sqrt (by positivity)
private theorem r_nonneg (x : E4) : 0 ≤ r x := Real.sqrt_nonneg _

private theorem normal_orthogonal {p : E5} (h3 : p 3 = 0) (h4 : p 4 = 0) (w : ℝ × ℝ) :
    inner ℝ p (normal w) = 0 := by
  simp [normal, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right, h3, h4]

private def normalAt (y : Axis) : E4 →L[ℝ] Perp (y : S4) :=
  (normalL.toLinearMap.codRestrict _ (fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (normal_orthogonal y.property.1 y.property.2 (z x)))).toContinuousLinearMap

private theorem normalAt_norm (y : Axis) (x : E4) : ‖normalAt y x‖ = r x := normal_norm (z x)

private theorem normalAt_tangent_zero (y : Axis) (i : Fin 4) (hi : i.val < 2) :
    normalAt y (eb i) = 0 := Subtype.ext (normal_on_axisDirection i hi)

private theorem normalAt_inner (y : Axis) (x : E4) (i : Fin 4) (hi : 2 ≤ i.val) :
    inner ℝ (normalAt y x) (normalAt y (eb i)) = x i := by
  change inner ℝ (normalL x) (normalL (eb i)) = _
  rw [normal_on_normalDirection i hi, EuclideanSpace.inner_single_right]
  fin_cases i <;> simp [normalL, normal, z] at hi ⊢

private theorem normalAt_basis_inner (y : Axis) (i j : Fin 4) (hj : 2 ≤ j.val) :
    inner ℝ (normalAt y (eb i)) (normalAt y (eb j)) = if i = j then 1 else 0 := by
  exact (normalAt_inner y (eb i) j hj).trans (by simp [eb, PiLp.single_apply, eq_comm])

private theorem directional_line {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

private theorem pythagorean_tangent {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → Y) (hunit : ∀ y, ‖f y‖ = 1) {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    inner ℝ (f x) (fderiv ℝ f x v) = 0 := by
  have hd := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x hf.hasFDerivAt
  have he : (fun y => ‖f y‖ ^ 2) = fun _ => (1 : ℝ) := by funext y; rw [hunit y, one_pow]
  have h := hd.fderiv
  change fderiv ℝ (fun y => ‖f y‖ ^ 2) x = _ at h
  rw [he, fderiv_const_apply] at h
  have hv := DFunLike.congr_fun h v
  have hsum : (0 : ℝ) = inner ℝ (f x) (fderiv ℝ f x v) + inner ℝ (f x) (fderiv ℝ f x v) := by
    simpa only [zero_apply, ContinuousLinearMap.comp_apply, two_smul, add_apply, innerSL_apply_apply] using hv
  linarith

private theorem coordinate_derivative_zero (f : E4 → E5) (k : Fin 5) (h : ∀ y, f y k = 0)
    {x : E4} (hf : DifferentiableAt ℝ f x) (v : E4) : (fderiv ℝ f x v) k = 0 := by
  let A : E5 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 5 => ℝ) k
  have hd := (A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have he : (fun y : E4 => A (f y)) = fun _ => 0 := funext h
  change fderiv ℝ (fun y => A (f y)) x = _ at hd
  rw [he, fderiv_const_apply] at hd
  exact (DFunLike.congr_fun hd v).symm
private def nEntry (x : E4) (i j : Fin 4) : ℝ :=
  let δ := if i = j then (1 : ℝ) else 0
  if r x = 0 then δ else
    Real.sinc (r x)^2 * δ + (1 - Real.sinc (r x)^2) * (x i * x j / (r x)^2)

private def blockEntry (x : E4) (t : ℝ) (i j : Fin 4) : ℝ :=
  if i.val < 2 then if j.val < 2 then if i = j then t else 0 else 0
  else if j.val < 2 then 0 else nEntry x i j

private theorem normal_det (x : E4) :
    Matrix.det (fun i j : Fin 2 => nEntry x (Fin.natAdd 2 i) (Fin.natAdd 2 j)) =
      Real.sinc (r x)^2 := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := fun i j => nEntry x (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  change N.det = _
  rw [Matrix.det_fin_two N]
  by_cases h : r x = 0
  · simp [N, nEntry, h]
  · let A := Real.sinc (r x)^2
    simp only [N, nEntry, ite_eq_right h]
    change (A * 1 + (1 - A) * (x 2 * x 2 / (r x)^2)) *
        (A * 1 + (1 - A) * (x 3 * x 3 / (r x)^2)) -
      (A * 0 + (1 - A) * (x 2 * x 3 / (r x)^2)) *
        (A * 0 + (1 - A) * (x 3 * x 2 / (r x)^2)) = A
    calc
      _ = A^2 + A * (1-A) * ((x 2^2 + x 3^2) / (r x)^2) := by ring
      _ = A := by rw [← rad_sq, div_self (pow_ne_zero _ h)]; ring

private theorem blocks_det (x : E4) (t : ℝ) (gram : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, gram i j = blockEntry x t i j) :
    Matrix.det gram = t^2 * Real.sinc (r x)^2 := by
  let E : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => t)
  let N : Matrix (Fin 2) (Fin 2) ℝ := fun i j => nEntry x (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hBlocks : gram.submatrix E E = Matrix.fromBlocks D 0 0 N := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    all_goals fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, h, E, D, N, blockEntry, finSumFinEquiv, Matrix.fromBlocks]
  rw [← Matrix.det_submatrix_equiv_self E gram, hBlocks, Matrix.det_fromBlocks_zero₂₁]
  rw [show N.det = Real.sinc (r x)^2 from normal_det x]
  simp [D, Matrix.det_diagonal, pow_two]

private theorem gram_determinant (L : E4 →L[ℝ] E4) (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (Matrix.det (fun i j : Fin 4 => a ^ 2 * inner ℝ (L (eb i)) (L (eb j)))) =
      a ^ 4 * |L.det| := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let M := LinearMap.toMatrix B.toBasis B.toBasis L.toLinearMap
  have hM (i j : Fin 4) : M i j = L (eb j) i := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, show B j = eb j from EuclideanSpace.basisFun_apply (Fin 4) ℝ j]
    exact EuclideanSpace.basisFun_repr (ι := Fin 4) (𝕜 := ℝ) (L (eb j)) i
  have hGram : (fun i j : Fin 4 => a ^ 2 * inner ℝ (L (eb i)) (L (eb j))) =
      (a ^ 2) • (Mᵀ * M) := by
    ext i j
    change a ^ 2 * inner ℝ (L (eb i)) (L (eb j)) = a ^ 2 * (Mᵀ * M) i j
    rw [PiLp.inner_apply, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.transpose_apply, hM, RCLike.inner_apply, conj_trivial]
    ring
  have hDet : M.det = L.det := LinearMap.det_toMatrix B.toBasis L.toLinearMap
  rw [hGram, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, hDet]
  rw [show (a ^ 2) ^ 4 * (L.det * L.det) = (a ^ 4 * |L.det|) ^ 2 by
    rw [mul_pow, sq_abs]
    ring]
  exact Real.sqrt_sq (mul_nonneg (pow_nonneg ha 4) (abs_nonneg _))

private theorem radial_inner_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v u w : V) (ρ a b δ s : ℝ) (hρ : ‖v‖ = ρ) (hr : ρ ≠ 0)
    (ha : inner ℝ v u = a) (hb : inner ℝ v w = b) (hδ : inner ℝ u w = δ) :
    let pr := fun u : V => (inner ℝ v u / ‖v‖^2) • v
    inner ℝ (pr u) (pr w) + s^2 * inner ℝ (u - pr u) (w - pr w) =
      s^2 * δ + (1-s^2) * (a*b/ρ^2) := by
  intro pr
  dsimp only [pr]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hρ, ha, hb, hδ]
  rw [real_inner_comm v u, ha]
  field_simp
  ring

run_cmd recordBoundary "ORIGINAL_COORDINATE_SPLIT_AND_MATRIX_DETERMINANTS"

private structure NormalData (p : S4) where
  exp : Perp p → E5
  value : ∀ v, exp v = Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5)
  smooth : ContDiff ℝ ∞ exp
  sincSmooth : ContDiff ℝ ∞ (fun v : Perp p => Real.sinc ‖v‖)
  zeroDeriv : ∀ w, fderiv ℝ exp 0 w = (w : E5)
  nonzeroDeriv : ∀ (v w : Perp p), 0 < ‖v‖ → fderiv ℝ exp v w =
    (inner ℝ v w / ‖v‖) •
      ((-Real.sin ‖v‖) • (p : E5) + (Real.cos ‖v‖ / ‖v‖) • (v : E5)) +
      Real.sinc ‖v‖ • ((w - (inner ℝ v w / ‖v‖^2) • v : Perp p) : E5)
  gram : ∀ v u w,
    let pr := fun u : Perp p => (inner ℝ v u / ‖v‖^2) • v
    inner ℝ (fderiv ℝ exp v u) (fderiv ℝ exp v w) =
      inner ℝ (pr u) (pr w) + Real.sinc ‖v‖^2 * inner ℝ (u - pr u) (w - pr w)

private theorem smooth_radial_factors (y : Axis) (N : NormalData (y : S4)) :
    ContDiff ℝ ∞ (fun x : E4 => Real.cos (r x)) ∧
      ContDiff ℝ ∞ (fun x : E4 => Real.sinc (r x)) := by
  let S := normalAt y
  let ip : E5 →L[ℝ] ℝ := innerSL ℝ ((y : S4) : E5)
  have hUnit : ‖((y : S4) : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp (y : S4).property
  have hCos (x : E4) : ip (N.exp (S x)) = Real.cos (r x) := by
    change inner ℝ ((y : S4) : E5) (N.exp (S x)) = _
    rw [N.value, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hUnit, one_pow]
    have hp : inner ℝ ((y : S4) : E5) (S x : E5) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (S x).property
    rw [hp, mul_one, mul_zero, add_zero, normalAt_norm]
  have hRaw : ContDiff ℝ ∞ (fun x : E4 => ip (N.exp (S x))) :=
    ip.contDiff.comp (N.smooth.comp S.contDiff)
  constructor
  · rw [← funext hCos]
    exact hRaw
  · have hS : ContDiff ℝ ∞ (fun x : E4 => Real.sinc ‖S x‖) := N.sincSmooth.comp S.contDiff
    simpa only [S, normalAt_norm] using hS

private theorem normal_gram_entry (y : Axis) (D : NormalData (y : S4)) (x : E4) (i j : Fin 4)
    (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    inner ℝ (fderiv ℝ D.exp (normalAt y x) (normalAt y (eb i)))
      (fderiv ℝ D.exp (normalAt y x) (normalAt y (eb j))) = nEntry x i j := by
  by_cases hr : r x = 0
  · have hz : normalAt y x = 0 := norm_eq_zero.mp ((normalAt_norm y x).trans hr)
    rw [hz, D.zeroDeriv, D.zeroDeriv]
    exact (normalAt_basis_inner y i j hj).trans (by simp [nEntry, hr])
  · rw [D.gram]
    have hh := radial_inner_2 (normalAt y x) (normalAt y (eb i)) (normalAt y (eb j))
      (r x) (x i) (x j) (if i = j then 1 else 0) (Real.sinc ‖normalAt y x‖)
      (normalAt_norm y x) hr (normalAt_inner y x i hi) (normalAt_inner y x j hj)
      (normalAt_basis_inner y i j hj)
    simpa only [nEntry, ite_eq_right hr, normalAt_norm] using hh

private theorem normal_cross_zero (y : Axis) (D : NormalData (y : S4)) (x w : E4) (a : E5)
    (h3 : a 3 = 0) (h4 : a 4 = 0) (hp : inner ℝ a ((y : S4) : E5) = 0) :
    inner ℝ a (fderiv ℝ D.exp (normalAt y x) (normalAt y w)) = 0 := by
  have hx : inner ℝ a (normalAt y x : E5) = 0 := normal_orthogonal h3 h4 (z x)
  have hw : inner ℝ a (normalAt y w : E5) = 0 := normal_orthogonal h3 h4 (z w)
  by_cases hr : r x = 0
  · have hz : normalAt y x = 0 := norm_eq_zero.mp ((normalAt_norm y x).trans hr)
    simpa only [hz, D.zeroDeriv] using hw
  · have hn : 0 < ‖normalAt y x‖ := by
      rw [normalAt_norm]
      exact lt_of_le_of_ne (r_nonneg x) (Ne.symm hr)
    rw [D.nonzeroDeriv _ _ hn]
    simp only [inner_add_right, real_inner_smul_right, hp, hx, hw, mul_zero, add_zero,
      Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, sub_zero]

private theorem exact_tube_gram
    (Y : E4 → Axis) (g : E4 → E5) (σ : E4 → E5) (k : E4 → ℝ) (D : ∀ p : S4, NormalData p)
    (hY : ∀ x, ((Y x : S4) : E5) = σ (flat x))
    (hg : ∀ x, g x = Real.cos (r x) • ((Y x : S4) : E5) + Real.sinc (r x) • normalL x)
    (hσ : ContDiff ℝ ∞ σ)
    (hMetric : ∀ x u v, inner ℝ (fderiv ℝ σ x u) (fderiv ℝ σ x v) = k x ^ 2 * inner ℝ u v) :
    ContDiff ℝ ∞ g ∧
      ∀ x i j, inner ℝ (fderiv ℝ g x (eb i)) (fderiv ℝ g x (eb j)) =
        blockEntry x (Real.cos (r x)^2 * k (flat x)^2) i j := by
  let A := fun x => ((Y x : S4) : E5)
  have hAS : ContDiff ℝ ∞ A := by
    have hh : A = fun x => σ (flat x) := funext hY
    rw [hh]
    exact hσ.comp flat.contDiff
  obtain ⟨hCos, hSinc⟩ := smooth_radial_factors (Y 0) (D (Y 0 : S4))
  have hgS : ContDiff ℝ ∞ g := by
    rw [funext hg]
    exact (hCos.smul hAS).add (hSinc.smul normalL.contDiff)
  refine ⟨hgS, ?_⟩
  intro x i j
  have hDS (w : E4) : fderiv ℝ A x w = fderiv ℝ σ (flat x) (flat w) := by
    have hA : A = fun y => σ (flat y) := funext hY
    rw [hA]
    exact DFunLike.congr_fun
      ((hσ.differentiable (by simp) (flat x)).hasFDerivAt.comp x flat.hasFDerivAt).fderiv w
  have hgD := hgS.differentiable (by simp) x
  have hAD := hAS.differentiable (by simp) x
  have dT (l : Fin 4) (hl : l.val < 2) :
      fderiv ℝ g x (eb l) = Real.cos (r x) • fderiv ℝ A x (eb l) := by
    let f := fun y : E4 => Real.cos (r x) • A y + Real.sinc (r x) • normalL x
    have hf : HasFDerivAt f (Real.cos (r x) • fderiv ℝ A x) x :=
      (hAD.hasFDerivAt.const_smul (Real.cos (r x))).add_const _
    have he : (fun t : ℝ => g (x + t • eb l)) = fun t : ℝ => f (x + t • eb l) := by
      funext t
      have hn : normalL (x + t • eb l) = normalL x := by
        rw [map_add, map_smul, normal_on_axisDirection l hl, smul_zero, add_zero]
      have hrad : r (x + t • eb l) = r x := by
        exact (normal_norm (z (x + t • eb l))).symm.trans
          ((congrArg norm hn).trans (normal_norm (z x)))
      rw [hg, hrad, hn]
    calc
      _ = deriv (fun t : ℝ => g (x + t • eb l)) 0 := (directional_line hgD _).symm
      _ = deriv (fun t : ℝ => f (x + t • eb l)) 0 := congrArg (fun u => deriv u 0) he
      _ = _ := (directional_line hf.differentiableAt _).trans
        (DFunLike.congr_fun hf.fderiv (eb l))
  let N := normalAt (Y x)
  let P := D (Y x : S4)
  have dN (l : Fin 4) (hl : 2 ≤ l.val) :
      fderiv ℝ g x (eb l) = fderiv ℝ P.exp (N x) (N (eb l)) := by
    have he : (fun t : ℝ => g (x + t • eb l)) = fun t : ℝ => P.exp (N (x + t • eb l)) := by
      funext t
      have ht : flat (x + t • eb l) = flat x := by
        rw [map_add, map_smul, flat_on_normalDirection l hl, smul_zero, add_zero]
      have hfix : A (x + t • eb l) = A x := by
        change ((Y (x + t • eb l) : S4) : E5) = ((Y x : S4) : E5)
        rw [hY, hY, ht]
      rw [hg, P.value]
      change Real.cos (r (x + t • eb l)) • A (x + t • eb l) +
          Real.sinc (r (x + t • eb l)) • normalL (x + t • eb l) =
        Real.cos ‖normalAt (Y x) (x + t • eb l)‖ • A x +
          Real.sinc ‖normalAt (Y x) (x + t • eb l)‖ • normalL (x + t • eb l)
      rw [normalAt_norm, hfix]
    have hf := (P.smooth.differentiable (by simp) (N x)).hasFDerivAt.comp x N.hasFDerivAt
    calc
      _ = deriv (fun t : ℝ => g (x + t • eb l)) 0 := (directional_line hgD _).symm
      _ = deriv (fun t : ℝ => P.exp (N (x + t • eb l))) 0 := congrArg (fun u => deriv u 0) he
      _ = _ := (directional_line hf.differentiableAt _).trans
        (DFunLike.congr_fun hf.fderiv (eb l))
  have hCross (l m : Fin 4) (hl : l.val < 2) (hm : 2 ≤ m.val) :
      inner ℝ (fderiv ℝ g x (eb l)) (fderiv ℝ g x (eb m)) = 0 := by
    rw [dT l hl, dN m hm, real_inner_smul_left]
    have h3 : (fderiv ℝ A x (eb l)) 3 = 0 :=
      coordinate_derivative_zero A 3 (fun y => (Y y).property.1) hAD _
    have h4 : (fderiv ℝ A x (eb l)) 4 = 0 :=
      coordinate_derivative_zero A 4 (fun y => (Y y).property.2) hAD _
    have hp : inner ℝ (fderiv ℝ A x (eb l)) ((Y x : S4) : E5) = 0 := by
      rw [real_inner_comm]
      exact pythagorean_tangent A (fun y => mem_sphere_zero_iff_norm.mp (Y y : S4).property) hAD _
    rw [normal_cross_zero (Y x) P x (eb m) _ h3 h4 hp, mul_zero]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · rw [dT i hi, dT j hj, hDS, hDS, flat_on_axisDirection i hi, flat_on_axisDirection j hj,
      real_inner_smul_left, real_inner_smul_right, hMetric, eb_inner]
    by_cases hij : i = j
    · simp [blockEntry, hj, hij]
      ring
    · simp [blockEntry, hi, hj, hij]
  · simpa only [blockEntry, ite_eq_left hi, ite_eq_right hj] using hCross i j hi (Nat.le_of_not_lt hj)
  · rw [real_inner_comm]
    simpa only [blockEntry, ite_eq_right hi, ite_eq_left hj] using hCross j i hj (Nat.le_of_not_lt hi)
  · rw [dN i (Nat.le_of_not_lt hi), dN j (Nat.le_of_not_lt hj)]
    simpa only [blockEntry, ite_eq_right hi, ite_eq_right hj] using
      normal_gram_entry (Y x) P x i j (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj)
private theorem stereo_gram_chain
    (g : E4 → E5) (chart : E4 → E4) (σ : E4 → E5) (k : E4 → ℝ)
    (hσ : ContDiff ℝ ∞ σ)
    (hMetric : ∀ x u v, inner ℝ (fderiv ℝ σ x u) (fderiv ℝ σ x v) = k x^2 * inner ℝ u v)
    (hpos : ∀ x, 0 ≤ k x) {x : E4}
    (hC : DifferentiableAt ℝ chart x)
    (hE : g =ᶠ[𝓝 x] (fun y => σ (chart y))) :
    Real.sqrt (Matrix.det (fun i j : Fin 4 =>
      inner ℝ (fderiv ℝ g x (eb i)) (fderiv ℝ g x (eb j)))) =
      (k (chart x))^4 * |(fderiv ℝ chart x).det| := by
  let L := fderiv ℝ chart x
  have hD : fderiv ℝ g x = (fderiv ℝ σ (chart x)).comp L :=
    hE.fderiv_eq.trans (((hσ.differentiable (by simp) (chart x)).hasFDerivAt.comp x
      hC.hasFDerivAt).fderiv)
  have hGram : (fun i j : Fin 4 => inner ℝ (fderiv ℝ g x (eb i)) (fderiv ℝ g x (eb j))) =
      (fun i j : Fin 4 => k (chart x)^2 * inner ℝ (L (eb i)) (L (eb j))) := by
    funext i j
    rw [hD]
    exact hMetric (chart x) _ _
  exact (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt A.det) hGram).trans
    (gram_determinant L (k (chart x)) (hpos (chart x)))

private theorem sinc_positive {s : ℝ} (h0 : 0 ≤ s) (hπ : s < Real.pi / 2) : 0 < Real.sinc s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [Real.sinc_of_ne_zero hs]
    have hp : 0 < s := lt_of_le_of_ne h0 (Ne.symm hs)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])) hp

run_cmd recordBoundary "NORMAL_EXPONENTIAL_GRAM_AND_STEREOGRAPHIC_CHAIN_RULE"

private def nativeNormalData (p : S4) : NormalData p :=
  Classical.choice (show Nonempty (NormalData p) from by
    obtain ⟨_, expP, _, hValue, _, _, _, hSmooth, hSinc, _, hZero, hNZ, hGram, _⟩ :=
      S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
    exact ⟨⟨fun v => (expP v : E5), hValue, hSmooth, hSinc, hZero, hNZ, hGram⟩⟩)

private abbrev σ₀ := S4StereographicMetric.sphereMap false
private abbrev τ₀ := RoundS4CyclicGeometry.chartZeroOPH
private abbrev south := S4RoundVolume.southPole

private theorem stereo_zero : RoundS4CyclicGeometry.chartZero = σ₀ :=
  S4StereographicTransitionPositive.actual_chart_transition.1

private theorem stereo_right (x : E4) : τ₀ (σ₀ x) = x := by
  rw [← stereo_zero]
  exact RoundS4CyclicGeometry.chartZero_inverse x

private theorem stereo_left (p : S4) (hp : p ≠ south) : σ₀ (τ₀ p) = p := by
  rw [← stereo_zero]
  exact RoundS4CyclicGeometry.chartZero_leftInverse p (fun h => hp (Subtype.ext h))

private theorem stereo_not_south (x : E4) : σ₀ x ≠ south := by
  have hx : x ∈ τ₀.target := by rw [RoundS4CyclicGeometry.chartZero_target]; trivial
  have he := τ₀.map_target hx
  rw [RoundS4CyclicGeometry.chartZeroOPH_inverse_literal, stereo_zero] at he
  exact fun heq => (RoundS4CyclicGeometry.chartZero_source (σ₀ x)).mp he (congrArg Subtype.val heq)

private theorem sigma_smooth : ContDiff ℝ ∞ (fun x : E4 => (σ₀ x : E5)) := by
  rw [← stereo_zero]
  exact RoundS4CyclicGeometry.chartZeroAmbient_smooth

private theorem sigma_tail (x : E4) (i : Fin 4) :
    (σ₀ x : E5) i.succ = 2 * x i / (1 + ‖x‖^2) := rfl

private theorem sigma_metric (x u v : E4) :
    inner ℝ (fderiv ℝ (fun y : E4 => (σ₀ y : E5)) x u)
      (fderiv ℝ (fun y : E4 => (σ₀ y : E5)) x v) =
      S4StereographicMetric.conformalFactor x ^ 2 * inner ℝ u v := by
  let A := S4StereographicMetric.ambientDerivative false x
  have hd : fderiv ℝ (fun y : E4 => (σ₀ y : E5)) x = A :=
    (S4StereographicMetric.ambient_derivative false x).1.fderiv
  rw [hd]
  have h := (S4StereographicMetric.native_metric false x u v).2.2
  unfold S4StereographicMetric.roundInner at h
  rw [(S4StereographicMetric.native_metric false x u v).1,
    (S4StereographicMetric.native_metric false x v u).1] at h
  exact h

private def embL : E2 →L[ℝ] E4 := (show E2 →ₗ[ℝ] E4 from
  { toFun := emb
    map_add' := fun x y => by ext i; fin_cases i <;> simp [emb]
    map_smul' := fun a x => by ext i; fin_cases i <;> simp [emb] }).toContinuousLinearMap

private def axisChart (x : E2) : Axis := by
  refine ⟨σ₀ (emb x), ?_⟩
  change (σ₀ (emb x) : E5) (2 : Fin 4).succ = 0 ∧ (σ₀ (emb x) : E5) (3 : Fin 4).succ = 0
  exact ⟨(sigma_tail (emb x) 2).trans (by simp [emb]),
    (sigma_tail (emb x) 3).trans (by simp [emb])⟩

private theorem axisChart_continuous : Continuous axisChart := by
  have h : Continuous (fun x : E2 => (σ₀ (emb x) : E5)) := sigma_smooth.continuous.comp embL.continuous
  exact (h.subtype_mk _).subtype_mk _

private theorem axisChart_injective : Function.Injective axisChart := by
  intro x y h
  have he : emb x = emb y :=
    (stereo_right (emb x)).symm.trans
      ((congrArg (fun p : Axis => τ₀ (p : S4)) h).trans (stereo_right (emb y)))
  ext i
  fin_cases i
  · exact congrArg (fun w : E4 => w 0) he
  · exact congrArg (fun w : E4 => w 1) he

private theorem axisChart_range : Set.range axisChart = {p : Axis | (p : S4) ≠ south} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact stereo_not_south (emb x)
  · intro hy
    let x := τ₀ (y : S4)
    have hi : σ₀ x = (y : S4) := stereo_left _ hy
    have hz (i : Fin 4) (h : (y : E5) i.succ = 0) : x i = 0 := by
      have hw := (sigma_tail x i).symm.trans
        ((congrArg (fun p : S4 => (p : E5) i.succ) hi).trans h)
      have hd : (1 : ℝ) + ‖x‖^2 ≠ 0 := by positivity
      have h' := (div_eq_zero_iff.mp hw).resolve_right hd
      linarith
    have h2 : x 2 = 0 := hz 2 y.property.1
    have h3 : x 3 = 0 := hz 3 y.property.2
    have hb : emb (base x) = x := by
      ext i
      fin_cases i <;> simp [emb, base, h2, h3]
    refine ⟨base x, Subtype.ext ?_⟩
    change σ₀ (emb (base x)) = (y : S4)
    rw [hb, hi]

private def normalSize (p : S4) : ℝ := rad ((p : E5) 3, (p : E5) 4)
private def omitted (p : S4) : Prop := (p : E5) 1 = 0 ∧ (p : E5) 2 = 0 ∧ (p : E5) 0 ≤ 0
private def Tube (ε : ℝ) : Set S4 := {p | normalSize p < Real.sin ε}
private def Disk (ε : ℝ) : Set (Axis × (ℝ × ℝ)) := {q | rad q.2 < ε}
private def Uset (ε : ℝ) : Set E4 := {x | r x < ε}
private def axesNormal (x : E4) : Axis × (ℝ × ℝ) := (axisChart (base x), z x)
private def coordJoin (x : E2) (w : ℝ × ℝ) : E4 := !₂[x 0,x 1,w.1,w.2]

private theorem base_join (x : E2) (w : ℝ × ℝ) : base (coordJoin x w) = x := by
  ext i
  fin_cases i <;> simp [base, coordJoin]

private theorem normal_join (x : E2) (w : ℝ × ℝ) : z (coordJoin x w) = w := by
  exact rfl

private theorem join_split (x : E4) : coordJoin (base x) (z x) = x := by
  ext i
  fin_cases i <;> simp [coordJoin, base, z]

private theorem axesNormal_injective : Injective axesNormal := by
  intro x y h
  have hx : base x = base y := axisChart_injective (congrArg Prod.fst h)
  have hy : z x = z y := congrArg Prod.snd h
  rw [← join_split x, ← join_split y, hx, hy]

private theorem south_omitted : omitted south := by
  norm_num [omitted, S4RoundVolume.southPole, RoundS4CyclicGeometry.north, PiLp.single_apply]

private theorem axis_south_iff (y : Axis) : omitted (y : S4) ↔ (y : S4) = south := by
  refine ⟨?_, fun h => h ▸ south_omitted⟩
  rintro ⟨h1,h2,h0⟩
  have h3 : (y : E5) 3 = 0 := y.property.1
  have h4 : (y : E5) 4 = 0 := y.property.2
  have hu : ‖(y : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp (y : S4).property
  have hh := (EuclideanSpace.real_norm_sq_eq (y : E5)).symm
  rw [hu] at hh
  simp [Fin.sum_univ_succ, h1, h2, h3, h4] at hh
  have hzero : -(y : E5) 0 = 1 := (sq_eq_sq₀ (neg_nonneg.mpr h0) zero_le_one).mp (by simpa using hh)
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [south, S4RoundVolume.southPole, RoundS4CyclicGeometry.north,
    show (y : E5) 0 = -1 by linarith, h1, h2,h3,h4]

private theorem tube_omitted (F : Axis × (ℝ × ℝ) → S4)
    (hF : ∀ y w, (F (y,w) : E5) = Real.cos (rad w) • (y : E5) + Real.sinc (rad w) • normal w)
    (y : Axis) (w : ℝ × ℝ) (hcos : 0 < Real.cos (rad w)) :
    omitted (F (y,w)) ↔ (y : S4) = south := by
  have hc (i : Fin 5) (hi : i.val < 3) : (F (y,w) : E5) i = Real.cos (rad w) * (y : E5) i := by
    rw [hF y w]
    fin_cases i <;> simp [normal] at hi ⊢
  rw [← axis_south_iff]
  unfold omitted
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)]
  have hsign : Real.cos (rad w) * (y : E5) 0 ≤ 0 ↔ (y : E5) 0 ≤ 0 := by
    have hh : Real.cos (rad w) * (y : E5) 0 ≤ Real.cos (rad w) * 0 ↔ (y : E5) 0 ≤ 0 :=
      mul_le_mul_iff_of_pos_left hcos
    simpa only [mul_zero] using hh
  simp [mul_eq_zero, hcos.ne', hsign]

private theorem supplied_tube_homeomorph (F : Axis × (ℝ × ℝ) → S4)
    (hF : ∀ y w, (F (y,w) : E5) = Real.cos (rad w) • (y : E5) + Real.sinc (rad w) • normal w)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    ∃ e : ↥(Disk ε) ≃ₜ ↥(Tube ε), ∀ q : ↥(Disk ε), (e q : S4) = F q.1 := by
  obtain ⟨_,F₀,_,hF₀,_,_,ht⟩ :=
    S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
  have hEq (q : Axis × (ℝ × ℝ)) : F₀ q = F q :=
    Subtype.ext ((hF₀ q.1 q.2).trans (hF q.1 q.2).symm)
  obtain ⟨_,_,_,_,e,he,_⟩ := ht ε hε hπ
  exact ⟨e, fun q => (he q).trans (hEq q.1)⟩
private theorem tube_image (F : Axis × (ℝ × ℝ) → S4)
    (hF : ∀ y w, (F (y,w) : E5) = Real.cos (rad w) • (y : E5) + Real.sinc (rad w) • normal w)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    let G := fun x : E4 => F (axesNormal x)
    G '' Uset ε = Tube ε \ {p | omitted p} ∧ InjOn G (Uset ε) := by
  intro G
  obtain ⟨e, he⟩ := supplied_tube_homeomorph F hF ε hε hπ
  have hcos (w : ℝ × ℝ) (hw : rad w < ε) : 0 < Real.cos (rad w) := by
    have hn : 0 ≤ rad w := Real.sqrt_nonneg _
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw.trans hπ⟩
  have hTo (x : E4) (hx : x ∈ Uset ε) : G x ∈ Tube ε := by
    let q : ↥(Disk ε) := ⟨axesNormal x, hx⟩
    have hv : (e q : S4) = G x := he q
    exact hv ▸ (e q).property
  have hNo (x : E4) (hx : x ∈ Uset ε) : ¬omitted (G x) :=
    fun ho => stereo_not_south (emb (base x))
      ((tube_omitted F hF (axisChart (base x)) (z x) (hcos (z x) hx)).mp ho)
  constructor
  · ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hTo x hx,hNo x hx⟩
    · intro hp
      let pt : ↥(Tube ε) := ⟨p,hp.1⟩
      let q := e.symm pt
      have hq : F q.1 = p := (he q).symm.trans (congrArg Subtype.val (e.apply_symm_apply pt))
      have hy : (q.1.1 : S4) ≠ south := by
        intro hh
        exact hp.2 (hq ▸ (tube_omitted F hF q.1.1 q.1.2 (hcos q.1.2 q.property)).mpr hh)
      have hh : q.1.1 ∈ Set.range axisChart := by rw [axisChart_range]; exact hy
      obtain ⟨u, hu⟩ := hh
      refine ⟨coordJoin u q.1.2, ?_, ?_⟩
      · change rad (z (coordJoin u q.1.2)) < ε
        rw [normal_join]
        exact q.property
      · change F (axisChart (base (coordJoin u q.1.2)), z (coordJoin u q.1.2)) = p
        rw [base_join, normal_join, hu]
        exact hq
  · intro x hx y hy h
    let ux : ↥(Disk ε) := ⟨axesNormal x, hx⟩
    let uy : ↥(Disk ε) := ⟨axesNormal y, hy⟩
    have heq : e ux = e uy := Subtype.ext ((he ux).trans (h.trans (he uy).symm))
    exact axesNormal_injective (congrArg Subtype.val (e.injective heq))

private def chartExt (p : E5) : E4 :=
  (1 / 2 : ℝ) • RoundS4CyclicGeometry.tailNegEquiv.symm
    (stereoToFun (-RoundS4CyclicGeometry.north) p)

private theorem chart_smooth_on {U : Set E4} (G : E4 → S4)
    (hg : ContDiff ℝ ∞ (fun x : E4 => (G x : E5)))
    (h : ∀ x ∈ U, G x ≠ south) : ContDiffOn ℝ ∞ (fun x => τ₀ (G x)) U := by
  let pole := -RoundS4CyclicGeometry.north
  let T : Set E5 := {q | innerSL ℝ pole q ≠ 1}
  have hMaps : MapsTo (fun x : E4 => (G x : E5)) U T := by
    intro x hx hEq
    have hu : ‖(G x : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp (G x).property
    have hp : ‖pole‖ = 1 := RoundS4CyclicGeometry.neg_north_norm
    have he := (inner_eq_one_iff_of_norm_eq_one hp hu).mp hEq
    exact h x hx (Subtype.ext he.symm)
  have hc : ContDiffOn ℝ ∞ chartExt T := by
    unfold chartExt
    apply ContDiffOn.const_smul
    exact RoundS4CyclicGeometry.tailNegEquiv.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_stereoToFun (v := pole) (n := ∞))
  have hEq : (fun x => τ₀ (G x)) = (fun x => chartExt (G x : E5)) :=
    funext fun x => RoundS4CyclicGeometry.chartZeroOPH_value (G x)
  rw [hEq]
  exact hc.comp hg.contDiffOn hMaps

run_cmd recordBoundary "ACTUAL_B635_B727_STEREOGRAPHIC_ADAPTERS"

theorem actual_fixed_tube_chart_has_the_round_cos_squared_sinc_jacobian :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun z : W =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let b := S4StereographicMetric.basis;
let stereoFactor := S4StereographicMetric.conformalFactor;
let σ₀ := S4StereographicMetric.sphereMap false;
let R := fun p : S4 => radius ((p : E5) 3, (p : E5) 4);
let hole := {p : S4 | (p : E5) 1 = 0 ∧ (p : E5) 2 = 0 ∧ (p : E5) 0 ≤ 0};
∀ F : Axis × W → S4,
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) →
  ∃ axisChart : E2 → Axis,
    (∀ u : E2, (axisChart u : S4) = σ₀ (emb u)) ∧
    Continuous axisChart ∧ Function.Injective axisChart ∧
    Set.range axisChart = {p : Axis | (p : S4) ≠ S4RoundVolume.southPole} ∧
    let base := fun x : E4 => (!₂[x 0,x 1] : E2);
    let z := fun x : E4 => (x 2,x 3);
    let r := fun x : E4 => radius (z x);
    let G := fun x : E4 => F (axisChart (base x),z x);
    let g := fun x : E4 => (G x : E5);
    let chart := fun x : E4 => RoundS4CyclicGeometry.chartZeroOPH (G x);
    let gram := fun x : E4 => (fun i j : Fin 4 =>
      inner ℝ (fderiv ℝ g x (b i)) (fderiv ℝ g x (b j)) : Matrix (Fin 4) (Fin 4) ℝ);
    let tangential := fun x : E4 => (Real.cos (r x))^2 * (stereoFactor (emb (base x)))^2;
    let normalGram := fun (x : E4) (i j : Fin 4) =>
      let δ := if i = j then (1 : ℝ) else 0;
      if r x = 0 then δ else
        (Real.sinc (r x))^2 * δ + (1 - (Real.sinc (r x))^2) * (x i * x j / (r x)^2);
    ContDiff ℝ ∞ g ∧
    (∀ x (i j : Fin 4),
      gram x i j = if i.val < 2 then
        if j.val < 2 then if i = j then tangential x else 0 else 0
        else if j.val < 2 then 0 else normalGram x i j) ∧
    ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      let U := {x : E4 | r x < ε};
      let tube := {p : S4 | R p < Real.sin ε};
      IsOpen U ∧ ContDiffOn ℝ ∞ chart U ∧ Set.InjOn chart U ∧
      (∀ x ∈ U, σ₀ (chart x) = G x) ∧
      G '' U = tube \ hole ∧
      chart '' U = σ₀ ⁻¹' (tube \ hole) ∧
      (∀ x ∈ U, Matrix.det (gram x) = (tangential x)^2 * (Real.sinc (r x))^2 ∧
        Real.sqrt (Matrix.det (gram x)) = tangential x * Real.sinc (r x) ∧
        (stereoFactor (chart x))^4 * |(fderiv ℝ chart x).det| = tangential x * Real.sinc (r x)) := by
  intro E2' E4' E5' S4' Axis' W radius' normal' emb' b stereoFactor σ R hole F hF
  refine ⟨axisChart, fun _ => rfl, axisChart_continuous, axisChart_injective, axisChart_range, ?_⟩
  intro base' z' r' G g chart gram tangential normalGram
  have hAxis (x : E4) : ((axisChart (base x) : S4) : E5) = (σ₀ (flat x) : E5) :=
    congrArg (fun u : E4 => (σ₀ u : E5)) (flat_value x).symm
  have hVal (x : E4) : g x = Real.cos (r x) • ((axisChart (base x) : S4) : E5) +
      Real.sinc (r x) • normalL x := hF (axisChart (base x)) (z x)
  have hMain := exact_tube_gram (fun x => axisChart (base x)) g (fun x => (σ₀ x : E5))
    S4StereographicMetric.conformalFactor nativeNormalData hAxis hVal sigma_smooth sigma_metric
  have hGram (x : E4) (i j : Fin 4) : gram x i j = blockEntry x (tangential x) i j := by
    have hh := hMain.2 x i j
    rw [flat_value x] at hh
    exact hh
  run_tac do liftM (recordBoundary "EXACT_TANGENTIAL_NORMAL_AND_ZERO_MIXED_GRAM_BLOCKS")
  refine ⟨hMain.1, hGram, ?_⟩
  intro ε hε hπ U tube
  have hrCont : Continuous r := by
    have hrEq : (fun x : E4 => ‖normalL x‖) = r := funext fun x => normal_norm (z x)
    exact hrEq ▸ normalL.continuous.norm
  have hU : IsOpen U := isOpen_lt hrCont continuous_const
  have ht := tube_image F hF ε hε hπ
  have hImage : G '' U = tube \ hole := ht.1
  have hGmem (x : E4) (hx : x ∈ U) : G x ∈ tube \ hole :=
    hImage ▸ mem_image_of_mem G hx
  have hNo (x : E4) (hx : x ∈ U) : G x ≠ south :=
    fun he => (hGmem x hx).2 (he ▸ south_omitted)
  have hChart : ContDiffOn ℝ ∞ chart U := chart_smooth_on G hMain.1 hNo
  have hLeft (x : E4) (hx : x ∈ U) : σ (chart x) = G x := stereo_left _ (hNo x hx)
  have hCI : InjOn chart U := by
    intro x hx y hy h
    exact ht.2 hx hy ((hLeft x hx).symm.trans ((congrArg σ h).trans (hLeft y hy)))
  have hCImage : chart '' U = σ ⁻¹' (tube \ hole) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change σ (chart x) ∈ tube \ hole
      exact (hLeft x hx).symm ▸ hGmem x hx
    · intro hp
      have hpre : σ p ∈ G '' U := hImage.symm ▸ hp
      obtain ⟨x, hx, hg⟩ := hpre
      exact ⟨x, hx, (congrArg (fun q : S4 => τ₀ q) hg).trans (stereo_right p)⟩
  run_tac do liftM (recordBoundary "SAME_TUBE_IMAGE_AND_THE_ORIGINAL_STEREOGRAPHIC_INVERSE")
  refine ⟨hU, hChart, hCI, hLeft, hImage, hCImage, ?_⟩
  intro x hx
  have hDet : Matrix.det (gram x) = (tangential x)^2 * (Real.sinc (r' x))^2 :=
    blocks_det x (tangential x) (gram x) (hGram x)
  have hs : 0 < Real.sinc (r' x) := sinc_positive (r_nonneg x) (hx.trans hπ)
  have ht0 : 0 ≤ tangential x := by
    change 0 ≤ Real.cos (r' x)^2 * (stereoFactor (emb' (base' x)))^2
    positivity
  have hSqrt : Real.sqrt (Matrix.det (gram x)) = tangential x * Real.sinc (r' x) := by
    rw [hDet, ← mul_pow, Real.sqrt_sq (mul_nonneg ht0 hs.le)]
  have hDiff : DifferentiableAt ℝ chart x :=
    ((hChart x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hEv : g =ᶠ[𝓝 x] (fun y => (σ₀ (chart y) : E5)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (congrArg Subtype.val (hLeft y hy)).symm
  have hJac : Real.sqrt (Matrix.det (gram x)) =
      (stereoFactor (chart x))^4 * |(fderiv ℝ chart x).det| :=
    stereo_gram_chain g chart (fun y => (σ₀ y : E5)) S4StereographicMetric.conformalFactor
      sigma_smooth sigma_metric (fun x => (S4StereographicMetric.conformalFactor_positive x).le) hDiff hEv
  exact ⟨hDet, hSqrt, hJac.symm.trans hSqrt⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeStereographicJacobian
