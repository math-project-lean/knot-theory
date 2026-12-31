import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasFiniteRegularFibers
import KnotHolonomy.ProofExecution20261113.OriginalFourBallBoundaryFlux

noncomputable section
open Set Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume

open scoped BigOperators ENNReal _root_.Topology Pointwise Interval

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B806:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_70c71fc7a854_B806_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin (3 + 1))
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure S := (volume : Measure E4).toSphere

private theorem finrank_four : Module.finrank ℝ E4 = 3 + 1 := by simp [E4]

private instance sphere_rank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_four⟩

private def head (y : E4) : ℝ := y 0

private def tail (y : E4) : E3 := WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

private def join (r : ℝ) (x : E3) : E4 :=
  WithLp.toLp 2 (Fin.cases r (fun i : Fin 3 => x i))

private theorem join_head (r : ℝ) (x : E3) : join r x 0 = r := rfl

private theorem join_succ (r : ℝ) (x : E3) (i : Fin 3) : join r x i.succ = x i := rfl

private theorem join_tail (y : E4) : join (head y) (tail y) = y := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private def headCLM : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0

private def tailCLM : E4 →L[ℝ] E3 :=
  ({ toFun := tail
     map_add' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       rfl
     map_smul' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       rfl } : E4 →ₗ[ℝ] E3).toContinuousLinearMap

private def joinCLM : ℝ × E3 →L[ℝ] E4 :=
  ({ toFun := fun z => join z.1 z.2
     map_add' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       exact Fin.cases rfl (fun j => rfl) i
     map_smul' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       exact Fin.cases rfl (fun j => rfl) i } : (ℝ × E3) →ₗ[ℝ] E4).toContinuousLinearMap

private theorem join_norm_sq (r : ℝ) (x : E3) : ‖join r x‖ ^ 2 = r^2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [join_head, join_succ]

private def flip (y : E4) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 0 ∨ i = 1 then -y i else y i)

private def flipCLM : E4 →L[ℝ] E4 :=
  ({ toFun := flip
     map_add' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       by_cases hi : i = 0 ∨ i = 1
       · simp [flip, PiLp.toLp_apply, hi, add_comm]
       · simp [flip, PiLp.toLp_apply, hi]
     map_smul' := fun a b => by
       apply WithLp.ofLp_injective 2
       funext i
       by_cases hi : i = 0 ∨ i = 1 <;> simp [flip, PiLp.toLp_apply, hi] } :
          E4 →ₗ[ℝ] E4).toContinuousLinearMap

private def spin (c : Bool) : E4 →L[ℝ] E4 := if c then flipCLM else ContinuousLinearMap.id ℝ E4

private theorem spin_false (y : E4) : spin false y = y := rfl
private theorem spin_true (y : E4) : spin true y = flip y := rfl

private theorem spin_twice (c : Bool) (y : E4) : spin c (spin c y) = y := by
  cases c
  · rfl
  · rw [spin_true, spin_true]
    apply WithLp.ofLp_injective 2
    funext i
    by_cases hi : i = 0 ∨ i = 1 <;> simp [flip, PiLp.toLp_apply, hi]

private theorem spin_norm (c : Bool) (y : E4) : ‖spin c y‖ = ‖y‖ := by
  cases c
  · rfl
  · rw [spin_true]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 ∨ i = 1 <;> simp [flip, PiLp.toLp_apply, hi]

private def den (x : E3) : ℝ := 1 + ‖x‖^2

private theorem den_pos (x : E3) : 0 < den x := by unfold den; positivity

private def scale (x : E3) : ℝ := 2 / den x

private theorem scale_pos (x : E3) : 0 < scale x := div_pos (by norm_num) (den_pos x)

private def first (x : E3) : ℝ := (1 - ‖x‖^2) / den x

private theorem first_eq (x : E3) : first x = scale x - 1 := by
  unfold first scale
  field_simp [(den_pos x).ne']
  unfold den
  ring

private def A₀ (x : E3) : E4 := join (first x) (scale x • x)

private def A (c : Bool) (x : E3) : E4 := spin c (A₀ x)

private def pole (c : Bool) : ℝ := if c then 1 else -1

private def target (c : Bool) : Set S := {u | (u : E4) 0 ≠ pole c}

private theorem spin_pole (c : Bool) (y : E4) : head (spin c y) ≠ -1 ↔ head y ≠ pole c := by
  cases c
  · rfl
  · rw [spin_true]
    simp [head, flip, PiLp.toLp_apply, pole]

private theorem A₀_norm (x : E3) : ‖A₀ x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [A₀, join_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos x), mul_pow]
  unfold first scale
  field_simp [(den_pos x).ne']
  unfold den
  ring

private theorem A_mem (c : Bool) (x : E3) : A c x ∈ Metric.sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm, A, spin_norm, A₀_norm]

private theorem unit_norm (u : S) : ‖(u : E4)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private theorem A_target (c : Bool) (x : E3) : ⟨A c x, A_mem c x⟩ ∈ target c := by
  change head (A c x) ≠ pole c
  rw [← spin_pole, A, spin_twice]
  change first x ≠ -1
  rw [first_eq]
  linarith [scale_pos x]

private def invBase (y : E4) : E3 := (1 + head y)⁻¹ • tail y

private def inverse (c : Bool) (u : S) : E3 := invBase (spin c (u : E4))

private theorem invBase_left (x : E3) : invBase (A₀ x) = x := by
  change (1 + first x)⁻¹ • (scale x • x) = x
  rw [first_eq, show 1 + (scale x - 1) = scale x by ring,
    smul_smul, inv_mul_cancel₀ (scale_pos x).ne', one_smul]

private theorem invBase_right (y : E4) (hUnit : ‖y‖ = 1) (hPole : head y ≠ -1) :
    A₀ (invBase y) = y := by
  have hy : 1 + head y ≠ 0 := by intro h; apply hPole; linarith
  have hNorm : (head y)^2 + ‖tail y‖^2 = 1 := by
    rw [← join_norm_sq, join_tail, hUnit, one_pow]
  have hY : ‖invBase y‖^2 = (1 - head y) / (1 + head y) := by
    rw [invBase, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    nlinarith
  have hScale : scale (invBase y) = 1 + head y := by
    rw [scale, den, hY]
    have hd : 1 + (1 - head y) / (1 + head y) ≠ 0 := by
      rw [← hY]
      positivity
    field_simp
    ring
  have hFirst : first (invBase y) = head y := by rw [first_eq, hScale]; ring
  have hTail : scale (invBase y) • invBase y = tail y := by
    rw [hScale, invBase, smul_smul, mul_inv_cancel₀ hy, one_smul]
  rw [A₀, hFirst, hTail, join_tail]

private theorem scale_smooth : ContDiff ℝ ∞ scale := by
  have hn : ContDiff ℝ ∞ (fun x : E3 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hd : ContDiff ℝ ∞ den := contDiff_const.add hn
  have hs : ContDiff ℝ ∞ (fun x : E3 => 2 / den x) :=
    contDiff_const.div hd (fun x => (den_pos x).ne')
  exact hs

private theorem A_smooth (c : Bool) : ContDiff ℝ ∞ (A c) := by
  have hf : ContDiff ℝ ∞ first := by
    show ContDiff ℝ ∞ first
    rw [funext first_eq]
    exact scale_smooth.sub contDiff_const
  have hA₀ : ContDiff ℝ ∞ A₀ :=
    joinCLM.contDiff.comp (hf.prodMk (scale_smooth.smul contDiff_id))
  exact (spin c).contDiff.comp hA₀

private theorem invBase_smoothOn :
    ContDiffOn ℝ ∞ invBase {y : E4 | head y ≠ -1} := by
  intro y hy
  have hden : (1 + head y : ℝ) ≠ 0 := by
    intro h
    exact hy (by linarith)
  have h : ContDiff ℝ ∞ (fun z : E4 => 1 + head z) :=
    contDiff_const.add headCLM.contDiff
  exact ((h.contDiffAt.inv hden).smul tailCLM.contDiff.contDiffAt).contDiffWithinAt

private theorem inverse_smooth (c : Bool) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ (inverse c) (target c) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (fun u : S => spin c (u : E4)) :=
    (spin c).contDiff.contMDiff.comp contMDiff_coe_sphere
  apply invBase_smoothOn.contMDiffOn.comp h.contMDiffOn
  intro u hu
  exact (spin_pole c (u : E4)).2 hu

private def chart (c : Bool) : OpenPartialHomeomorph E3 S where
  toFun := fun x => ⟨A c x, A_mem c x⟩
  invFun := inverse c
  source := univ
  target := target c
  map_source' := fun {x} _ => A_target c x
  map_target' := fun {_} _ => mem_univ _
  left_inv' x _ := by
    change invBase (spin c (spin c (A₀ x))) = x
    rw [spin_twice, invBase_left]
  right_inv' u hu := by
    apply Subtype.ext
    change spin c (A₀ (invBase (spin c (u : E4)))) = (u : E4)
    rw [invBase_right _ (by rw [spin_norm, unit_norm]) ((spin_pole c (u : E4)).2 hu), spin_twice]
  open_source := isOpen_univ
  open_target := isOpen_ne_fun (headCLM.continuous.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := ((A_smooth c).continuous.subtype_mk (A_mem c)).continuousOn
  continuousOn_invFun := (inverse_smooth c).continuousOn

private theorem chart_smooth (c : Bool) : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (chart c) :=
  (A_smooth c).contMDiff.codRestrict_sphere (A_mem c)

private theorem chart_continuous (c : Bool) : Continuous (chart c) := (chart_smooth c).continuous

run_cmd recordBoundary "ACTUAL_BOTH_STEREOGRAPHIC_CHARTS_AND_SMOOTH_INVERSES"

private abbrev b₃ (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

private abbrev b₄ (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def d (c : Bool) (x : E3) (i : Fin 3) : E4 := fderiv ℝ (A c) x (b₃ i)

private def orientedMatrix (c : Bool) (x : E3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (Fin.cases (motive := fun _ => E4) (A c x) (d c x) j) i

private theorem hasFDeriv_scale (x : E3) :
    HasFDerivAt scale ((-(scale x ^ 2)) • innerSL ℝ x) x := by
  have hDen : HasFDerivAt den (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hInv : HasFDerivAt (fun y => (den y)⁻¹)
      ((-(den x ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_inv (den_pos x).ne').comp_hasFDerivAt x hDen
  have hEq : (2 : ℝ) • ((-(den x ^ 2)⁻¹) • (2 • innerSL ℝ x)) =
      (-(scale x ^ 2)) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have h2 : 2 • inner ℝ x v = 2 * inner ℝ x v := by simp [two_mul]
    rw [h2, scale]
    field_simp
  rw [← hEq]
  have hFn : scale = (fun y : E3 => (2 : ℝ) • (den y)⁻¹) := by
    funext y
    exact div_eq_mul_inv (2 : ℝ) (den y)
  rw [hFn]
  exact hInv.const_smul (2 : ℝ)

private theorem A₀_derivative (x v : E3) :
    fderiv ℝ A₀ x v =
      join ((-(scale x ^ 2)) * inner ℝ x v)
        (scale x • v + ((-(scale x ^ 2)) * inner ℝ x v) • x) := by
  let L : E3 →L[ℝ] ℝ := (-(scale x ^ 2)) • innerSL ℝ x
  have hf : HasFDerivAt (fun y => scale y - 1) L x := (hasFDeriv_scale x).sub_const 1
  have ht : HasFDerivAt (fun y => scale y • y)
      (scale x • ContinuousLinearMap.id ℝ E3 + L.smulRight x) x :=
    (hasFDeriv_scale x).smul (hasFDerivAt_id x)
  have hA₀ : HasFDerivAt A₀
      (joinCLM.comp (L.prod (scale x • ContinuousLinearMap.id ℝ E3 + L.smulRight x))) x := by
    have hFun : A₀ = (fun y => joinCLM (scale y - 1, scale y • y)) := by
      funext y
      change join (first y) (scale y • y) = join (scale y - 1) (scale y • y)
      rw [first_eq]
    rw [hFun]
    exact joinCLM.hasFDerivAt.comp x (hf.prodMk ht)
  rw [hA₀.fderiv]
  change join (L v) (scale x • v + L v • x) = _
  simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul]

private theorem A_derivative (c : Bool) (x v : E3) :
    fderiv ℝ (A c) x v = spin c (fderiv ℝ A₀ x v) := by
  have h₀ : DifferentiableAt ℝ A₀ x := (A_smooth false).differentiable (by simp) x
  have hF : HasFDerivAt (A c) ((spin c).comp (fderiv ℝ A₀ x)) x :=
    (spin c).hasFDerivAt.comp x h₀.hasFDerivAt
  exact congrArg (fun L : E3 →L[ℝ] E4 => L v) hF.fderiv

private theorem derivative_basis (c : Bool) (x : E3) (j : Fin 3) :
    d c x j = spin c (join ((-(scale x ^ 2)) * x j)
      (scale x • b₃ j + ((-(scale x ^ 2)) * x j) • x)) := by
  unfold d
  rw [A_derivative, A₀_derivative]
  have hb : inner ℝ x (b₃ j) = x j := by simp [b₃, EuclideanSpace.inner_single_right]
  rw [hb]

private def coreMatrix (h l q : ℝ) (x : E3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (Fin.cases (motive := fun _ => E4)
    (join h (l • x)) (fun j : Fin 3 => join (q * x j) (l • b₃ j + (q * x j) • x)) j) i

private theorem coreMatrix_zero_zero (h l q : ℝ) (x : E3) : coreMatrix h l q x 0 0 = h := rfl

private theorem coreMatrix_zero_succ (h l q : ℝ) (x : E3) (j : Fin 3) :
    coreMatrix h l q x 0 j.succ = q * x j := rfl

private theorem coreMatrix_succ_zero (h l q : ℝ) (x : E3) (i : Fin 3) :
    coreMatrix h l q x i.succ 0 = l * x i := rfl

private theorem coreMatrix_succ_succ (h l q : ℝ) (x : E3) (i j : Fin 3) :
    coreMatrix h l q x i.succ j.succ = (if i = j then l else 0) + q * x j * x i := by
  change l * (b₃ j i) + q * x j * x i = _
  by_cases hi : i = j <;> simp [b₃, PiLp.single_apply, hi]

set_option maxHeartbeats 400000 in
private theorem core_det (h l q : ℝ) (x : E3) :
    (coreMatrix h l q x).det = l^3*h + l^2*q*(h-l)*‖x‖^2 := by
  have r0 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have r1 : (1 : Fin 3).succ = (2 : Fin 4) := by decide
  have r2 : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  have c00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide
  have c01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have c02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have c10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have c11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have c12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have c20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have c21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have c22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have c30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have c31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have c32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  have a00 : coreMatrix h l q x 0 0 = h := coreMatrix_zero_zero h l q x
  have a01 : coreMatrix h l q x 0 1 = q * x 0 := coreMatrix_zero_succ h l q x 0
  have a02 : coreMatrix h l q x 0 2 = q * x 1 := coreMatrix_zero_succ h l q x 1
  have a03 : coreMatrix h l q x 0 3 = q * x 2 := coreMatrix_zero_succ h l q x 2
  have a10 : coreMatrix h l q x 1 0 = l * x 0 := coreMatrix_succ_zero h l q x 0
  have a11 : coreMatrix h l q x 1 1 = l + q * x 0 * x 0 := by
    rw [← r0, coreMatrix_succ_succ]
    simp
  have a12 : coreMatrix h l q x 1 2 = q * x 1 * x 0 := by
    rw [← r0, ← r1, coreMatrix_succ_succ]
    simp [show (0 : Fin 3) ≠ 1 by decide]
  have a13 : coreMatrix h l q x 1 3 = q * x 2 * x 0 := by
    rw [← r0, ← r2, coreMatrix_succ_succ]
    simp [show (0 : Fin 3) ≠ 2 by decide]
  have a20 : coreMatrix h l q x 2 0 = l * x 1 := coreMatrix_succ_zero h l q x 1
  have a21 : coreMatrix h l q x 2 1 = q * x 0 * x 1 := by
    rw [← r1, ← r0, coreMatrix_succ_succ]
    simp [show (1 : Fin 3) ≠ 0 by decide]
  have a22 : coreMatrix h l q x 2 2 = l + q * x 1 * x 1 := by
    rw [← r1, coreMatrix_succ_succ]
    simp
  have a23 : coreMatrix h l q x 2 3 = q * x 2 * x 1 := by
    rw [← r1, ← r2, coreMatrix_succ_succ]
    simp [show (1 : Fin 3) ≠ 2 by decide]
  have a30 : coreMatrix h l q x 3 0 = l * x 2 := coreMatrix_succ_zero h l q x 2
  have a31 : coreMatrix h l q x 3 1 = q * x 0 * x 2 := by
    rw [← r2, ← r0, coreMatrix_succ_succ]
    simp [show (2 : Fin 3) ≠ 0 by decide]
  have a32 : coreMatrix h l q x 3 2 = q * x 1 * x 2 := by
    rw [← r2, ← r1, coreMatrix_succ_succ]
    simp [show (2 : Fin 3) ≠ 1 by decide]
  have a33 : coreMatrix h l q x 3 3 = l + q * x 2 * x 2 := by
    rw [← r2, coreMatrix_succ_succ]
    simp
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    r0, r1, r2, c00, c01, c02, c10, c11, c12, c20, c21, c22, c30, c31, c32,
    a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33]
  norm_num
  ring

private theorem oriented_false (x : E3) :
    orientedMatrix false x = coreMatrix (first x) (scale x) (-(scale x ^ 2)) x := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · change d false x k i = join ((-(scale x ^ 2)) * x k)
      (scale x • b₃ k + ((-(scale x ^ 2)) * x k) • x) i
    rw [derivative_basis, spin_false]

private theorem oriented_det_false (x : E3) :
    (orientedMatrix false x).det = scale x ^ 3 := by
  rw [oriented_false, core_det, first_eq]
  have h : scale x * (1 + ‖x‖ ^ 2) = 2 := by
    change scale x * den x = 2
    rw [scale, div_mul_cancel₀ _ (den_pos x).ne']
  linear_combination (scale x)^3 * h

private def flipSign (i : Fin 4) : ℝ := if i = 0 ∨ i = 1 then -1 else 1

private theorem flip_coord (y : E4) (i : Fin 4) : spin true y i = flipSign i * y i := by
  by_cases hi : i = 0 ∨ i = 1 <;> simp [spin_true, flip, flipSign, PiLp.toLp_apply, hi]

private theorem oriented_true (x : E3) :
    orientedMatrix true x = Matrix.diagonal flipSign * orientedMatrix false x := by
  ext i j
  rw [Matrix.diagonal_mul]
  refine Fin.cases ?_ (fun k => ?_) j
  · exact flip_coord (A₀ x) i
  · change (fderiv ℝ (A true) x (b₃ k)) i =
      flipSign i * (fderiv ℝ (A false) x (b₃ k)) i
    rw [A_derivative, A_derivative, spin_false, flip_coord]

private theorem oriented_det (c : Bool) (x : E3) :
    (orientedMatrix c x).det = scale x ^ 3 := by
  cases c
  · exact oriented_det_false x
  · rw [oriented_true, Matrix.det_mul, Matrix.det_diagonal, oriented_det_false]
    norm_num [Fin.prod_univ_four, flipSign]

run_cmd recordBoundary "EXACT_POSITIVE_ORDERED_DETERMINANT"

private theorem tail_join (r : ℝ) (x : E3) : tail (join r x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  rfl

private def split : E4 ≃ᵐ ℝ × E3 :=
  (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3 + 1) => ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private theorem split_apply (y : E4) : split y = (head y, tail y) := by
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    funext i
    change y ((0 : Fin 4).succAbove i) = y i.succ
    rw [Fin.succAbove_zero]

private theorem split_join (r : ℝ) (x : E3) : split (join r x) = (r,x) := by
  rw [split_apply, head, join_head, tail_join]

private theorem split_preserves_volume :
    MeasurePreserving split (volume : Measure E4) ((volume : Measure ℝ).prod (volume : Measure E3)) := by
  have h₀ := PiLp.volume_preserving_ofLp (Fin 4)
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (3 + 1) => ℝ) 0
  have h₂ := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
    (PiLp.volume_preserving_toLp (Fin 3))
  exact h₂.comp (h₁.comp h₀)

private theorem split_preserves_restriction {U : Set (ℝ × E3)} (hU : MeasurableSet U) :
    MeasurePreserving split ((volume : Measure E4).restrict (split ⁻¹' U))
      (((volume : Measure ℝ).prod (volume : Measure E3)).restrict U) := by
  refine ⟨split.measurable, ?_⟩
  rw [← Measure.restrict_map split.measurable hU, split_preserves_volume.map_eq]

private def radial (c : Bool) (y : E4) : E4 := head y • A c (tail y)

private def radialCLM (c : Bool) (y : E4) : E4 →L[ℝ] E4 :=
  head y • (fderiv ℝ (A c) (tail y)).comp tailCLM + headCLM.smulRight (A c (tail y))

private theorem radial_hasFDerivAt (c : Bool) (y : E4) :
    HasFDerivAt (radial c) (radialCLM c y) y :=
  headCLM.hasFDerivAt.smul
    (((A_smooth c).differentiable (by simp) (tail y)).hasFDerivAt.comp y tailCLM.hasFDerivAt)

private theorem head_basis_zero : headCLM (b₄ 0) = 1 := by
  change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1
  simp

private theorem head_basis_succ (j : Fin 3) : headCLM (b₄ j.succ) = 0 := by
  change (EuclideanSpace.single j.succ (1 : ℝ)) 0 = 0
  simp

private theorem tail_basis_zero : tailCLM (b₄ 0) = 0 := by
  apply WithLp.ofLp_injective 2
  funext i
  change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i.succ = 0
  simp

private theorem tail_basis_succ (j : Fin 3) : tailCLM (b₄ j.succ) = b₃ j := by
  apply WithLp.ofLp_injective 2
  funext i
  change (EuclideanSpace.single j.succ (1 : ℝ)) i.succ = (EuclideanSpace.single j (1 : ℝ)) i
  simp [PiLp.single_apply]

private theorem radial_apply_zero (c : Bool) (y : E4) :
    radialCLM c y (b₄ 0) = A c (tail y) := by
  simp only [radialCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, tail_basis_zero, head_basis_zero, map_zero, smul_zero,
    zero_add, one_smul]

private theorem radial_apply_succ (c : Bool) (y : E4) (j : Fin 3) :
    radialCLM c y (b₄ j.succ) = head y • d c (tail y) j := by
  simp only [radialCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, tail_basis_succ, head_basis_succ, zero_smul, add_zero, d]

private theorem radial_det (c : Bool) (y : E4) :
    (radialCLM c y).det = (head y)^3 * (scale (tail y))^3 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let w : Fin 4 → ℝ := Fin.cases 1 (fun _ => head y)
  have hMatrix :
      LinearMap.toMatrix b b (radialCLM c y).toLinearMap =
        orientedMatrix c (tail y) * Matrix.diagonal w := by
    ext i j
    dsimp only [b]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, Matrix.mul_diagonal]
    change radialCLM c y (b₄ j) i = orientedMatrix c (tail y) i j * w j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [radial_apply_zero]
      change A c (tail y) i = A c (tail y) i * 1
      ring
    · rw [radial_apply_succ]
      change head y * (d c (tail y) k) i = (d c (tail y) k) i * head y
      ring
  change LinearMap.det (radialCLM c y).toLinearMap = _
  rw [← LinearMap.det_toMatrix b, hMatrix, Matrix.det_mul, oriented_det, Matrix.det_diagonal,
    Fin.prod_univ_succ]
  change (scale (tail y))^3 * (1 * ∏ _ : Fin 3, head y) = _
  simp
  ring

run_cmd recordBoundary "ACTUAL_RADIAL_HAAR_JACOBIAN_R_CUBED"

private abbrev radius : Set ℝ := Ioo 0 1

private def region (c : Bool) (s : Set S) : Set E4 :=
  split ⁻¹' (radius ×ˢ ((chart c) ⁻¹' s))

private theorem region_read {c : Bool} {s : Set S} {y : E4} (h : y ∈ region c s) :
    head y ∈ radius ∧ chart c (tail y) ∈ s := by
  simpa only [region, mem_preimage, split_apply, mem_prod] using h

private theorem radial_injOn (c : Bool) (s : Set S) : InjOn (radial c) (region c s) := by
  intro x hx y hy h
  have hx' := (region_read hx).1
  have hy' := (region_read hy).1
  have hNorm (z : E4) (hz : head z ∈ radius) : ‖radial c z‖ = head z := by
    rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos hz.1]
    rw [show ‖A c (tail z)‖ = 1 from unit_norm (chart c (tail z)), mul_one]
  have hHead : head x = head y := (hNorm x hx').symm.trans ((congrArg norm h).trans (hNorm y hy'))
  have hValue : A c (tail x) = A c (tail y) := by
    change head x • A c (tail x) = head y • A c (tail y) at h
    rw [← hHead] at h
    exact (smul_right_injective E4 hx'.1.ne') h
  have hTail : tail x = tail y :=
    (chart c).injOn (mem_univ _) (mem_univ _) (Subtype.ext hValue)
  exact (join_tail x).symm.trans ((congrArg₂ join hHead hTail).trans (join_tail y))

private theorem radial_image (c : Bool) (s : Set S) :
    radial c '' region c s = (radius • ((↑) '' (s ∩ target c)) : Set E4) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hr, hs⟩ := region_read hy
    exact ⟨head y, hr, A c (tail y), ⟨chart c (tail y), ⟨hs,A_target c (tail y)⟩,rfl⟩,rfl⟩
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    let x : E3 := (chart c).symm u
    have hx : chart c x = u := (chart c).right_inv hu.2
    refine ⟨join r x, ?_, ?_⟩
    · change split (join r x) ∈ radius ×ˢ ((chart c) ⁻¹' s)
      rw [split_join]
      exact ⟨hr, by change chart c x ∈ s; rw [hx]; exact hu.1⟩
    · change head (join r x) • A c (tail (join r x)) = r • (u : E4)
      change (join r x) 0 • A c (tail (join r x)) = _
      rw [join_head, tail_join]
      exact congrArg (fun v : S => r • (v : E4)) hx

private theorem off_target_tail_zero {c : Bool} {u : S} (hu : u ∉ target c) :
    tail (u : E4) = 0 := by
  have hHead : head (u : E4) = pole c := not_ne_iff.mp hu
  have hNorm : (head (u : E4))^2 + ‖tail (u : E4)‖^2 = 1 := by
    rw [← join_norm_sq, join_tail, unit_norm, one_pow]
  have hpole : pole c ^ 2 = 1 := by cases c <;> norm_num [pole]
  rw [hHead, hpole] at hNorm
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (tail (u : E4))]

private theorem target_null_compl (c : Bool) : σ (target c)ᶜ = 0 := by
  have ht : MeasurableSet (target c)ᶜ := (chart c).open_target.measurableSet.compl
  rw [Measure.toSphere_apply' _ ht]
  have hSub : (radius • ((↑) '' (target c)ᶜ) : Set E4) ⊆
      split ⁻¹' (univ ×ˢ ({0} : Set E3)) := by
    rintro _ ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    change split (r • (u : E4)) ∈ univ ×ˢ ({0} : Set E3)
    rw [split_apply]
    refine ⟨mem_univ _, ?_⟩
    have hTail : tail (r • (u : E4)) = r • tail (u : E4) := tailCLM.map_smul r (u : E4)
    simp [hTail, off_target_tail_zero hu]
  have hPlane : (volume : Measure E4) (split ⁻¹' (univ ×ˢ ({0} : Set E3))) = 0 := by
    rw [← Measure.map_apply split.measurable (MeasurableSet.univ.prod (measurableSet_singleton _)),
      split_preserves_volume.map_eq, Measure.prod_prod, measure_singleton, mul_zero]
  have hNull : (volume : Measure E4) (radius • ((↑) '' (target c)ᶜ)) = 0 :=
    measure_mono_null hSub hPlane
  rw [hNull, mul_zero]

run_cmd recordBoundary "ACTUAL_MEASURABLE_CONE_IMAGE_AND_POLE_NULL"

private def density (x : E3) : ℝ≥0∞ := ENNReal.ofReal (scale x ^ 3)

private theorem density_measurable : Measurable density :=
  (scale_smooth.continuous.measurable.pow_const _).ennreal_ofReal

private theorem radius_mass :
    (∫⁻ r in radius, ENNReal.ofReal (r^3)) = ENNReal.ofReal (1 / 4 : ℝ) := by
  let a : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)⟩
  have h := Measure.volumeIoiPow_apply_Iio 3 a
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r^3)),
    image_subtype_val_Ioi_Iio] at h
  have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  simpa only [a, one_pow, h4] using h

private theorem radial_image_measure (c : Bool) {s : Set S} (hs : MeasurableSet s) :
    (volume : Measure E4) (radial c '' region c s) =
      ENNReal.ofReal (1 / 4 : ℝ) * (∫⁻ x in (chart c) ⁻¹' s, density x) := by
  let t : Set E3 := (chart c) ⁻¹' s
  have ht : MeasurableSet t := (chart_continuous c).measurable hs
  have hQ : MeasurableSet (radius ×ˢ t) := measurableSet_Ioo.prod ht
  have hp := split_preserves_restriction hQ
  have hSet : MeasurableSet (region c s) := split.measurable hQ
  let w : ℝ × E3 → ℝ≥0∞ := fun z => ENNReal.ofReal (z.1^3) * density z.2
  have hw : Measurable w := ((measurable_fst.pow_const _).ennreal_ofReal).mul
    (density_measurable.comp measurable_snd)
  have hJac := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E4) hSet
    (fun y _ => (radial_hasFDerivAt c y).hasFDerivWithinAt) (radial_injOn c s)
  calc
    _ = ∫⁻ y in region c s, ENNReal.ofReal |(radialCLM c y).det| := hJac.symm
    _ = ∫⁻ y in region c s, w (split y) := by
      apply setLIntegral_congr_fun hSet
      intro y hy
      have hr : 0 < head y := (region_read hy).1.1
      change ENNReal.ofReal |(radialCLM c y).det| = w (split y)
      rw [radial_det, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (scale_pos _).le _)),
        split_apply]
      exact ENNReal.ofReal_mul (pow_nonneg hr.le _)
    _ = ∫⁻ z, w z ∂(((volume : Measure ℝ).prod (volume : Measure E3)).restrict (radius ×ˢ t)) := by
      have he := lintegral_map hw split.measurable
        (μ := (volume : Measure E4).restrict (region c s))
      have hMap : Measure.map split ((volume : Measure E4).restrict (region c s)) =
          ((volume : Measure ℝ).prod (volume : Measure E3)).restrict (radius ×ˢ t) := hp.map_eq
      exact he.symm.trans (congrArg (fun μ => ∫⁻ z, w z ∂μ) hMap)
    _ = _ := by
      rw [← Measure.prod_restrict, lintegral_prod w hw.aemeasurable]
      have hInner (r : ℝ) :
          (∫⁻ x in t, w (r, x)) =
            ENNReal.ofReal (r^3) * ∫⁻ x in t, density x := by
        change (∫⁻ x in t, ENNReal.ofReal (r^3) * density x) = _
        exact lintegral_const_mul _ density_measurable
      simp_rw [hInner]
      have hRadialMeas : Measurable (fun r : ℝ => ENNReal.ofReal (r^3)) :=
        (measurable_id.pow_const _).ennreal_ofReal
      have hFactor :
          (∫⁻ r in radius, ENNReal.ofReal (r^3) * (∫⁻ x in t, density x)) =
            (∫⁻ r in radius, ENNReal.ofReal (r^3)) * ∫⁻ x in t, density x :=
        lintegral_mul_const _ hRadialMeas
      exact hFactor.trans (congrArg (fun q => q * ∫⁻ x in t, density x) radius_mass)

run_cmd recordBoundary "RADIAL_PRODUCT_FUBINI_AND_QUARTER_MASS"

private theorem chart_measure (c : Bool) :
    Measure.map (chart c) ((volume : Measure E3).withDensity density) = σ := by
  ext s hs
  rw [Measure.map_apply (chart_continuous c).measurable hs,
    withDensity_apply _ ((chart_continuous c).measurable hs)]
  have hNull := target_null_compl c
  have htarget : MeasurableSet (target c) := (chart c).open_target.measurableSet
  have hσ : σ (s ∩ target c) = σ s := measure_inter_conull hNull
  rw [← hσ, Measure.toSphere_apply' _ (hs.inter htarget), finrank_four, ← radial_image c s,
    radial_image_measure c hs]
  have hFour : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
    have hNat : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) :=
      (ENNReal.ofReal_natCast 4).symm
    rw [hNat, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
    norm_num
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [← mul_assoc, hFour, one_mul]

run_cmd recordBoundary "ACTUAL_TOSPHERE_CHART_MEASURE_EQUALITY"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_quaternion_sphere_has_its_positive_stereographic_volume :
let E3 := EuclideanSpace ℝ (Fin 3);
let E4 := EuclideanSpace ℝ (Fin (3 + 1));
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let scale := fun x : E3 => 2 / (1 + ‖x‖ ^ 2);
let pole := fun c : Bool => if c then (1 : ℝ) else -1;
let A₀ := fun x : E3 =>
  (WithLp.toLp 2 (Fin.cases ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2))
    (fun i : Fin 3 => scale x * x i)) : E4);
let A := fun (c : Bool) (x : E3) =>
  if c then (WithLp.toLp 2 (fun i : Fin 4 => if i = 0 ∨ i = 1 then -A₀ x i else A₀ x i) : E4)
  else A₀ x;
let b := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
let d := fun (c : Bool) (x : E3) (i : Fin 3) => fderiv ℝ (A c) x (b i);
∀ c : Bool,
  ∃ e : OpenPartialHomeomorph E3 S,
    e.source = Set.univ ∧ e.target = {u : S | (u : E4) 0 ≠ pole c} ∧
    (∀ x : E3, (e x : E4) = A c x) ∧
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ e ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ e.symm e.target ∧
    (∀ x : E3,
      (Matrix.of (fun i j : Fin 4 => (Fin.cases (motive := fun _ => E4) (A c x) (d c x) j) i) :
        Matrix (Fin 4) (Fin 4) ℝ).det = (scale x)^3) ∧
    Measure.map e ((volume : Measure E3).withDensity (fun x => ENNReal.ofReal ((scale x)^3))) = σ
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E3 E4 S σ scale pole A₀ A b d c
  cases c
  · exact ⟨chart false, rfl, rfl, fun _ => rfl, chart_smooth false, inverse_smooth false,
      oriented_det false, chart_measure false⟩
  · exact ⟨chart true, rfl, rfl, fun _ => rfl, chart_smooth true, inverse_smooth true,
      oriented_det true, chart_measure true⟩

run_cmd recordBoundary "ORIGINAL_QUATERNION_STEREOGRAPHIC_VOLUME_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume
