import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open Set Function Metric
open scoped InnerProductSpace BigOperators ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian

private abbrev E4 := S4StereographicMetric.E4
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)

private def sgn (s : Bool) : ℝ := if s then 1 else -1

private def project (i : Fin 4) (x : E4) : E3 :=
  WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j))

private def insert (i : Fin 4) (t : ℝ) (z : E3) : E4 :=
  WithLp.toLp 2 (i.insertNth t (fun j : Fin 3 => z j))

private def head (s : Bool) (z : E3) : ℝ := sgn s * Real.sqrt (1 - ‖z‖ ^ 2)

private def lift (i : Fin 4) (s : Bool) (z : E3) : E4 := insert i (head s z) z

private def disk : Set E3 := {z : E3 | ‖z‖ ^ 2 < 15 / 16}

private def cap (i : Fin 4) (s : Bool) : Set Sphere :=
  {x : Sphere | 1 / 4 < sgn s * (x : E4) i}

private def collar (i : Fin 4) : Set E4 :=
  {x : E4 | ‖project i x‖ ^ 2 < 15 / 16 ∧ x i ∈ Ioo (0 : ℝ) (1 / 2)}

private def rad (i : Fin 4) (x : E4) : ℝ := 1 - x i

private def normalize (y : E4) : E4 := ‖y‖⁻¹ • y

private def shell : Set E4 := {y : E4 | ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1}

private def imageCollar (i : Fin 4) (s : Bool) : Set E4 :=
  {y : E4 | ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sgn s * normalize y i}

private def forward (i : Fin 4) (s : Bool) (x : E4) : E4 :=
  rad i x • lift i s (project i x)

private def backward (i : Fin 4) (y : E4) : E4 :=
  insert i (1 - ‖y‖) (project i (normalize y))

private theorem insert_at (i : Fin 4) (t : ℝ) (z : E3) : insert i t z i = t := by
  simp only [insert, PiLp.toLp_apply, Fin.insertNth_apply_same]

private theorem insert_above (i : Fin 4) (t : ℝ) (z : E3) (j : Fin 3) :
    insert i t z (i.succAbove j) = z j := by
  simp only [insert, PiLp.toLp_apply, Fin.insertNth_apply_succAbove]

private theorem project_insert (i : Fin 4) (t : ℝ) (z : E3) : project i (insert i t z) = z := by
  apply WithLp.ofLp_injective 2
  funext j
  exact insert_above i t z j

private theorem insert_project (i : Fin 4) (x : E4) : insert i (x i) (project i x) = x := by
  apply WithLp.ofLp_injective 2
  funext j
  change insert i (x i) (project i x) j = x j
  induction j using Fin.succAboveCases i
  · exact insert_at i _ _
  · exact insert_above i _ _ _

private def projectCLM (i : Fin 4) : E4 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin 3 => EuclideanSpace.proj (i.succAbove j)))

private theorem project_contDiff (i : Fin 4) : ContDiff ℝ ∞ (project i) := (projectCLM i).contDiff

private theorem rad_contDiff (i : Fin 4) : ContDiff ℝ ∞ (rad i) := by
  have hi : ContDiff ℝ ∞ (fun x : E4 => x i) := contDiff_piLp_apply 2
  exact contDiff_const.sub hi

private theorem collar_open (i : Fin 4) : IsOpen (collar i) := by
  exact (isOpen_lt ((projectCLM i).continuous.norm.pow 2) continuous_const).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous)

private theorem collar_radius (i : Fin 4) (x : E4) (hx : x ∈ collar i) :
    rad i x ∈ Ioo (1 / 2 : ℝ) 1 := by
  have ht : x i ∈ Ioo (0 : ℝ) (1 / 2) := hx.2
  exact ⟨by unfold rad; linarith only [ht.2], by unfold rad; linarith only [ht.1]⟩

private theorem shell_open : IsOpen shell := isOpen_Ioo.preimage continuous_norm

private theorem shell_positive (y : E4) (hy : y ∈ shell) : 0 < ‖y‖ :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans ((show ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 from hy).1)

private theorem shell_norm_smooth : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖) shell :=
  contDiffOn_id.norm ℝ (fun y hy => norm_pos_iff.mp (shell_positive y hy))

private theorem normalize_smooth : ContDiffOn ℝ ∞ normalize shell :=
  (shell_norm_smooth.inv (fun y hy => (shell_positive y hy).ne')).smul contDiffOn_id

private theorem imageCollar_open (i : Fin 4) (s : Bool) : IsOpen (imageCollar i s) := by
  have h : ContinuousOn (fun y : E4 => sgn s * normalize y i) shell :=
    continuousOn_const.mul ((EuclideanSpace.proj i).continuous.comp_continuousOn
      normalize_smooth.continuousOn)
  exact h.isOpen_inter_preimage shell_open (isOpen_Ioi (a := (1 / 4 : ℝ)))

private theorem forward_smooth (i : Fin 4) (s : Bool)
    (hLift : ContDiffOn ℝ ∞ (lift i s) disk) : ContDiffOn ℝ ∞ (forward i s) (collar i) :=
  (rad_contDiff i).contDiffOn.smul
    (hLift.comp (project_contDiff i).contDiffOn (fun _ hx => hx.1))

private theorem backward_smooth (i : Fin 4) (s : Bool) :
    ContDiffOn ℝ ∞ (backward i) (imageCollar i s) := by
  have hSub : imageCollar i s ⊆ shell := fun _ hy => hy.1
  have h0 : ContDiffOn ℝ ∞ (fun y : E4 => 1 - ‖y‖) (imageCollar i s) :=
    contDiffOn_const.sub (shell_norm_smooth.mono hSub)
  have hP : ContDiffOn ℝ ∞ (fun y : E4 => project i (normalize y)) (imageCollar i s) :=
    (project_contDiff i).comp_contDiffOn (normalize_smooth.mono hSub)
  apply contDiffOn_piLp'
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa only [backward, insert_at] using h0
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [backward, insert_above] using (contDiffOn_piLp 2).mp hP k

private theorem normalize_forward (i : Fin 4) (s : Bool) (x : E4)
    (hx : x ∈ collar i) (hNorm : ‖lift i s (project i x)‖ = 1) :
    ‖forward i s x‖ = rad i x ∧ normalize (forward i s x) = lift i s (project i x) := by
  have hPos : 0 < rad i x := (by norm_num : (0 : ℝ) < 1 / 2).trans (collar_radius i x hx).1
  have hN : ‖forward i s x‖ = rad i x := by
    simp only [forward, norm_smul, Real.norm_of_nonneg hPos.le, hNorm, mul_one]
  exact ⟨hN, by rw [normalize, hN, forward, smul_smul, inv_mul_cancel₀ hPos.ne', one_smul]⟩

private theorem forward_image_and_inverse (i : Fin 4) (s : Bool)
    (hLift : ∀ z ∈ disk, ‖lift i s z‖ = 1 ∧ project i (lift i s z) = z ∧
      1 / 4 < sgn s * lift i s z i) :
    ∀ x ∈ collar i, forward i s x ∈ imageCollar i s ∧
      backward i (forward i s x) = x ∧ ‖forward i s x‖ = rad i x := by
  intro x hx
  obtain ⟨hNorm, hPr, hSign⟩ := hLift (project i x) hx.1
  obtain ⟨hR, hN⟩ := normalize_forward i s x hx hNorm
  have hImage : forward i s x ∈ imageCollar i s := by
    change ‖forward i s x‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sgn s * normalize (forward i s x) i
    rw [hR, hN]
    exact ⟨collar_radius i x hx, hSign⟩
  refine ⟨hImage, ?_, hR⟩
  rw [backward, hR, hN, hPr, rad, sub_sub_cancel, insert_project]

private theorem backward_domain_and_inverse (i : Fin 4) (s : Bool)
    (hCap : ∀ q ∈ cap i s, project i (q : E4) ∈ disk ∧ lift i s (project i (q : E4)) = (q : E4)) :
    ∀ y ∈ imageCollar i s, backward i y ∈ collar i ∧ forward i s (backward i y) = y := by
  intro y hy
  have hR : ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 := hy.1
  have hPos := shell_positive y hy.1
  have hUnit : ‖normalize y‖ = 1 := by
    rw [normalize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le), inv_mul_cancel₀ hPos.ne']
  let q : Sphere := ⟨normalize y, mem_sphere_zero_iff_norm.mpr hUnit⟩
  have hq : q ∈ cap i s := hy.2
  obtain ⟨hD, hLift⟩ := hCap q hq
  change project i (normalize y) ∈ disk at hD
  change lift i s (project i (normalize y)) = normalize y at hLift
  have hPr : project i (backward i y) = project i (normalize y) := project_insert _ _ _
  have hAt : backward i y i = 1 - ‖y‖ := insert_at _ _ _
  refine ⟨?_, ?_⟩
  · change ‖project i (backward i y)‖ ^ 2 < 15 / 16 ∧ backward i y i ∈ Ioo (0 : ℝ) (1 / 2)
    rw [hPr, hAt]
    exact ⟨hD, by constructor <;> linarith only [hR.1, hR.2]⟩
  · rw [forward, rad, hAt, sub_sub_cancel, hPr, hLift, normalize, smul_smul,
      mul_inv_cancel₀ hPos.ne', one_smul]

private theorem disk_radicand_pos (z : E3) (hz : z ∈ disk) : 0 < 1 - ‖z‖ ^ 2 := by
  change ‖z‖ ^ 2 < (15 : ℝ) / 16 at hz
  linarith only [hz]

private theorem head_ne_zero (s : Bool) (z : E3) (hz : z ∈ disk) : head s z ≠ 0 := by
  have h := Real.sqrt_pos.2 (disk_radicand_pos z hz)
  cases s <;> simp [head, sgn, h.ne']

private theorem head_sq_add (s : Bool) (z : E3) (hz : z ∈ disk) : head s z ^ 2 + ‖z‖ ^ 2 = 1 := by
  have h := Real.sq_sqrt (disk_radicand_pos z hz).le
  have hSign : sgn s ^ 2 = 1 := by cases s <;> norm_num [sgn]
  rw [head, mul_pow, hSign, one_mul, h]
  ring

private def headDeriv (s : Bool) (z : E3) : E3 →L[ℝ] ℝ :=
  (-(head s z)⁻¹) • innerSL ℝ z

private theorem headDeriv_apply (s : Bool) (z w : E3) :
    headDeriv s z w = -(∑ j : Fin 3, z j * w j) / head s z := by
  simp only [headDeriv, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Real.inner_apply]
  ring

private theorem hasFDerivAt_head (s : Bool) (z : E3) (hz : z ∈ disk) :
    HasFDerivAt (head s) (headDeriv s z) z := by
  have hz0 := disk_radicand_pos z hz
  have hP : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hz0).ne'
  have hRad : HasFDerivAt (fun w : E3 => 1 - ‖w‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have hLin : sgn s • ((1 / (2 * Real.sqrt (1 - ‖z‖ ^ 2))) • (-(2 • innerSL ℝ z))) =
      headDeriv s z := by
    ext w
    cases s <;> simp [headDeriv, head, sgn, smul_eq_mul] <;> field_simp
  have h := (hRad.sqrt hz0.ne').const_smul (sgn s)
  rw [hLin] at h
  exact h

private def liftColumns (i : Fin 4) (s : Bool) (z : E3) : Fin 4 → E3 →L[ℝ] ℝ :=
  i.insertNth (headDeriv s z) (fun j : Fin 3 => EuclideanSpace.proj j)

private def liftDeriv (i : Fin 4) (s : Bool) (z : E3) : E3 →L[ℝ] E4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (liftColumns i s z))

private theorem liftDeriv_apply (i : Fin 4) (s : Bool) (z w : E3) :
    liftDeriv i s z w = insert i (-(∑ j : Fin 3, z j * w j) / head s z) w := by
  apply WithLp.ofLp_injective 2
  funext j
  change liftColumns i s z j w =
    insert i (-(∑ k : Fin 3, z k * w k) / head s z) w j
  rcases eq_or_ne j i with rfl | hj
  · simp only [liftColumns, Fin.insertNth_apply_same, headDeriv_apply, insert_at]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [liftColumns, Fin.insertNth_apply_succAbove, insert_above]
    rfl

private theorem hasFDerivAt_lift (i : Fin 4) (s : Bool) (z : E3) (hz : z ∈ disk) :
    HasFDerivAt (lift i s) (liftDeriv i s z) z := by
  let p : E3 → Fin 4 → ℝ := fun w => i.insertNth (head s w) (fun j : Fin 3 => w j)
  have hp : HasFDerivAt p (ContinuousLinearMap.pi (liftColumns i s z)) z := by
    apply hasFDerivAt_pi'.mpr
    intro j
    change HasFDerivAt (fun w => lift i s w j) (liftColumns i s z j) z
    rcases eq_or_ne j i with rfl | hj
    · simpa only [lift, insert_at, liftColumns, Fin.insertNth_apply_same] using hasFDerivAt_head s z hz
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [lift, insert_above, liftColumns, Fin.insertNth_apply_succAbove]
      exact PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z k
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (p z)).comp z hp

private theorem forward_derivative (i : Fin 4) (s : Bool) (x : E4) (hx : x ∈ collar i) (h : E4) :
    fderiv ℝ (forward i s) x h =
      rad i x • insert i (-(∑ j : Fin 3, project i x j * project i h j) / head s (project i x))
        (project i h) - h i • lift i s (project i x) := by
  have hRad : HasFDerivAt (rad i) (- (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).const_sub 1
  have hLift := (hasFDerivAt_lift i s (project i x) hx.1).comp x (projectCLM i).hasFDerivAt
  have hF : HasFDerivAt (forward i s)
      (rad i x • (liftDeriv i s (project i x)).comp (projectCLM i) +
        (- (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)).smulRight (lift i s (project i x))) x :=
    hRad.smul hLift
  rw [hF.fderiv]
  change rad i x • liftDeriv i s (project i x) (project i h) + (-(h i)) • lift i s (project i x) = _
  rw [liftDeriv_apply, neg_smul, ← sub_eq_add_neg]

private def reordered (i : Fin 4) : Fin 3 ⊕ PUnit.{1} ≃ Fin 4 :=
  ((finSuccEquiv' i).trans (Equiv.optionEquivSumPUnit (Fin 3))).symm

private theorem reordered_inl (i : Fin 4) (j : Fin 3) :
    reordered i (Sum.inl j) = i.succAbove j := by
  apply (reordered i).symm.injective
  simp [reordered]

private theorem reordered_inr (i : Fin 4) (j : PUnit.{1}) :
    reordered i (Sum.inr j) = i := by
  cases j
  apply (reordered i).symm.injective
  simp [reordered]

private theorem project_radial_basis (i : Fin 4) :
    project i (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  change (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = (0 : E3) j
  simp [EuclideanSpace.single, Fin.succAbove_ne]

private theorem project_tangent_basis (i : Fin 4) (j : Fin 3) :
    project i (EuclideanSpace.single (i.succAbove j) (1 : ℝ)) = EuclideanSpace.single j 1 := by
  apply WithLp.ofLp_injective 2
  funext k
  change (EuclideanSpace.single (i.succAbove j) (1 : ℝ)) (i.succAbove k) =
    (EuclideanSpace.single j (1 : ℝ)) k
  simp [EuclideanSpace.single]

private theorem tangent_basis_column (i : Fin 4) (s : Bool) (x : E4)
    (hx : x ∈ collar i) (j : Fin 3) :
    fderiv ℝ (forward i s) x (EuclideanSpace.single (i.succAbove j) (1 : ℝ)) =
      rad i x • insert i (-project i x j / head s (project i x)) (EuclideanSpace.single j 1) := by
  have hDot : (∑ k : Fin 3, project i x k * (EuclideanSpace.single j (1 : ℝ)) k) = project i x j := by
    simp [EuclideanSpace.single, mul_ite]
  have hAt : (EuclideanSpace.single (i.succAbove j) (1 : ℝ)) i = 0 := by
    simp [EuclideanSpace.single, (Fin.succAbove_ne i j).symm]
  rw [forward_derivative i s x hx, project_tangent_basis, hDot, hAt, zero_smul, sub_zero]

private theorem radial_basis_column (i : Fin 4) (s : Bool) (x : E4) (hx : x ∈ collar i) :
    fderiv ℝ (forward i s) x (EuclideanSpace.single i (1 : ℝ)) = -lift i s (project i x) := by
  have hInsert : insert i 0 0 = 0 := by
    apply WithLp.ofLp_injective 2
    funext j
    change insert i 0 0 j = (0 : E4) j
    rcases eq_or_ne j i with rfl | hj
    · simp only [insert_at, PiLp.zero_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [insert_above, PiLp.zero_apply]
  have hAt : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
  rw [forward_derivative i s x hx, project_radial_basis, hAt]
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_div, hInsert,
    smul_zero, one_smul, zero_sub]

private theorem block_determinant (z : E3) (a : ℝ) (ha : a ≠ 0)
    (hUnit : a ^ 2 + ‖z‖ ^ 2 = 1) :
    (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (fun j (_ : PUnit.{1}) => -z j) (fun (_ : PUnit.{1}) j => -z j / a)
      (fun (_ _ : PUnit.{1}) => -a)).det = -1 / a := by
  let B : Matrix (Fin 3) PUnit.{1} ℝ := fun j _ => -z j
  let C : Matrix PUnit.{1} (Fin 3) ℝ := fun _ j => -z j / a
  let D : Matrix PUnit.{1} PUnit.{1} ℝ := fun _ _ => -a
  change (Matrix.fromBlocks 1 B C D).det = _
  rw [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique, Matrix.sub_apply]
  change -a - (C * B) default default = -1 / a
  have hCB : (C * B) default default = ‖z‖ ^ 2 / a := by
    rw [Matrix.mul_apply, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change (-z j / a) * (-z j) = (z j) ^ 2 / a
    ring
  rw [hCB]
  apply (eq_div_iff ha).2
  calc
    (-a - ‖z‖ ^ 2 / a) * a = -(a ^ 2 + ‖z‖ ^ 2) := by field_simp; ring
    _ = -1 := by rw [hUnit]

private theorem forward_determinant (i : Fin 4) (s : Bool) (x : E4) (hx : x ∈ collar i) :
    |LinearMap.det (fderiv ℝ (forward i s) x).toLinearMap| =
      rad i x ^ 3 / |head s (project i x)| := by
  let r := rad i x
  let z := project i x
  let a := head s z
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix b b (fderiv ℝ (forward i s) x).toLinearMap
  let B : Matrix (Fin 3 ⊕ PUnit.{1}) (Fin 3 ⊕ PUnit.{1}) ℝ :=
    Matrix.fromBlocks 1 (fun j _ => -z j) (fun _ j => -z j / a) (fun _ _ => -a)
  let weights : Fin 3 ⊕ PUnit.{1} → ℝ := Sum.elim (fun _ => r) (fun _ => 1)
  have entry (k l : Fin 4) : M k l =
      fderiv ℝ (forward i s) x (EuclideanSpace.single l (1 : ℝ)) k := by
    simp only [M, b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
  have hM : M.submatrix (reordered i) (reordered i) = Matrix.of (fun k l => weights l * B k l) := by
    ext k l
    cases k with
    | inl k =>
      cases l with
      | inl l =>
        simp only [Matrix.submatrix_apply, reordered_inl, entry, tangent_basis_column i s x hx]
        simp [weights, B, Matrix.fromBlocks, Matrix.one_apply, PiLp.smul_apply, insert_above, EuclideanSpace.single, r]
      | inr l =>
        simp only [Matrix.submatrix_apply, reordered_inl, reordered_inr, entry, radial_basis_column i s x hx]
        simp [weights, B, Matrix.fromBlocks, lift, insert_above, z]
    | inr k =>
      cases l with
      | inl l =>
        simp only [Matrix.submatrix_apply, reordered_inr, reordered_inl, entry, tangent_basis_column i s x hx]
        simp [weights, B, Matrix.fromBlocks, PiLp.smul_apply, insert_at, r, z, a]
      | inr l =>
        simp only [Matrix.submatrix_apply, reordered_inr, entry, radial_basis_column i s x hx]
        simp [weights, B, Matrix.fromBlocks, lift, insert_at, z, a]
  have hWeights : (∏ j, weights j) = r ^ 3 := by
    simp [Fintype.prod_sum_type, weights, Finset.prod_const, Fintype.card_fin]
  have hDet : B.det = -1 / a :=
    block_determinant z a (head_ne_zero s z hx.1) (head_sq_add s z hx.1)
  have hR : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans (collar_radius i x hx).1
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_submatrix_equiv_self (reordered i) M,
    hM, Matrix.det_mul_row, hWeights, hDet, abs_mul, abs_div,
    abs_of_pos (pow_pos hR 3), abs_neg, abs_one, mul_one_div]

private theorem collar_data
    (hSmooth : ∀ i s, ContDiffOn ℝ ∞ (lift i s) disk)
    (hCap : ∀ i s (q : Sphere), q ∈ cap i s →
      project i (q : E4) ∈ disk ∧ lift i s (project i (q : E4)) = (q : E4))
    (hLift : ∀ i s z, z ∈ disk →
      ‖lift i s z‖ = 1 ∧ project i (lift i s z) = z ∧ 1 / 4 < sgn s * lift i s z i)
    (i : Fin 4) (s : Bool) :
    IsOpen (collar i) ∧ IsOpen (imageCollar i s) ∧
      ContDiffOn ℝ ∞ (forward i s) (collar i) ∧ ContDiffOn ℝ ∞ (backward i) (imageCollar i s) ∧
      (∀ x ∈ collar i, forward i s x ∈ imageCollar i s ∧
        backward i (forward i s x) = x ∧ ‖forward i s x‖ = rad i x) ∧
      (∀ y ∈ imageCollar i s, backward i y ∈ collar i ∧ forward i s (backward i y) = y) ∧
      (∀ x ∈ collar i, ∀ h : E4,
        let z := project i x
        let w := project i h
        fderiv ℝ (forward i s) x h =
          rad i x • insert i (-(∑ j : Fin 3, z j * w j) / head s z) w - h i • lift i s z) ∧
      ∀ x ∈ collar i,
        |LinearMap.det (fderiv ℝ (forward i s) x).toLinearMap| =
          rad i x ^ 3 / |head s (project i x)| :=
  ⟨collar_open i, imageCollar_open i s,
    forward_smooth i s (hSmooth i s), backward_smooth i s,
    forward_image_and_inverse i s (hLift i s), backward_domain_and_inverse i s (hCap i s),
    forward_derivative i s, forward_determinant i s⟩

theorem the_same_unit_ball_p3_sphere_caps_have_their_actual_collar_jacobian :
  let E4 := S4StereographicMetric.E4
  let E3 := EuclideanSpace ℝ (Fin 3)
  let sign := fun s : Bool => if s then (1 : ℝ) else -1
  let P := fun (i : Fin 4) (x : E4) => (WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j)) : E3)
  let put := fun (i : Fin 4) (t : ℝ) (z : E3) =>
    (WithLp.toLp 2 (i.insertNth t (fun j : Fin 3 => z j)) : E4)
  let head := fun (s : Bool) (z : E3) => sign s * Real.sqrt (1 - ‖z‖ ^ 2)
  let Φ := fun (i : Fin 4) (s : Bool) (z : E3) => put i (head s z) z
  let U := fun (i : Fin 4) => {x : E4 | ‖P i x‖ ^ 2 < 15 / 16 ∧ x i ∈ Set.Ioo (0 : ℝ) (1 / 2)}
  let N := fun (y : E4) => ‖y‖⁻¹ • y
  let V := fun (i : Fin 4) (s : Bool) =>
    {y : E4 | ‖y‖ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ 1 / 4 < sign s * N y i}
  let F := fun (i : Fin 4) (s : Bool) (x : E4) => (1 - x i) • Φ i s (P i x)
  let G := fun (i : Fin 4) (y : E4) => put i (1 - ‖y‖) (P i (N y))
  ∀ (i : Fin 4) (s : Bool),
    IsOpen (U i) ∧ IsOpen (V i s) ∧
    ContDiffOn ℝ ∞ (F i s) (U i) ∧ ContDiffOn ℝ ∞ (G i) (V i s) ∧
    (∀ x ∈ U i, F i s x ∈ V i s ∧ G i (F i s x) = x ∧ ‖F i s x‖ = 1 - x i) ∧
    (∀ y ∈ V i s, G i y ∈ U i ∧ F i s (G i y) = y) ∧
    (∀ x ∈ U i, ∀ h : E4,
      let z := P i x
      let w := P i h
      fderiv ℝ (F i s) x h =
        (1 - x i) • put i (-(∑ j : Fin 3, z j * w j) / head s z) w -
          h i • Φ i s z) ∧
    ∀ x ∈ U i,
      |LinearMap.det (fderiv ℝ (F i s) x).toLinearMap| =
        (1 - x i) ^ 3 / |head s (P i x)| := by
  dsimp only
  have h :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps
  exact collar_data (fun i s => (h.1 i s).2) h.2.2.1 h.2.2.2.1

#print axioms the_same_unit_ball_p3_sphere_caps_have_their_actual_collar_jacobian

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian
