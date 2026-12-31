import Mathlib.Basic.Real.Sign
import KnotHolonomy.ProofExecution20261113.OriginalSignedMetricVolumeDetectsTheActualOrientation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function Bundle Manifold Module MeasureTheory
open scoped Classical Topology ContDiff Manifold BigOperators Bundle Matrix MeasureTheory ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedTangentVolumeTracksEveryOrientationIncludingSingularFrames

variable {K : Representative} {d : ImmersedDisk K}

private theorem preferred_axes (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    let o := ASDGeometry.orientationForm G q
    let v := ASDGeometry.tangentFrame G q
    let A := ASDGeometry.metricGram G g q
    let V := ASDGeometry.volumeCoefficient G g q
    o v ≠ 0 ∧ 0 < A.det ∧ |V| = Real.sqrt A.det ∧
    V ≠ 0 ∧ 0 < V / o v := by
  intro o v A V
  have hn : o v ≠ 0 := by
    have hv : v = fun i : Fin 4 =>
        (ASDGeometry.tangentCoordinates G q).symm (EuclideanSpace.single i 1) := by
      funext i
      exact congrArg (ASDGeometry.tangentCoordinates G q).symm
        (EuclideanSpace.basisFun_apply (Fin 4) ℝ i)
    rw [hv]
    exact OriginalASDRegularSourcePRO002HigherHodgeFrame.same_physical_orientation_nonzero_in_any_axes
      G q (ASDGeometry.tangentCoordinates G q).symm
  have hg : A.PosDef :=
    @CFCMetricReadout.metricGram_posDef 4 (ASDGeometry.Complement G) _
      (ASDGeometry.complementCharts G) (ASDGeometry.complementManifold G) g q
  have hr : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hg.det_pos
  have hv : V = (if 0 < o v then (1 : ℝ) else -1) * Real.sqrt A.det := rfl
  have ha : |V| = Real.sqrt A.det := by
    rw [hv, abs_mul, abs_of_pos hr]
    split <;> simp
  refine ⟨hn, hg.det_pos, ha, abs_pos.mp (by rw [ha]; exact hr), ?_⟩
  rw [hv]
  rcases hn.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, neg_one_mul]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hr) h
  · rw [ite_eq_left h, one_mul]
    exact div_pos hr h

private theorem tangent_columns (G : Completion.Geometry d) (q : ASDGeometry.Complement G)
    (w : Fin 4 → TangentSpace (𝓡 4) q) :
    let v := ASDGeometry.tangentFrame G q
    let o := ASDGeometry.orientationForm G q
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (w j)).ofLp i
    (∀ j, w j = ∑ i, M i j • v i) ∧ o w = o v * M.det := by
  intro v o M
  let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let C := ASDGeometry.tangentCoordinates G q
  let b := E.map C.symm.toLinearEquiv
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) = v := rfl
  have hm : b.det w = M.det := by
    rw [Basis.det_apply]
    congr 1
  constructor
  · intro j
    have h := congrArg (fun x : Model 4 => C.symm x) (E.sum_repr (C (w j)))
    simp only [map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.symm
  · have h := congrArg (fun t : TangentSpace (𝓡 4) q [⋀^Fin 4]→ₗ[ℝ] ℝ => t w)
      (o.toAlternatingMap.eq_smul_basis_det b)
    change o w = o b * b.det w at h
    rw [hb, hm] at h
    exact h

private theorem coordinate_product (G : Completion.Geometry d) (q : ASDGeometry.Complement G)
    (w u : Fin 4 → TangentSpace (𝓡 4) q) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ j, w j = ∑ i, B i j • u i) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (w j)).ofLp i
    let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (u j)).ofLp i
    M = U * B ∧ M.det = U.det * B.det := by
  intro M U
  let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b := E.map (ASDGeometry.tangentCoordinates G q).symm.toLinearEquiv
  have hm : M = U * B := by
    ext i j
    rw [Matrix.mul_apply]
    change b.coord i (w j) = ∑ k, b.coord i (u k) * B k j
    rw [h j, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul, mul_comm]
  exact ⟨hm, by rw [hm, Matrix.det_mul]⟩

private theorem gram_change {X : Type} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] (T : X →L[ℝ] X →L[ℝ] ℝ)
    (w u : Fin 4 → X) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ j, w j = ∑ i, B i j • u i) :
    let H := Matrix.of (fun i j => T (w i) (w j))
    let A := Matrix.of (fun i j => T (u i) (u j))
    H = B.transpose * A * B ∧
    H.det = B.det ^ 2 * A.det ∧
    Real.sqrt H.det = |B.det| * Real.sqrt A.det := by
  intro H A
  have hm : H = B.transpose * A * B := by
    apply Matrix.ext
    intro i j
    simp only [H, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    simp only [h, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hd : H.det = B.det ^ 2 * A.det := by
    rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  refine ⟨hm, hd, ?_⟩
  rw [hd, Real.sqrt_mul (sq_nonneg B.det), Real.sqrt_sq_eq_abs]

private theorem positive_ratio (a b V t : ℝ)
    (ha : a ≠ 0) (hv : V ≠ 0) (hr : 0 < V / a) (hb : b = a * t) :
    let J := V * t
    J = V / a * b ∧
    (0 < J ↔ 0 < b) ∧
    (J < 0 ↔ b < 0) ∧
    (J = 0 ↔ b = 0) ∧
    (J = 0 ↔ t = 0) ∧
    Real.sign J = Real.sign b ∧
    Real.sign b * J = |J| ∧
    Real.sign b * |J| = J := by
  intro J
  have hj : J = V / a * b := by
    rw [hb, ← mul_assoc, div_mul_cancel₀ _ ha]
  have hp : 0 < J ↔ 0 < b := by
    rw [hj, mul_pos_iff_of_pos_left hr]
  have hn : J < 0 ↔ b < 0 := by
    calc
      J < 0 ↔ 0 < -J := neg_pos.symm
      _ ↔ 0 < V / a * (-b) := by rw [hj, mul_neg]
      _ ↔ 0 < -b := mul_pos_iff_of_pos_left hr
      _ ↔ b < 0 := neg_pos
  have hz : J = 0 ↔ b = 0 := by
    rw [hj, mul_eq_zero, or_iff_right hr.ne']
  have ht : J = 0 ↔ t = 0 := by
    unfold J
    rw [mul_eq_zero, or_iff_right hv]
  refine ⟨hj, hp, hn, hz, ht, ?_⟩
  rcases lt_trichotomy b 0 with h | h | h
  · rw [Real.sign_of_neg (hn.mpr h), Real.sign_of_neg h, abs_of_neg (hn.mpr h),
      neg_one_mul, neg_one_mul, neg_neg]
    exact ⟨rfl, rfl, rfl⟩
  · rw [hz.mpr h, h, Real.sign_zero, abs_zero, zero_mul]
    exact ⟨rfl, rfl, rfl⟩
  · rw [Real.sign_of_pos (hp.mpr h), Real.sign_of_pos h, abs_of_pos (hp.mpr h), one_mul]
    exact ⟨rfl, rfl, rfl⟩

private theorem alternate_columns (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (w : Fin 4 → TangentSpace (𝓡 4) q)
    (u : Fin 4 → TangentSpace (𝓡 4) q) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ j, w j = ∑ i, B i j • u i) :
    let o := ASDGeometry.orientationForm G q
    let V := ASDGeometry.volumeCoefficient G g q
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (w j)).ofLp i
    let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (u j)).ofLp i
    let A := Matrix.of (fun i j => g.tensor q (u i) (u j))
    M = U * B ∧
    M.det = U.det * B.det ∧
    o w = o u * B.det ∧
    V * M.det = V * U.det * B.det ∧
    |V * M.det| = |B.det| * Real.sqrt A.det ∧
    (V * M.det ≠ 0 → B.det ≠ 0 ∧ U.det ≠ 0 ∧ 0 < Real.sqrt A.det) := by
  intro o V M U A
  obtain ⟨hm, hd⟩ := coordinate_product G q w u B h
  obtain ⟨_, hw⟩ := tangent_columns G q w
  obtain ⟨hu, ho⟩ := tangent_columns G q u
  have he : o w = o u * B.det := by
    change o w = o (ASDGeometry.tangentFrame G q) * M.det at hw
    change o u = o (ASDGeometry.tangentFrame G q) * U.det at ho
    rw [hw, ho, hd, mul_assoc]
  have hj : V * M.det = V * U.det * B.det := by rw [hd, mul_assoc]
  have hg : Real.sqrt A.det = |U.det| * Real.sqrt (ASDGeometry.metricGram G g q).det :=
    (gram_change (g.tensor q) u (ASDGeometry.tangentFrame G q) U hu).2.2
  obtain ⟨_, _, hv, _, _⟩ := preferred_axes G g q
  have ha : |V * M.det| = |B.det| * Real.sqrt A.det := by
    rw [hj, abs_mul, abs_mul, hg]
    change |V| = _ at hv
    rw [hv]
    ring
  refine ⟨hm, hd, he, hj, ha, ?_⟩
  intro hn
  rw [hj] at hn
  obtain ⟨hvu, hb⟩ := mul_ne_zero_iff.mp hn
  have hpos : 0 < |B.det| * Real.sqrt A.det := by
    rw [← ha, hj]
    exact abs_pos.mpr hn
  exact ⟨hb, (mul_ne_zero_iff.mp hvu).2, (mul_pos_iff_of_pos_left (abs_pos.mpr hb)).mp hpos⟩

private theorem divide_by_signed_density (J o D : ℝ) (hn : J ≠ 0)
    (hs : Real.sign J = Real.sign o) (hd : D = J ^ 2)
    (hl : Real.sign o * J = |J|) (hr : Real.sign o * |J| = J) :
    0 < D ∧ 0 < |J| ∧
    Real.sign o * Real.sign o = 1 ∧
    ∀ a c : ℝ,
      (a * J = c ↔ a * |J| = Real.sign o * c) ∧
      (a * J = c ↔ a = Real.sign o * c / Real.sqrt D) ∧
      (a * J = c → |a| * Real.sqrt D = |c|) := by
  have hp : 0 < |J| := abs_pos.mpr hn
  have hsquare : Real.sign o * Real.sign o = 1 := by
    rw [← hs]
    rcases Real.sign_apply_eq_of_ne_zero J hn with h | h
    · rw [h, neg_one_mul, neg_neg]
    · rw [h, one_mul]
  have hroot : Real.sqrt D = |J| := by rw [hd, Real.sqrt_sq_eq_abs]
  refine ⟨by rw [hd]; exact sq_pos_of_ne_zero hn, hp, hsquare, ?_⟩
  intro a c
  have hiff : a * J = c ↔ a * |J| = Real.sign o * c := by
    constructor
    · intro he
      rw [← he, ← hl, mul_left_comm]
    · intro he
      calc
        a * J = a * (Real.sign o * |J|) := by rw [hr]
        _ = Real.sign o * (a * |J|) := mul_left_comm _ _ _
        _ = c := by rw [he, ← mul_assoc, hsquare, one_mul]
  refine ⟨hiff, ?_, ?_⟩
  · rw [hroot, eq_div_iff hp.ne']
    exact hiff
  · intro he
    rw [hroot, ← he, abs_mul]

theorem the_signed_tangent_volume_tracks_every_orientation_including_singular_frames :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (w : Fin 4 → TangentSpace (𝓡 4) q),
    let v := ASDGeometry.tangentFrame G q
    let o := ASDGeometry.orientationForm G q
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient G g q
    let J := V * M.det
    let A := ASDGeometry.metricGram G g q
    let H := Matrix.of (fun i j => g.tensor q (w i) (w j))
    o v ≠ 0 ∧ V ≠ 0 ∧ 0 < V / o v ∧
    (∀ j, w j = ∑ i, M i j • v i) ∧
    o w = o v * M.det ∧
    J = V / o v * o w ∧
    (0 < J ↔ 0 < o w) ∧
    (J < 0 ↔ o w < 0) ∧
    (J = 0 ↔ o w = 0) ∧
    (J = 0 ↔ M.det = 0) ∧
    Real.sign J = Real.sign (o w) ∧
    Real.sign (o w) * J = |J| ∧
    Real.sign (o w) * |J| = J ∧
    H = M.transpose * A * M ∧
    H.det = M.det ^ 2 * A.det ∧
    (M.det ≠ 0 ↔ 0 < H.det) ∧
    H.det = J ^ 2 ∧
    |J| = Real.sqrt H.det ∧
    J = Real.sign (o w) * Real.sqrt H.det ∧
    (M.det ≠ 0 →
      0 < H.det ∧ 0 < |J| ∧
      Real.sign (o w) * Real.sign (o w) = 1 ∧
      ∀ a c : ℝ,
        (a * J = c ↔ a * |J| = Real.sign (o w) * c) ∧
        (a * J = c ↔ a = Real.sign (o w) * c / Real.sqrt H.det) ∧
        (a * J = c → |a| * Real.sqrt H.det = |c|)) ∧
    (∀ (u : Fin 4 → TangentSpace (𝓡 4) q) (B : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ j, w j = ∑ i, B i j • u i) →
      let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        (ASDGeometry.tangentCoordinates G q (u j)).ofLp i
      let D := Matrix.of (fun i j => g.tensor q (u i) (u j))
      M = U * B ∧
      M.det = U.det * B.det ∧
      o w = o u * B.det ∧
      J = V * U.det * B.det ∧
      |J| = |B.det| * Real.sqrt D.det ∧
      (J ≠ 0 → B.det ≠ 0 ∧ U.det ≠ 0 ∧ 0 < Real.sqrt D.det)) := by
  intro K d G g q w v o M V J A H
  obtain ⟨hn, hp, ha, hv, hr⟩ := preferred_axes G g q
  obtain ⟨hw, ho⟩ := tangent_columns G q w
  obtain ⟨hj, hpos, hneg, hz, hd, hs, hsj, hsa⟩ :=
    positive_ratio (o v) (o w) V M.det hn hv hr ho
  obtain ⟨hm, hdet, habs⟩ := gram_change (g.tensor q) w v M hw
  change Real.sqrt H.det = |M.det| * Real.sqrt A.det at habs
  change |V| = Real.sqrt A.det at ha
  have hJ : |J| = Real.sqrt H.det := by
    unfold J
    rw [habs, abs_mul, ha, mul_comm]
  have hfull : M.det ≠ 0 ↔ 0 < H.det := by
    change H.det = M.det ^ 2 * A.det at hdet
    have hA : 0 < A.det := hp
    rw [hdet, mul_pos_iff_of_pos_right hA]
    exact sq_pos_iff.symm
  have hsq : H.det = J ^ 2 := by
    have hnonneg : 0 ≤ H.det := by
      change H.det = M.det ^ 2 * A.det at hdet
      rw [hdet]
      exact mul_nonneg (sq_nonneg _) hp.le
    rw [← sq_abs J, hJ, Real.sq_sqrt hnonneg]
  refine ⟨hn, hv, hr, hw, ho, hj, hpos, hneg, hz, hd, hs, hsj, hsa,
    hm, hdet, hfull, hsq, hJ, ?_, ?_, alternate_columns G g q w⟩
  · rw [← hJ]
    exact hsa.symm
  · intro h
    exact divide_by_signed_density J (o w) H.det
      (fun he => h (hd.mp he)) hs hsq hsj hsa

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (w : Fin 4 → TangentSpace (𝓡 4) q),
    let v := ASDGeometry.tangentFrame G q
    let o := ASDGeometry.orientationForm G q
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient G g q
    let J := V * M.det
    let A := ASDGeometry.metricGram G g q
    let H := Matrix.of (fun i j => g.tensor q (w i) (w j))
    o v ≠ 0 ∧ V ≠ 0 ∧ 0 < V / o v ∧
    (∀ j, w j = ∑ i, M i j • v i) ∧
    o w = o v * M.det ∧
    J = V / o v * o w ∧
    (0 < J ↔ 0 < o w) ∧
    (J < 0 ↔ o w < 0) ∧
    (J = 0 ↔ o w = 0) ∧
    (J = 0 ↔ M.det = 0) ∧
    Real.sign J = Real.sign (o w) ∧
    Real.sign (o w) * J = |J| ∧
    Real.sign (o w) * |J| = J ∧
    H = M.transpose * A * M ∧
    H.det = M.det ^ 2 * A.det ∧
    (M.det ≠ 0 ↔ 0 < H.det) ∧
    H.det = J ^ 2 ∧
    |J| = Real.sqrt H.det ∧
    J = Real.sign (o w) * Real.sqrt H.det ∧
    (M.det ≠ 0 →
      0 < H.det ∧ 0 < |J| ∧
      Real.sign (o w) * Real.sign (o w) = 1 ∧
      ∀ a c : ℝ,
        (a * J = c ↔ a * |J| = Real.sign (o w) * c) ∧
        (a * J = c ↔ a = Real.sign (o w) * c / Real.sqrt H.det) ∧
        (a * J = c → |a| * Real.sqrt H.det = |c|)) ∧
    (∀ (u : Fin 4 → TangentSpace (𝓡 4) q) (B : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ j, w j = ∑ i, B i j • u i) →
      let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        (ASDGeometry.tangentCoordinates G q (u j)).ofLp i
      let D := Matrix.of (fun i j => g.tensor q (u i) (u j))
      M = U * B ∧
      M.det = U.det * B.det ∧
      o w = o u * B.det ∧
      J = V * U.det * B.det ∧
      |J| = |B.det| * Real.sqrt D.det ∧
      (J ≠ 0 → B.det ≠ 0 ∧ U.det ≠ 0 ∧ 0 < Real.sqrt D.det)) := the_signed_tangent_volume_tracks_every_orientation_including_singular_frames

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedTangentVolumeTracksEveryOrientationIncludingSingularFrames
