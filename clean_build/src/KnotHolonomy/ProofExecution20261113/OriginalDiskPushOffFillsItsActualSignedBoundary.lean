import KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Family.KnotTubeMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3200000

open Set Function Filter Topology
open scoped InnerProductSpace ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Family.KnotComplement (Complement point_not_mem_image)
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM normalDirections)

open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffFillsItsActualSignedBoundary

variable {K : Representative}

private def unitSection (F : E2 → E2 →L[ℝ] E4) (v y : E2) : E4 :=
  ‖F y v‖⁻¹ • F y v

private def raw (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (t : ℝ) (y : E2) : E4 := d.map y + t • unitSection F v y

private def radicand (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (t : ℝ) (y : E2) : ℝ := ‖raw d F v t y‖ ^ 2 + 1 - ‖d.map y‖ ^ 2

private def filling (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (t : ℝ) (y : E2) : E4 :=
  (Real.sqrt (radicand d F v t y))⁻¹ • raw d F v t y

private theorem section_norm {F : E2 → E2 →L[ℝ] E4} {v y : E2}
    (hF : Injective (F y)) (hv : v ≠ 0) : ‖unitSection F v y‖ = 1 := by
  have hn : ‖F y v‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hv (hF (h.trans (map_zero _).symm)))
  rw [unitSection, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]

private theorem section_smooth {F : E2 → E2 →L[ℝ] E4} {v y : E2}
    (hs : ContDiffAt ℝ ∞ F y) (hF : Injective (F y)) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (unitSection F v) y := by
  have h : ContDiffAt ℝ ∞ (fun u => F u v) y := hs.clm_apply contDiffAt_const
  have hf : F y v ≠ 0 := fun hh => hv (hF (hh.trans (map_zero _).symm))
  exact ((h.norm ℝ hf).inv (norm_ne_zero_iff.mpr hf)).smul h

private theorem radicand_pos (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (hv : v ≠ 0) (t : ℝ) (ht : |t| < 1/4)
    (y : E2) (hy : y ∈ closedD2) (hF : Injective (F y)) :
    0 < radicand d F v t y := by
  have hy' := d.map_closedD2_norm_le_one y hy
  have hu := section_norm hF hv
  have habs : |⟪d.map y, unitSection F v y⟫_ℝ| ≤ 1 := by
    simpa only [hu, mul_one] using (abs_real_inner_le_norm (d.map y) (unitSection F v y)).trans
      (by rw [hu, mul_one]; exact hy')
  have h1 : |t * ⟪d.map y, unitSection F v y⟫_ℝ| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) habs
  have h2 := (neg_le_neg h1).trans (neg_abs_le (t * ⟪d.map y, unitSection F v y⟫_ℝ))
  rw [radicand, raw, norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one]
  have hs : ‖t‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [hs]
  nlinarith [sq_nonneg t]

private theorem filling_zero (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4) (v : E2) :
    filling d F v 0 = d.map := by
  funext y
  simp only [filling, radicand, raw, zero_smul, add_zero, add_sub_cancel_left,
    Real.sqrt_one, inv_one, one_smul]

private theorem proper_and_no_diagonal (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (hv : v ≠ 0) (t : ℝ) (ht : 0 < t) (ht' : |t| < 1/4)
    (y : E2) (hy : y ∈ closedD2) (hF : Injective (F y)) :
    ‖filling d F v t y‖ ≤ 1 ∧
      (‖filling d F v t y‖ = 1 ↔ ‖d.map y‖ = 1) ∧
      (‖d.map y‖ < 1 → filling d F v t y ≠ d.map y) := by
  let a := Real.sqrt (radicand d F v t y)
  have ha : 0 < a := Real.sqrt_pos.mpr (radicand_pos d F v hv t ht' y hy hF)
  have ha2 : a ^ 2 = ‖raw d F v t y‖ ^ 2 + 1 - ‖d.map y‖ ^ 2 :=
    Real.sq_sqrt (radicand_pos d F v hv t ht' y hy hF).le
  have hd := d.map_closedD2_norm_le_one y hy
  have hmul : ‖filling d F v t y‖ * a = ‖raw d F v t y‖ := by
    change ‖a⁻¹ • raw d F v t y‖ * a = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_comm a⁻¹, mul_assoc,
      inv_mul_cancel₀ ha.ne', mul_one]
  have hsquare : ‖d.map y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (d.map y)]
  have hraw : ‖raw d F v t y‖ ≤ a := by
    nlinarith [norm_nonneg (raw d F v t y)]
  have hle : ‖filling d F v t y‖ ≤ 1 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * ‖filling d F v t y‖ = ‖raw d F v t y‖ := (mul_comm _ _).trans hmul
      _ ≤ a := hraw
      _ = a * 1 := (mul_one _).symm
  refine ⟨hle, ⟨?_,?_⟩, ?_⟩
  · intro h
    rw [h, one_mul] at hmul
    rw [← hmul] at ha2
    nlinarith [norm_nonneg (d.map y)]
  · intro h
    have heq : ‖raw d F v t y‖ = a := by
      rw [h] at ha2
      nlinarith [norm_nonneg (raw d F v t y)]
    exact (mul_right_cancel₀ ha.ne') (by simpa only [hmul, one_mul] using heq)
  · intro hlt heq
    have hraw_vec : raw d F v t y = a • d.map y := by
      change a⁻¹ • raw d F v t y = d.map y at heq
      rw [← heq,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hraw_norm : ‖raw d F v t y‖ = a * ‖d.map y‖ := by
      rw [hraw_vec,norm_smul,Real.norm_of_nonneg ha.le]
    rw [hraw_norm,mul_pow] at ha2
    have hfactor : (a ^ 2 - 1) * (1 - ‖d.map y‖ ^ 2) = 0 := by linarith
    have hnot : 1 - ‖d.map y‖ ^ 2 ≠ 0 := by
      have hpos : 0 < 1 - ‖d.map y‖ ^ 2 := by nlinarith [norm_nonneg (d.map y)]
      exact hpos.ne'
    have ha1 : a = 1 := by
      have := (mul_eq_zero.mp hfactor).resolve_right hnot
      nlinarith
    rw [ha1,one_smul] at hraw_vec
    have hu0 : t • unitSection F v y = 0 := by
      apply add_left_cancel (a := d.map y)
      simpa only [raw,add_zero] using hraw_vec
    have hn := congrArg norm hu0
    rw [norm_zero,norm_smul,Real.norm_of_nonneg ht.le,section_norm hF hv,mul_one] at hn
    exact ht.ne' hn

private theorem boundary_formula (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle))
    (hQ : ∀ z, Bijective (Q z))
    (hFQ : ∀ (z : Circle) (w : E2), F (circlePoint z) (Q z w) = normalDirectionsCLM K z w)
    (hp : ∀ z, circlePoint (p z) = ‖(Q z).inverse (Q 1 (circlePoint 1))‖⁻¹ •
      (Q z).inverse (Q 1 (circlePoint 1)))
    (t : ℝ) (z : Circle) :
    filling d F (Q 1 (circlePoint 1)) t (circlePoint z) =
      (Real.sqrt (1+t^2))⁻¹ •
        (d.map (circlePoint z) + F (circlePoint z)
          ((t / ‖(Q z).inverse (Q 1 (circlePoint 1))‖) • Q 1 (circlePoint 1))) := by
  let v : E2 := Q 1 (circlePoint 1)
  let W : E2 := (Q z).inverse v
  have hi : (Q z).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (Q z).toLinearMap (hQ z)).toContinuousLinearEquiv,rfl⟩
  have hW : Q z W = v := hi.self_apply_inverse _
  have hnorm : ‖F (circlePoint z) v‖ = ‖W‖ := by
    rw [← hW,hFQ]
    exact (normalDirections K z).norm_map W
  have hsec : unitSection F v (circlePoint z) = normalDirectionsCLM K z (circlePoint (p z)) := by
    rw [unitSection, hnorm, ← hFQ, hp z, map_smul, map_smul]
    change ‖W‖⁻¹ • F (circlePoint z) v = ‖W‖⁻¹ • F (circlePoint z) (Q z W)
    rw [hW]
  have hlast : d.map (circlePoint z) = KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z :=
    d.boundary_eq z
  have hraw : raw d F v t (circlePoint z) =
      KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z +
        normalDirectionsCLM K z (t • circlePoint (p z)) := by rw [raw, hlast, hsec, map_smul]
  have hnormraw : ‖raw d F v t (circlePoint z)‖ ^ 2 = 1 + t^2 := by
    rw [hraw]
    change ‖KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z +
      normalDirections K z (t • circlePoint (p z))‖ ^ 2 = _
    rw [KnotHolonomy.Family.KnotTubeMap.numerator_norm_sq, norm_smul, circlePoint_norm,
      mul_one, Real.norm_eq_abs, sq_abs]
  change filling d F v t (circlePoint z) = (Real.sqrt (1+t^2))⁻¹ •
    (d.map (circlePoint z) + F (circlePoint z) ((t / ‖W‖) • v))
  rw [filling, radicand, hnormraw, d.boundary_eq, ambientKnot_norm]
  simp only [one_pow,add_sub_cancel_right]
  rw [raw, unitSection, hnorm, map_smul, smul_smul, div_eq_mul_inv, d.boundary_eq]

private theorem filling_velocity (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v y : E2) :
    HasDerivAt (fun t => filling d F v t y)
      (unitSection F v y - ⟪d.map y, unitSection F v y⟫_ℝ • d.map y) 0 := by
  let U := unitSection F v y
  let a := ⟪d.map y, U⟫_ℝ
  have hraw : HasDerivAt (fun t => raw d F v t y) U 0 := by
    change HasDerivAt ((fun _ : ℝ => d.map y) + (fun t : ℝ => t • U)) U 0
    simpa only [zero_add, one_smul, id] using (hasDerivAt_const (0 : ℝ) (d.map y)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const U)
  have h0 : raw d F v 0 y = d.map y := by simp [raw]
  have hrad : HasDerivAt (fun t => radicand d F v t y) (2*a) 0 := by
    simpa only [radicand,add_zero,sub_zero,h0,a] using
      ((hraw.norm_sq.add_const 1).sub_const (‖d.map y‖ ^ 2))
  have hr0 : radicand d F v 0 y = 1 := by simp [radicand,h0]
  have hsq := hrad.sqrt (by rw [hr0]; norm_num)
  have hsq' : HasDerivAt (fun t => Real.sqrt (radicand d F v t y)) a 0 := by
    simpa only [hr0, Real.sqrt_one, mul_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsq
  have hinv := hsq'.inv (by change Real.sqrt (radicand d F v 0 y) ≠ 0; rw [hr0]; simp)
  have hd : (Real.sqrt (radicand d F v 0 y))⁻¹ • U +
      (-a / (Real.sqrt (radicand d F v 0 y)) ^ 2) • raw d F v 0 y =
        U - a • d.map y := by
    simp only [hr0, Real.sqrt_one, inv_one, one_smul, one_pow, div_one, h0,
      neg_smul, sub_eq_add_neg]
  change HasDerivAt ((fun t => (Real.sqrt (radicand d F v t y))⁻¹) •
    (fun t => raw d F v t y)) (U - a • d.map y) 0
  rw [← hd]
  exact hinv.smul hraw

private theorem filling_joint_at_zero (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v y : E2) (hs : ContDiffAt ℝ ∞ (unitSection F v) y) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E2 => filling d F v z.1 z.2) (0,y) := by
  let x : ℝ × E2 := (0,y)
  have ht : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => z.1) x := contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => z.2) x := contDiffAt_snd
  have hbase : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => d.map z.2) x :=
    d.smooth.contDiffAt.comp x hy
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => unitSection F v z.2) x := by
    exact ContDiffAt.comp (f := fun z : ℝ × E2 => z.2) (g := unitSection F v) x hs hy
  have hraw : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => raw d F v z.1 z.2) x :=
    hbase.add (ht.smul hu)
  have hrad : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => radicand d F v z.1 z.2) x :=
    (((contDiff_norm_sq ℝ).contDiffAt.comp x hraw).add contDiffAt_const).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x hbase)
  have h0 : radicand d F v 0 y = 1 := by simp [radicand,raw]
  have hi : Real.sqrt (radicand d F v x.1 x.2) ≠ 0 := by
    change Real.sqrt (radicand d F v 0 y) ≠ 0
    rw [h0,Real.sqrt_one]
    norm_num
  have hrad0 : radicand d F v x.1 x.2 ≠ 0 := by
    change radicand d F v 0 y ≠ 0
    rw [h0]
    norm_num
  exact (((Real.contDiffAt_sqrt hrad0).comp x hrad).inv hi).smul hraw

private theorem ordered_derivative (d : ImmersedDisk K) (F : E2 → E2 →L[ℝ] E4)
    (v : E2) (p q : E2) :
    Matrix.det (fun i j =>
      (![fderiv ℝ (fun x : E2 × E2 => d.map x.1 - filling d F v 0 x.2) (p,q) (basis2 0,0),
         fderiv ℝ (fun x : E2 × E2 => d.map x.1 - filling d F v 0 x.2) (p,q) (basis2 1,0),
         fderiv ℝ (fun x : E2 × E2 => d.map x.1 - filling d F v 0 x.2) (p,q) (0,basis2 0),
         fderiv ℝ (fun x : E2 × E2 => d.map x.1 - filling d F v 0 x.2) (p,q) (0,basis2 1)] :
        Fin 4 → E4) j i) = doublePointDeterminant d.map p q := by
  let D : (E2 × E2) →L[ℝ] E4 :=
    (fderiv ℝ d.map p).comp (ContinuousLinearMap.fst ℝ E2 E2) -
    (fderiv ℝ d.map q).comp (ContinuousLinearMap.snd ℝ E2 E2)
  have hs : Differentiable ℝ d.map := d.smooth.differentiable (by simp)
  have ha := ((hs p).hasFDerivAt.comp (p,q)
    (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).sub
      ((hs q).hasFDerivAt.comp (p,q) (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt)
  have hD : fderiv ℝ (fun x : E2 × E2 => d.map x.1 - filling d F v 0 x.2) (p,q) = D := by
    rw [filling_zero]
    exact ha.fderiv
  rw [hD]
  let signs : Fin 4 → ℝ := ![1,1,-1,-1]
  have hm : (fun i j => (![D (basis2 0,0),D (basis2 1,0),D (0,basis2 0),D (0,basis2 1)] :
      Fin 4 → E4) j i) = doublePointMatrix d.map p q * Matrix.diagonal signs := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases j <;> simp [D,doublePointMatrix,signs]
  rw [hm,Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_four]
  simp [signs,doublePointDeterminant]

/-- This fixes an actual smooth proper filling for the same disk frame and normalized graph.
At zero the raw disk is unchanged. Positive radius excludes exact diagonal zeros. The
ordered double-point determinant at zero time is measured in the literal product order;
this does not assert the complete positive-time coincidence count or the Gauss equality. -/
theorem the_actual_disk_frame_graph_has_a_proper_same_disk_filling (d : ImmersedDisk K) :
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∀ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)),
    (∀ z, Bijective (Q z)) →
    (∀ (z : Circle) (u : E2), F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) →
    (∀ z, circlePoint (p z) = ‖(Q z).inverse (Q 1 (circlePoint 1))‖⁻¹ •
      (Q z).inverse (Q 1 (circlePoint 1))) →
    ∃ G : ℝ → E2 → E4, G 0 = d.map ∧
      (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y)) ∧
      (∀ t : ℝ, 0 < t → t < 1/4 →
        (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G t) y ∧ ‖G t y‖ ≤ 1 ∧
          (‖G t y‖ = 1 ↔ ‖y‖ = 1)) ∧
        (∀ y ∈ interiorD2, G t y ≠ d.map y) ∧
        (∀ P : C(Circle,Complement K), (∀ z, ((P z : S3) : E4) =
          (Real.sqrt (1+t^2))⁻¹ • (d.map (circlePoint z) + F (circlePoint z)
            ((t / ‖(Q z).inverse (Q 1 (circlePoint 1))‖) • Q 1 (circlePoint 1)))) →
          (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
          ∀ x ∈ closedD2, ∀ y ∈ closedD2, (‖x‖ = 1 ∨ ‖y‖ = 1) → d.map x ≠ G t y)) ∧
      (∀ y ∈ closedD2, ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
        w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) ∧
      (∀ x y : E2, ∀ a b : E2,
        fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (x,y) (a,b) =
          fderiv ℝ d.map x a - fderiv ℝ d.map y b) ∧
      (∀ x y : E2, Matrix.det (fun i j =>
        (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (x,y) (basis2 0,0),
           fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (x,y) (basis2 1,0),
           fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (x,y) (0,basis2 0),
           fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (x,y) (0,basis2 1)] :
          Fin 4 → E4) j i) = doublePointDeterminant d.map x y) := by
  intro F Q p hQ hFQ hp
  obtain ⟨R,hR⟩ := Classical.choose_spec
    (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
  have hF : ∀ y ∈ closedD2, ContDiffAt ℝ ∞ F y ∧ Injective (F y) ∧
      ∀ u : E2, F y u ∈ (LinearMap.range (fderiv ℝ d.map y).toLinearMap)ᗮ := by
    intro y hy
    obtain ⟨hs,_hRs,hN,hInv,_hRight,_hDet⟩ := hR y hy
    refine ⟨hs,?_,hN⟩
    intro a b hab
    exact (hInv a).symm.trans ((congrArg (R y) hab).trans (hInv b))
  let v := Q 1 (circlePoint 1)
  have hv : v ≠ 0 := by
    intro hv
    have he : circlePoint 1 = 0 := (hQ 1).1 (hv.trans (map_zero _).symm)
    have hh := circlePoint_norm 1
    rw [he,norm_zero] at hh
    exact zero_ne_one hh
  refine ⟨filling d F v,filling_zero d F v,?_,?_,?_,?_,ordered_derivative d F v⟩
  · intro y hy
    exact filling_joint_at_zero d F v y (section_smooth (hF y hy).1 (hF y hy).2.1 hv)
  · intro t ht hsmall
    have habs : |t| < 1/4 := by rwa [abs_of_pos ht]
    have hproper := fun y hy => proper_and_no_diagonal d F v hv t ht habs y hy (hF y hy).2.1
    have hd_proper (y : E2) (hy : y ∈ closedD2) : ‖d.map y‖ = 1 ↔ ‖y‖ = 1 := by
      have hyn : ‖y‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hy
      constructor
      · intro he
        by_contra hn
        have hin : y ∈ interiorD2 := by
          simpa [interiorD2, Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hyn hn
        exact (d.interior_mem y hin).ne he
      · intro he
        obtain ⟨z,hz⟩ := exists_circlePoint_of_norm_eq_one y he
        rw [← hz, d.boundary_eq, ambientKnot_norm]
    refine ⟨?_,?_,?_⟩
    · intro y hy
      have hs := section_smooth (hF y hy).1 (hF y hy).2.1 hv
      have hr : ContDiffAt ℝ ∞ (raw d F v t) y := by
        change ContDiffAt ℝ ∞ (d.map + t • unitSection F v) y
        exact d.smooth.contDiffAt.add (ContDiffAt.const_smul t hs)
      have hd : ContDiffAt ℝ ∞ (radicand d F v t) y :=
        (((contDiff_norm_sq ℝ).contDiffAt.comp y hr).add contDiffAt_const).sub
          ((contDiff_norm_sq ℝ).contDiffAt.comp y d.smooth.contDiffAt)
      have hp0 := radicand_pos d F v hv t habs y hy (hF y hy).2.1
      have hsq := (Real.contDiffAt_sqrt hp0.ne').comp y hd
      exact ⟨(hsq.inv (Real.sqrt_pos.mpr hp0).ne').smul hr,(hproper y hy).1,
        (hproper y hy).2.1.trans (hd_proper y hy)⟩
    · intro y hy
      exact (hproper y (interiorD2_subset_closedD2 hy)).2.2 (d.interior_mem y hy)
    · intro P hP
      have hb : ∀ z, filling d F v t (circlePoint z) = ((P z : S3) : E4) :=
        fun z => (boundary_formula d F Q p hQ hFQ hp t z).trans (hP z).symm
      refine ⟨hb,?_⟩
      intro x hx y hy hrim heq
      have he : ‖d.map x‖ = ‖filling d F v t y‖ := congrArg norm heq
      have hxy : ‖x‖ = 1 ↔ ‖y‖ = 1 := by
        rw [← hd_proper x hx, he, (hproper y hy).2.1, hd_proper y hy]
      have hxb : ‖x‖ = 1 := hrim.elim id hxy.mpr
      obtain ⟨z,hz⟩ := exists_circlePoint_of_norm_eq_one x hxb
      obtain ⟨w,hw⟩ := exists_circlePoint_of_norm_eq_one y (hxy.mp hxb)
      rw [← hz,← hw,d.boundary_eq,hb] at heq
      exact point_not_mem_image (P w) ⟨z,Subtype.ext heq⟩
  · intro y hy
    let U := unitSection F v y
    let a := ⟪d.map y,U⟫_ℝ
    have hU : ‖U‖ = 1 := section_norm (hF y hy).2.1 hv
    have hnormal : U ∈ (LinearMap.range (fderiv ℝ d.map y).toLinearMap)ᗮ :=
      Submodule.smul_mem _ _ ((hF y hy).2.2 v)
    have hlt : |a| < 1 := by
      have hyn : ‖y‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hy
      rcases lt_or_eq_of_le hyn with h | h
      · have hin : y ∈ interiorD2 := by simpa [interiorD2,Metric.mem_ball,dist_zero_right] using h
        have b := abs_real_inner_le_norm (d.map y) U
        rw [hU,mul_one] at b
        exact b.trans_lt (d.interior_mem y hin)
      · obtain ⟨z,hz⟩ := exists_circlePoint_of_norm_eq_one y h
        let W : E2 := (Q z).inverse v
        have hi : (Q z).IsInvertible :=
          ⟨(LinearEquiv.ofBijective (Q z).toLinearMap (hQ z)).toContinuousLinearEquiv,rfl⟩
        have hW : Q z W = v := hi.self_apply_inverse _
        have hn := ((KnotHolonomy.Family.KnotNormalTwoFrame.normalPlane_mem_iff K z
          (normalDirections K z W)).mp
            (KnotHolonomy.Family.KnotNormalTwoFrame.normalDirections_mem K z W)).1
        change |⟪d.map y,‖F y v‖⁻¹ • F y v⟫_ℝ| < 1
        rw [← hz, real_inner_smul_right, ← hW, hFQ, d.boundary_eq]
        change |‖normalDirections K z W‖⁻¹ *
          ⟪KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z,
            normalDirections K z W⟫_ℝ| < 1
        rw [hn,mul_zero,abs_zero]
        norm_num
    refine ⟨U-a • d.map y,filling_velocity d F v y,?_⟩
    intro htan
    have hz := hnormal _ htan
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hU,one_pow] at hz
    change 1 - a * a = 0 at hz
    rw [abs_lt] at hlt
    have hplus : 0 < 1 + a := by linarith [hlt.1]
    nlinarith [mul_pos (sub_pos.mpr hlt.2) hplus]
  · intro x y a b
    rw [filling_zero]
    have hs := d.smooth.differentiable (by simp)
    have ha := ((hs x).hasFDerivAt.comp (x,y)
      (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt).sub
        ((hs y).hasFDerivAt.comp (x,y) (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt)
    exact congrArg (fun f : (E2 × E2) →L[ℝ] E4 => f (a,b)) ha.fderiv

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffFillsItsActualSignedBoundary
