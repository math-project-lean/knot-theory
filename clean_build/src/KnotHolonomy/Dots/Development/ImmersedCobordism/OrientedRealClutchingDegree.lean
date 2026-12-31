import KnotHolonomy.Dots.Development.ImmersedCobordism.ActualNormalClutchingDegree

/-! # Actual degree under general oriented real frame changes

A positive real linear map of the complex plane is not presumed complex
linear.  Keeping its first column fixed, we continuously interpolate its
second column to multiplication by that first column.  The determinant is the
positive convex combination of the original determinant and the squared norm
of the first column.  This is a genuine homotopy through invertible real maps.

Normalizing actual nonzero vectors then proves the degree action law.  In
particular, every disk-extendible oriented real frame change preserves the
degree of an actual nowhere-zero vector trace.  The disk extension is a
continuous family of actual real linear maps with positive determinants, not
an assumed winding-number equality.  No bundle Euler or gluing identification
is asserted by these linear/topological helper results.
-/
noncomputable section
open Set Function Topology Bundle unitInterval
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

#check (∀ (z : ℂ), z ≠ 0 → Circle)

def normalNonzeroComplexPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

#check (∀ (z : ℂ) (hz : z ≠ 0), (normalNonzeroComplexPhase z hz : ℂ) = ‖z‖⁻¹ • z)

theorem normalNonzeroComplexPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (normalNonzeroComplexPhase z hz : ℂ) = ‖z‖⁻¹ • z := rfl

#check (∀ (z : Circle), normalNonzeroComplexPhase (z : ℂ) z.coe_ne_zero = z)

theorem normalNonzeroComplexPhase_circle (z : Circle) :
    normalNonzeroComplexPhase (z : ℂ) z.coe_ne_zero = z := by
  apply Circle.ext
  change ‖(z : ℂ)‖⁻¹ • (z : ℂ) = (z : ℂ)
  rw [Circle.norm_coe, inv_one, one_smul]

#check (∀ (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0),
  normalNonzeroComplexPhase (z * w) (mul_ne_zero hz hw) =
    normalNonzeroComplexPhase z hz * normalNonzeroComplexPhase w hw)

theorem normalNonzeroComplexPhase_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    normalNonzeroComplexPhase (z * w) (mul_ne_zero hz hw) =
      normalNonzeroComplexPhase z hz * normalNonzeroComplexPhase w hw := by
  apply Circle.ext
  change ‖z * w‖⁻¹ • (z * w) = (‖z‖⁻¹ • z) * (‖w‖⁻¹ • w)
  rw [norm_mul, mul_inv, smul_mul_smul_comm]

section PhaseMaps
variable {X : Type*} [TopologicalSpace X]

#check (∀ (v : C(X, ℂ)), (∀ x, v x ≠ 0) → C(X, Circle))

def normalNonzeroPhaseMap (v : C(X, ℂ)) (hv : ∀ x, v x ≠ 0) : C(X, Circle) where
  toFun x := normalNonzeroComplexPhase (v x) (hv x)
  continuous_toFun :=
    ((v.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hv x))).smul v.continuous).subtype_mk
      (fun x => (normalNonzeroComplexPhase (v x) (hv x)).property)

end PhaseMaps

#check (ℂ → ℂ →L[ℝ] ℂ)

def normalRealComplexMultiply (z : ℂ) : ℂ →L[ℝ] ℂ where
  toFun v := z * v
  map_add' v w := mul_add z v w
  map_smul' c v := by
    change z * ((c : ℂ) * v) = (c : ℂ) * (z * v)
    ring
  cont := continuous_const.mul continuous_id

#check (∀ (L : ℂ →L[ℝ] ℂ),
  LinearMap.det L.toLinearMap = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re)

theorem normalRealFrame_det_columns (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det L.toLinearMap = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, mul_comm]

#check (∀ (L : ℂ →L[ℝ] ℂ), 0 < LinearMap.det L.toLinearMap → Bijective L)

theorem normalRealFrame_bijective (L : ℂ →L[ℝ] ℂ) (hL : 0 < LinearMap.det L.toLinearMap) :
    Bijective L := by
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    by_contra h
    exact hL.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hi : Injective L := LinearMap.ker_eq_bot.mp hk
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

#check (∀ (L : ℂ →L[ℝ] ℂ), 0 < LinearMap.det L.toLinearMap →
  ∀ v : ℂ, v ≠ 0 → L v ≠ 0)

theorem normalRealFrame_apply_ne_zero (L : ℂ →L[ℝ] ℂ)
    (hL : 0 < LinearMap.det L.toLinearMap) (v : ℂ) (hv : v ≠ 0) : L v ≠ 0 := by
  intro h
  apply hv
  apply (normalRealFrame_bijective L hL).injective
  simpa only [map_zero] using h

#check (ℝ → (ℂ →L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)

def normalRealFrameInterpolation (t : ℝ) (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (1 - t) • L + t • normalRealComplexMultiply (L 1)

#check (∀ (L : ℂ →L[ℝ] ℂ), normalRealFrameInterpolation 0 L = L)

theorem normalRealFrameInterpolation_zero (L : ℂ →L[ℝ] ℂ) :
    normalRealFrameInterpolation 0 L = L := by
  apply ContinuousLinearMap.ext
  intro v
  change (1 - (0 : ℝ)) • L v + (0 : ℝ) • (L 1 * v) = L v
  rw [sub_zero, one_smul, zero_smul ℝ, add_zero]

#check (∀ (L : ℂ →L[ℝ] ℂ), normalRealFrameInterpolation 1 L = normalRealComplexMultiply (L 1))

theorem normalRealFrameInterpolation_one (L : ℂ →L[ℝ] ℂ) :
    normalRealFrameInterpolation 1 L = normalRealComplexMultiply (L 1) := by
  apply ContinuousLinearMap.ext
  intro v
  change (1 - (1 : ℝ)) • L v + (1 : ℝ) • (L 1 * v) = L 1 * v
  rw [sub_self, zero_smul ℝ, one_smul, zero_add]

#check (∀ (t : ℝ) (L : ℂ →L[ℝ] ℂ),
  LinearMap.det (normalRealFrameInterpolation t L).toLinearMap =
    (1 - t) * LinearMap.det L.toLinearMap + t * Complex.normSq (L 1))

theorem normalRealFrameInterpolation_det (t : ℝ) (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det (normalRealFrameInterpolation t L).toLinearMap =
      (1 - t) * LinearMap.det L.toLinearMap + t * Complex.normSq (L 1) := by
  rw [normalRealFrame_det_columns, normalRealFrame_det_columns]
  simp only [normalRealFrameInterpolation, add_apply, smul_apply,
    normalRealComplexMultiply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    mul_one, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_sub, add_zero, Complex.normSq_apply, smul_eq_mul]
  ring

#check (∀ (t : I) (L : ℂ →L[ℝ] ℂ), 0 < LinearMap.det L.toLinearMap →
  0 < LinearMap.det (normalRealFrameInterpolation t L).toLinearMap)

theorem normalRealFrameInterpolation_det_positive (t : I) (L : ℂ →L[ℝ] ℂ)
    (hL : 0 < LinearMap.det L.toLinearMap) :
    0 < LinearMap.det (normalRealFrameInterpolation t L).toLinearMap := by
  rw [normalRealFrameInterpolation_det]
  have hn : 0 < Complex.normSq (L 1) :=
    Complex.normSq_pos.mpr (normalRealFrame_apply_ne_zero L hL 1 one_ne_zero)
  by_cases ht : (t : ℝ) < 1
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hL) (mul_nonneg t.2.1 hn.le)
  · have ht' : (t : ℝ) = 1 := le_antisymm t.2.2 (le_of_not_gt ht)
    simpa only [ht', sub_self, zero_mul, one_mul, zero_add] using hn

section Families
variable {X : Type*} [TopologicalSpace X]

#check (C(X, ℂ →L[ℝ] ℂ) → C(X, ℂ))

def normalRealFrameFirstColumn (L : C(X, ℂ →L[ℝ] ℂ)) : C(X, ℂ) :=
  ⟨fun x => L x 1, L.continuous.clm_apply continuous_const⟩

#check (∀ (L : C(X, ℂ →L[ℝ] ℂ)),
  (∀ x, 0 < LinearMap.det (L x).toLinearMap) → C(X, Circle))

def normalRealFramePhase (L : C(X, ℂ →L[ℝ] ℂ))
    (hL : ∀ x, 0 < LinearMap.det (L x).toLinearMap) : C(X, Circle) :=
  normalNonzeroPhaseMap (normalRealFrameFirstColumn L)
    (fun x => normalRealFrame_apply_ne_zero (L x) (hL x) 1 one_ne_zero)

#check (C(X, ℂ →L[ℝ] ℂ) → C(X, ℂ) → C(X, ℂ))

def normalRealFrameAction (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ)) : C(X, ℂ) :=
  ⟨fun x => L x (v x), L.continuous.clm_apply v.continuous⟩

#check (∀ (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ)),
  (∀ x, 0 < LinearMap.det (L x).toLinearMap) → (∀ x, v x ≠ 0) → C(X, Circle))

def normalRealFrameActionPhase (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ))
    (hL : ∀ x, 0 < LinearMap.det (L x).toLinearMap) (hv : ∀ x, v x ≠ 0) : C(X, Circle) :=
  normalNonzeroPhaseMap (normalRealFrameAction L v)
    (fun x => normalRealFrame_apply_ne_zero (L x) (hL x) (v x) (hv x))

#check (C(X, ℂ →L[ℝ] ℂ) → C(X, ℂ) → C(I × X, ℂ))

def normalRealFrameInterpolationAction (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ)) : C(I × X, ℂ) where
  toFun x := normalRealFrameInterpolation x.1 (L x.2) (v x.2)
  continuous_toFun := by
    change Continuous (fun x : I × X =>
      (1 - (x.1 : ℝ)) • (L x.2 (v x.2)) + (x.1 : ℝ) • (L x.2 1 * v x.2))
    exact ((continuous_const.sub continuous_fst.subtype_val).smul
      ((L.continuous.comp continuous_snd).clm_apply (v.continuous.comp continuous_snd))).add
        (continuous_fst.subtype_val.smul
          (((L.continuous.comp continuous_snd).clm_apply continuous_const).mul
            (v.continuous.comp continuous_snd)))

#check (∀ (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ)),
  (∀ x, 0 < LinearMap.det (L x).toLinearMap) → (∀ x, v x ≠ 0) →
  ∀ x : I × X, normalRealFrameInterpolationAction L v x ≠ 0)

theorem normalRealFrameInterpolationAction_ne_zero (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ))
    (hL : ∀ x, 0 < LinearMap.det (L x).toLinearMap) (hv : ∀ x, v x ≠ 0) (x : I × X) :
    normalRealFrameInterpolationAction L v x ≠ 0 :=
  normalRealFrame_apply_ne_zero (normalRealFrameInterpolation x.1 (L x.2))
    (normalRealFrameInterpolation_det_positive x.1 (L x.2) (hL x.2)) (v x.2) (hv x.2)

#check (∀ (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ))
  (hL : ∀ x, 0 < LinearMap.det (L x).toLinearMap) (hv : ∀ x, v x ≠ 0),
  ContinuousMap.Homotopy (normalRealFrameActionPhase L v hL hv)
    (normalRealFramePhase L hL * normalNonzeroPhaseMap v hv))

def normalRealFrameActionPhaseHomotopy (L : C(X, ℂ →L[ℝ] ℂ)) (v : C(X, ℂ))
    (hL : ∀ x, 0 < LinearMap.det (L x).toLinearMap) (hv : ∀ x, v x ≠ 0) :
    ContinuousMap.Homotopy (normalRealFrameActionPhase L v hL hv)
      (normalRealFramePhase L hL * normalNonzeroPhaseMap v hv) where
  toFun := normalNonzeroPhaseMap (normalRealFrameInterpolationAction L v)
    (normalRealFrameInterpolationAction_ne_zero L v hL hv)
  continuous_toFun := (normalNonzeroPhaseMap (normalRealFrameInterpolationAction L v)
    (normalRealFrameInterpolationAction_ne_zero L v hL hv)).continuous
  map_zero_left x := by
    apply Circle.ext
    change ‖normalRealFrameInterpolation 0 (L x) (v x)‖⁻¹ •
      normalRealFrameInterpolation 0 (L x) (v x) = ‖L x (v x)‖⁻¹ • L x (v x)
    rw [normalRealFrameInterpolation_zero]
  map_one_left x := by
    change normalNonzeroComplexPhase (normalRealFrameInterpolation 1 (L x) (v x))
        (normalRealFrameInterpolationAction_ne_zero L v hL hv (1, x)) =
      normalNonzeroComplexPhase (L x 1)
        (normalRealFrame_apply_ne_zero (L x) (hL x) 1 one_ne_zero) *
      normalNonzeroComplexPhase (v x) (hv x)
    simpa only [normalRealFrameInterpolation_one, normalRealComplexMultiply,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] using
      normalNonzeroComplexPhase_mul (L x 1) (v x)
        (normalRealFrame_apply_ne_zero (L x) (hL x) 1 one_ne_zero) (hv x)

end Families

#check (∀ (L : C(Circle, ℂ →L[ℝ] ℂ)) (v : C(Circle, ℂ))
  (hL : ∀ z, 0 < LinearMap.det (L z).toLinearMap) (hv : ∀ z, v z ≠ 0),
  circleTraceWinding (normalRealFrameActionPhase L v hL hv) =
    circleTraceWinding (normalRealFramePhase L hL) + circleTraceWinding (normalNonzeroPhaseMap v hv))

theorem normalRealFrameAction_degree (L : C(Circle, ℂ →L[ℝ] ℂ)) (v : C(Circle, ℂ))
    (hL : ∀ z, 0 < LinearMap.det (L z).toLinearMap) (hv : ∀ z, v z ≠ 0) :
    circleTraceWinding (normalRealFrameActionPhase L v hL hv) =
      circleTraceWinding (normalRealFramePhase L hL) + circleTraceWinding (normalNonzeroPhaseMap v hv) := by
  rw [circleTraceWinding_homotopy (normalRealFrameActionPhaseHomotopy L v hL hv), circleTraceWinding_mul]

#check (∀ (F : C(ClutchingClosedDisk, ℂ →L[ℝ] ℂ))
  (hF : ∀ x, 0 < LinearMap.det (F x).toLinearMap),
  circleTraceWinding (normalRealFramePhase (F.comp clutchingDiskBoundary)
    (fun z => hF (clutchingDiskBoundary z))) = 0)

theorem normalRealFramePhase_degree_disk (F : C(ClutchingClosedDisk, ℂ →L[ℝ] ℂ))
    (hF : ∀ x, 0 < LinearMap.det (F x).toLinearMap) :
    circleTraceWinding (normalRealFramePhase (F.comp clutchingDiskBoundary)
      (fun z => hF (clutchingDiskBoundary z))) = 0 :=
  clutchingDiskTrace_degree_zero (normalRealFramePhase F hF)

#check (∀ (F : C(ClutchingClosedDisk, ℂ →L[ℝ] ℂ)) (v : C(Circle, ℂ))
  (hF : ∀ x, 0 < LinearMap.det (F x).toLinearMap) (hv : ∀ z, v z ≠ 0),
  circleTraceWinding (normalRealFrameActionPhase (F.comp clutchingDiskBoundary) v
    (fun z => hF (clutchingDiskBoundary z)) hv) = circleTraceWinding (normalNonzeroPhaseMap v hv))

theorem normalRealFrameAction_degree_disk (F : C(ClutchingClosedDisk, ℂ →L[ℝ] ℂ)) (v : C(Circle, ℂ))
    (hF : ∀ x, 0 < LinearMap.det (F x).toLinearMap) (hv : ∀ z, v z ≠ 0) :
    circleTraceWinding (normalRealFrameActionPhase (F.comp clutchingDiskBoundary) v
      (fun z => hF (clutchingDiskBoundary z)) hv) = circleTraceWinding (normalNonzeroPhaseMap v hv) := by
  rw [normalRealFrameAction_degree, normalRealFramePhase_degree_disk, zero_add]

end KnotHolonomy.Dots.Development.ImmersedCobordism
