import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalQuarterTurn
import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-!
SOURCE ONLY: this assigned draft has not run through Lean or a printer.
The one actual M332 existential is consumed once; SAME oN/J, positive tangent-chart
and positive ON-basis characterizations, continuity and every pointwise law are
retained. The actual complex norm-one group Circle acts on M333's literal normal
and unit-normal total spaces by re(z)*v+im(z)*Jp(v), preserving the actual base.

No J, action, frame or unit-fibre trivialization is a public input. A unit vector
v and its actual Jv form a pointwise ON basis of that fibre, proving free and
transitive action without selecting a global normal frame. No complex coordinate
c appears here. SAME arbitraryc/w/P physical-meridian sign and any specialization
require their own actual orientation/packet transport proof. No global frame,
coherent polar germ, tube, W, Gauss/core or 03.06 conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function Module InnerProductSpace
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting

/-!
M340 private foundational rotation algebra.  SOURCE ONLY, unregistered and
never elaborated or run through Lean/printers.  The actual consumer must supply
its SAME M332 normal plane and SAME M332 J; none of the private ordinary
hypotheses below is a new original-theorem provider premise.
-/


namespace M340RotationAlgebraDraft

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The actual norm-one complex Circle acts by the real and imaginary
coefficients of the SAME supplied J. -/
private def rho (J : E4 →L[ℝ] E4) (z : Circle) (v : E4) : E4 :=
  (z : ℂ).re • v + (z : ℂ).im • J v

private theorem J_mem_of_range (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hRange : LinearMap.range J.toLinearMap = N) (v : E4) : J v ∈ N := by
  rw [← hRange]
  exact LinearMap.mem_range_self J.toLinearMap v

private theorem square_on_normal (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hSquare : J.comp J = -N.starProjection) (v : E4) (hv : v ∈ N) :
    J (J v) = -v := by
  have h := congrArg (fun F : E4 →L[ℝ] E4 => F v) hSquare
  change J (J v) = -(N.starProjection v) at h
  rw [N.starProjection_eq_self_iff.mpr hv] at h
  exact h

private theorem inner_self_J_zero (J : E4 →L[ℝ] E4)
    (hSkew : ∀ v w : E4, inner ℝ (J v) w = -inner ℝ v (J w)) (v : E4) :
    inner ℝ v (J v) = 0 := by
  have h := hSkew v v
  have hcomm := real_inner_comm v (J v)
  linarith

/-- Norm-on-N is derived from actual square and skew identities; it is not
assumed as a desired rotation-isometry provider. -/
private theorem J_norm_on_normal (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hSquare : J.comp J = -N.starProjection)
    (hSkew : ∀ v w : E4, inner ℝ (J v) w = -inner ℝ v (J w))
    (v : E4) (hv : v ∈ N) : ‖J v‖ = ‖v‖ := by
  have h := hSkew v (J v)
  rw [square_on_normal N J hSquare v hv, inner_neg_right, neg_neg] at h
  simp only [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg (J v)) (norm_nonneg v)).mp h

private theorem rho_mem (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hRange : LinearMap.range J.toLinearMap = N)
    (z : Circle) (v : E4) (hv : v ∈ N) : rho J z v ∈ N :=
  N.add_mem (N.smul_mem (z : ℂ).re hv)
    (N.smul_mem (z : ℂ).im (J_mem_of_range N J hRange v))

private theorem rho_norm (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hSquare : J.comp J = -N.starProjection)
    (hSkew : ∀ v w : E4, inner ℝ (J v) w = -inner ℝ v (J w))
    (z : Circle) (v : E4) (hv : v ∈ N) : ‖rho J z v‖ = ‖v‖ := by
  have hunit : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
  have horth := inner_self_J_zero J hSkew v
  have hJnorm := J_norm_on_normal N J hSquare hSkew v hv
  have hnormsq : ‖rho J z v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [rho, norm_add_sq_real]
    simp only [real_inner_smul_left, real_inner_smul_right, horth,
      mul_zero, zero_mul, add_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hJnorm]
    calc
      (z : ℂ).re ^ 2 * ‖v‖ ^ 2 + (z : ℂ).im ^ 2 * ‖v‖ ^ 2 =
          ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * ‖v‖ ^ 2 := by ring
      _ = ‖v‖ ^ 2 := by rw [hunit, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg (rho J z v)) (norm_nonneg v)).mp hnormsq

private theorem rho_one (J : E4 →L[ℝ] E4) (v : E4) : rho J 1 v = v := by
  simp [rho]

private theorem rho_zero (J : E4 →L[ℝ] E4) (z : Circle) : rho J z 0 = 0 := by
  simp [rho]

/-- This is multiplication in the actual complex unit-circle group, in the
requested left-action order.  It is only asserted on the SAME normal plane. -/
private theorem rho_mul (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hSquare : J.comp J = -N.starProjection)
    (z w : Circle) (v : E4) (hv : v ∈ N) :
    rho J (z * w) v = rho J z (rho J w v) := by
  simp only [rho, Circle.coe_mul, Complex.mul_re, Complex.mul_im, map_add, map_smul]
  rw [square_on_normal N J hSquare v hv]
  simp only [sub_smul, add_smul, smul_add, smul_smul, smul_neg]
  abel

private theorem rho_inv_rho (N : Submodule ℝ E4) (J : E4 →L[ℝ] E4)
    (hSquare : J.comp J = -N.starProjection)
    (z : Circle) (v : E4) (hv : v ∈ N) :
    rho J z⁻¹ (rho J z v) = v := by
  rw [← rho_mul N J hSquare z⁻¹ z v hv, inv_mul_cancel, rho_one]

/-- Generic pullback form of joint continuity.  The actual consumer supplies
continuous base, Circle and vector coordinates from its actual total space. -/
private theorem continuous_rho_family {X : Type*} [TopologicalSpace X]
    (J : X → E4 →L[ℝ] E4) (z : X → Circle) (v : X → E4)
    (hJ : Continuous J) (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun x => rho (J x) (z x) (v x)) := by
  have hzC : Continuous (fun x => (z x : ℂ)) := continuous_subtype_val.comp hz
  exact ((Complex.continuous_re.comp hzC).smul hv).add
    ((Complex.continuous_im.comp hzC).smul (hJ.clm_apply hv))

private theorem continuous_rho_joint {X : Type*} [TopologicalSpace X]
    (J : X → E4 →L[ℝ] E4) (hJ : Continuous J) :
    Continuous (fun x : X × Circle × E4 => rho (J x.1) x.2.1 x.2.2) :=
  continuous_rho_family (fun x : X × Circle × E4 => J x.1)
    (fun x => x.2.1) (fun x => x.2.2)
    (hJ.comp continuous_fst) (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)

end M340RotationAlgebraDraft

/-!
M340 private pointwise fibre algebra, SOURCE-ONLY static draft.
No native/printer execution or kernel credit. The main original-data consumer
must supply the actual M332 operator laws; none is a desired-frame provider.
-/


open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Task0304NormalCircleFiberDraft


variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (N : Submodule ℝ E) [Fact (finrank ℝ N = 2)]
variable (J : E →L[ℝ] E)

-- This instance is derived from the rank-two Fact, never an added premise.
attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private theorem quarterTurn_unit_pair
    (hJrange : J.range = N)
    (hJskew : ∀ x y : E, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hJnorm : ∀ x ∈ N, ‖J x‖ = ‖x‖)
    (v : E) (hv : v ∈ N) (hvnorm : ‖v‖ = 1) :
    J v ∈ N ∧ ‖J v‖ = 1 ∧ ⟪v, J v⟫ = 0 := by
  have hmem : J v ∈ N := by
    rw [← hJrange]
    exact ⟨v, rfl⟩
  have hnorm : ‖J v‖ = 1 := (hJnorm v hv).trans hvnorm
  have horth : ⟪v, J v⟫ = 0 := by
    have hs := hJskew v v
    have hc := real_inner_comm (J v) v
    linarith
  exact ⟨hmem, hnorm, horth⟩

private theorem quarterTurn_pair_basis
    (hJrange : J.range = N)
    (hJskew : ∀ x y : E, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hJnorm : ∀ x ∈ N, ‖J x‖ = ‖x‖)
    (v : E) (hv : v ∈ N) (hvnorm : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ N,
      (b 0 : E) = v ∧ (b 1 : E) = J v := by
  obtain ⟨hjmem, hjnorm, horth⟩ :=
    quarterTurn_unit_pair N J hJrange hJskew hJnorm v hv hvnorm
  let vn : N := ⟨v, hv⟩
  let jvn : N := ⟨J v, hjmem⟩
  let f : Fin 2 → N := ![vn, jvn]
  have h00 : ⟪vn, vn⟫ = 1 := by
    change ⟪v, v⟫ = 1
    rw [real_inner_self_eq_norm_sq, hvnorm]
    norm_num
  have h11 : ⟪jvn, jvn⟫ = 1 := by
    change ⟪J v, J v⟫ = 1
    rw [real_inner_self_eq_norm_sq, hjnorm]
    norm_num
  have h01 : ⟪vn, jvn⟫ = 0 := horth
  have h10 : ⟪jvn, vn⟫ = 0 := by
    rw [real_inner_comm]
    exact h01
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [f] using h00
    · simpa [f] using h01
    · simpa [f] using h10
    · simpa [f] using h11
  have hcard : Fintype.card (Fin 2) = finrank ℝ N := by
    simpa only [Fintype.card_fin] using (Fact.out : finrank ℝ N = 2).symm
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  let b : OrthonormalBasis (Fin 2) ℝ N := OrthonormalBasis.mk hon hsp
  have hb : (b : Fin 2 → N) = f := OrthonormalBasis.coe_mk hon hsp
  refine ⟨b, ?_, ?_⟩
  · exact congrArg (fun z : N => (z : E)) (congrFun hb 0)
  · exact congrArg (fun z : N => (z : E)) (congrFun hb 1)

private theorem circleOrbit_injective
    (hJrange : J.range = N)
    (hJskew : ∀ x y : E, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hJnorm : ∀ x ∈ N, ‖J x‖ = ‖x‖)
    (v : E) (hv : v ∈ N) (hvnorm : ‖v‖ = 1) :
    Function.Injective (fun z : Circle =>
      (z : ℂ).re • v + (z : ℂ).im • J v) := by
  obtain ⟨_hjmem, hjnorm, horth⟩ :=
    quarterTurn_unit_pair N J hJrange hJskew hJnorm v hv hvnorm
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hvnorm]
    norm_num
  have hjj : ⟪J v, J v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hjnorm]
    norm_num
  have hjv : ⟪J v, v⟫ = 0 := by
    rw [real_inner_comm]
    exact horth
  intro z t hzt
  apply Circle.ext
  apply Complex.ext
  · have h := congrArg (fun x : E => ⟪v, x⟫) hzt
    simpa only [inner_add_right, inner_smul_right, hvv, horth,
      mul_one, mul_zero, add_zero] using h
  · have h := congrArg (fun x : E => ⟪J v, x⟫) hzt
    simpa only [inner_add_right, inner_smul_right, hjv, hjj,
      mul_one, mul_zero, zero_add] using h

private theorem circle_fiber_existsUnique
    (hJrange : J.range = N)
    (hJskew : ∀ x y : E, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hJnorm : ∀ x ∈ N, ‖J x‖ = ‖x‖)
    (v w : E) (hv : v ∈ N) (hw : w ∈ N)
    (hvnorm : ‖v‖ = 1) (hwnorm : ‖w‖ = 1) :
    ∃! z : Circle,
      w = (z : ℂ).re • v + (z : ℂ).im • J v := by
  obtain ⟨b, hb0, hb1⟩ :=
    quarterTurn_pair_basis N J hJrange hJskew hJnorm v hv hvnorm
  let wn : N := ⟨w, hw⟩
  let A : ℝ := ⟪v, w⟫
  let B : ℝ := ⟪J v, w⟫
  have hexpand : w = A • v + B • J v := by
    have h := congrArg (fun x : N => (x : E)) (b.sum_repr' wn)
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_inner, hb0, hb1] using h.symm
  have hcoeff : A ^ 2 + B ^ 2 = 1 := by
    have h := b.sum_inner_mul_inner wn wn
    simp only [Fin.sum_univ_two] at h
    change ⟪w, (b 0 : E)⟫ * ⟪(b 0 : E), w⟫ +
      ⟪w, (b 1 : E)⟫ * ⟪(b 1 : E), w⟫ = ⟪w, w⟫ at h
    rw [hb0, hb1, real_inner_self_eq_norm_sq, hwnorm] at h
    rw [real_inner_comm v w, real_inner_comm (J v) w] at h
    dsimp [A, B]
    simpa only [pow_two, mul_one] using h
  let c : ℂ := ⟨A, B⟩
  have hc2 : ‖c‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change A * A + B * B = 1
    nlinarith [hcoeff]
  have hc : ‖c‖ = 1 := by
    nlinarith [norm_nonneg c]
  let z : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  refine ⟨z, ?_, ?_⟩
  · exact hexpand
  · intro t ht
    apply circleOrbit_injective N J hJrange hJskew hJnorm v hv hvnorm
    exact ht.symm.trans hexpand

end Task0304NormalCircleFiberDraft

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalCircleAction

open Task0304ActualPacketNormalPlanes Task0304ActualNormalQuarterTurn
open Task0304ActualNormalTotalSpace
open M340RotationAlgebraDraft
  (rho rho_mem rho_norm rho_one rho_mul continuous_rho_family)
open Task0304NormalCircleFiberDraft (circle_fiber_existsUnique)

private def normalCircleAction
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p) :
    C(Circle × normalTotalSpace X i, normalTotalSpace X i) where
  toFun x := ⟨(x.2.val.1, rho (J x.2.val.1) x.1 x.2.val.2),
    rho_mem (normalPlane X i x.2.val.1) (J x.2.val.1) (hRange x.2.val.1)
      x.1 x.2.val.2 x.2.property⟩
  continuous_toFun := by
    have hp : Continuous (fun x : Circle × normalTotalSpace X i => x.2.val.1) :=
      (continuous_subtype_val.comp continuous_snd).fst
    have hv : Continuous (fun x : Circle × normalTotalSpace X i => x.2.val.2) :=
      (continuous_subtype_val.comp continuous_snd).snd
    exact (hp.prodMk (continuous_rho_family
      (fun x : Circle × normalTotalSpace X i => J x.2.val.1)
      (fun x => x.1) (fun x => x.2.val.2) (hJ.comp hp) continuous_fst hv)).subtype_mk (fun x =>
        rho_mem (normalPlane X i x.2.val.1) (J x.2.val.1) (hRange x.2.val.1)
          x.1 x.2.val.2 x.2.property)

private def unitNormalCircleAction
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (hSkew : ∀ (p : X) (v w : SphereChart.E4), ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ) :
    C(Circle × unitNormalTotalSpace X i, unitNormalTotalSpace X i) where
  toFun x := ⟨(x.2.val.1, rho (J x.2.val.1) x.1 x.2.val.2),
    rho_mem (normalPlane X i x.2.val.1) (J x.2.val.1) (hRange x.2.val.1)
      x.1 x.2.val.2 x.2.property.1,
    (rho_norm (normalPlane X i x.2.val.1) (J x.2.val.1) (hSquare x.2.val.1)
      (hSkew x.2.val.1) x.1 x.2.val.2 x.2.property.1).trans x.2.property.2⟩
  continuous_toFun := by
    have hp : Continuous (fun x : Circle × unitNormalTotalSpace X i => x.2.val.1) :=
      (continuous_subtype_val.comp continuous_snd).fst
    have hv : Continuous (fun x : Circle × unitNormalTotalSpace X i => x.2.val.2) :=
      (continuous_subtype_val.comp continuous_snd).snd
    exact (hp.prodMk (continuous_rho_family
      (fun x : Circle × unitNormalTotalSpace X i => J x.2.val.1)
      (fun x => x.1) (fun x => x.2.val.2) (hJ.comp hp) continuous_fst hv)).subtype_mk (fun x =>
        ⟨rho_mem (normalPlane X i x.2.val.1) (J x.2.val.1) (hRange x.2.val.1)
            x.1 x.2.val.2 x.2.property.1,
          (rho_norm (normalPlane X i x.2.val.1) (J x.2.val.1) (hSquare x.2.val.1)
            (hSkew x.2.val.1) x.1 x.2.val.2 x.2.property.1).trans x.2.property.2⟩)

private theorem actionMap_bijective {Y : Type u} (R : Circle → Y → Y)
    (hone : ∀ y, R 1 y = y)
    (hmul : ∀ z w y, R (z*w) y = R z (R w y)) (z : Circle) : Bijective (R z) := by
  have hleft : Function.LeftInverse (R z⁻¹) (R z) := by
    intro y
    calc
      R z⁻¹ (R z y) = R (z⁻¹*z) y := (hmul z⁻¹ z y).symm
      _ = y := by simpa only [inv_mul_cancel] using hone y
  have hright : Function.RightInverse (R z⁻¹) (R z) := by
    intro y
    calc
      R z (R z⁻¹ y) = R (z*z⁻¹) y := (hmul z z⁻¹ y).symm
      _ = y := by simpa only [mul_inv_cancel] using hone y
  exact ⟨hleft.injective, hright.surjective⟩

private theorem normalCircleAction_one
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (v : normalTotalSpace X i) : normalCircleAction X i J hJ hRange (1,v) = v := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact rho_one (J v.val.1) v.val.2

private theorem normalCircleAction_mul
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (z w : Circle) (v : normalTotalSpace X i) :
    normalCircleAction X i J hJ hRange (z*w,v) =
      normalCircleAction X i J hJ hRange
        (z,normalCircleAction X i J hJ hRange (w,v)) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact rho_mul (normalPlane X i v.val.1) (J v.val.1) (hSquare v.val.1)
      z w v.val.2 v.property

private theorem unitNormalCircleAction_one
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (hSkew : ∀ (p : X) (v w : SphereChart.E4), ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (v : unitNormalTotalSpace X i) :
    unitNormalCircleAction X i J hJ hRange hSquare hSkew (1,v) = v := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact rho_one (J v.val.1) v.val.2

private theorem unitNormalCircleAction_mul
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (hSkew : ∀ (p : X) (v w : SphereChart.E4), ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (z w : Circle) (v : unitNormalTotalSpace X i) :
    unitNormalCircleAction X i J hJ hRange hSquare hSkew (z*w,v) =
      unitNormalCircleAction X i J hJ hRange hSquare hSkew
        (z,unitNormalCircleAction X i J hJ hRange hSquare hSkew (w,v)) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact rho_mul (normalPlane X i v.val.1) (J v.val.1) (hSquare v.val.1)
      z w v.val.2 v.property.1

private theorem unitNormalCircleAction_fiber
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (hSkew : ∀ (p : X) (v w : SphereChart.E4), ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (hNorm : ∀ (p : X) (v : SphereChart.E4), v ∈ normalPlane X i p → ‖J p v‖ = ‖v‖)
    (v w : unitNormalTotalSpace X i)
    (hbase : unitNormalProjection X i v = unitNormalProjection X i w) :
    ∃! z : Circle, unitNormalCircleAction X i J hJ hRange hSquare hSkew (z,v) = w := by
  letI : Fact (Module.finrank ℝ (normalPlane X i v.val.1) = 2) :=
    ⟨normalPlane_finrank X i v.val.1 (hiImm v.val.1)⟩
  have hbase' : v.val.1 = w.val.1 := hbase
  have hw : w.val.2 ∈ normalPlane X i v.val.1 := by
    rw [hbase']
    exact w.property.1
  obtain ⟨z, hz, huniq⟩ := circle_fiber_existsUnique
    (normalPlane X i v.val.1) (J v.val.1) (hRange v.val.1) (hSkew v.val.1)
    (hNorm v.val.1) v.val.2 w.val.2 v.property.1 hw v.property.2 w.property.2
  refine ⟨z, ?_, ?_⟩
  · apply Subtype.ext
    exact Prod.ext hbase' hz.symm
  · intro t ht
    exact huniq t (congrArg
      (fun y : unitNormalTotalSpace X i => y.val.2) ht).symm

private theorem unitNormalCircleAction_free
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJ : Continuous J) (hRange : ∀ p : X, (J p).range = normalPlane X i p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (hSkew : ∀ (p : X) (v w : SphereChart.E4), ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ)
    (hNorm : ∀ (p : X) (v : SphereChart.E4), v ∈ normalPlane X i p → ‖J p v‖ = ‖v‖)
    (z : Circle) (v : unitNormalTotalSpace X i) :
    unitNormalCircleAction X i J hJ hRange hSquare hSkew (z,v) = v ↔ z = 1 := by
  obtain ⟨t, _ht, huniq⟩ := unitNormalCircleAction_fiber X i hiImm J hJ hRange
    hSquare hSkew hNorm v v rfl
  constructor
  · intro hz
    exact (huniq z hz).trans
      (huniq 1 (unitNormalCircleAction_one X i J hJ hRange hSquare hSkew v)).symm
  · rintro rfl
    exact unitNormalCircleAction_one X i J hJ hRange hSquare hSkew v

/-- The SAME positive normal quarter-turn gives actual jointly continuous
Circle actions on literal normal and unit-normal total spaces. -/
theorem actual_intrinsic_normal_circle_actions :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hCover : ∀ p : X, ∃ d ∈ C, p ∈ d.source)
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hPositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap),
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph X Plane → X →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace X i, normalTotalSpace X i))
    (Ru : C(Circle × unitNormalTotalSpace X i, unitNormalTotalSpace X i)),
  Continuous J ∧
  (∀ (p : X) (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)),
    b.toBasis.orientation = oN p →
      J p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : X, (J p).comp (J p) = -(normalProjector X i p) ∧
    (J p).range = normalPlane X i p ∧
    (∀ v ∈ tangentPlane X i p, J p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane X i p, ‖J p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace X i),
    normalProjection X i (R (z,v)) = normalProjection X i v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • J v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace X i, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace X i), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace X i => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace X i),
    unitNormalProjection X i (Ru (z,v)) = unitNormalProjection X i v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • J v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace X i, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace X i), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace X i => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace X i),
    unitNormalProjection X i v = unitNormalProjection X i w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace X i), Ru (z,v) = v ↔ z = 1) := by
  intro X _ _ _ i hiSmooth hiImm e C hCover hMax hPositive
  dsimp only
  obtain ⟨oN, J, hJ, hOrientation, hPositiveBasis, hLaws⟩ :=
    actual_normal_orientation_and_quarter_turn X i hiSmooth hiImm e C hCover hMax hPositive
  have hRange : ∀ p : X, (J p).range = normalPlane X i p := fun p => (hLaws p).2.1
  have hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p) :=
    fun p => (hLaws p).1
  have hSkew : ∀ (p : X) (v w : SphereChart.E4),
      ⟪J p v,w⟫_ℝ = -⟪v,J p w⟫_ℝ := fun p => (hLaws p).2.2.2.1
  have hNorm : ∀ (p : X) (v : SphereChart.E4), v ∈ normalPlane X i p → ‖J p v‖ = ‖v‖ :=
    fun p => (hLaws p).2.2.2.2
  let R := normalCircleAction X i J hJ hRange
  let Ru := unitNormalCircleAction X i J hJ hRange hSquare hSkew
  refine ⟨oN, J, R, Ru, hJ, hOrientation, hPositiveBasis, hLaws,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z v
    refine ⟨rfl, rfl, ?_⟩
    exact rho_norm (normalPlane X i v.val.1) (J v.val.1) (hSquare v.val.1)
      (hSkew v.val.1) z v.val.2 v.property
  · exact normalCircleAction_one X i J hJ hRange
  · exact normalCircleAction_mul X i J hJ hRange hSquare
  · intro z
    exact actionMap_bijective (fun z v => R (z,v))
      (normalCircleAction_one X i J hJ hRange)
      (normalCircleAction_mul X i J hJ hRange hSquare) z
  · intro z v
    exact ⟨rfl, rfl, rfl⟩
  · exact unitNormalCircleAction_one X i J hJ hRange hSquare hSkew
  · exact unitNormalCircleAction_mul X i J hJ hRange hSquare hSkew
  · intro z
    exact actionMap_bijective (fun z v => Ru (z,v))
      (unitNormalCircleAction_one X i J hJ hRange hSquare hSkew)
      (unitNormalCircleAction_mul X i J hJ hRange hSquare hSkew) z
  · exact unitNormalCircleAction_fiber X i hiImm J hJ hRange hSquare hSkew hNorm
  · exact unitNormalCircleAction_free X i hiImm J hJ hRange hSquare hSkew hNorm

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalCircleAction
