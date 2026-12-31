import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. M319 is a future parent at its pinned R1 API.

At one fixed p choose an actual orthonormal basis of SAME normalPlane p.
Project only those two fixed ambient vectors at nearby q. The positive actual
Gram determinant is open, and explicit Gram-Schmidt normalization supplies a
continuous operator field of genuine linear isometries onto SAME normalPlane q.

There is no supplied local frame/continuous normal family/normal bundle input.
Only actual M319 normalProjector_continuous is consumed, using SAME i and SAME
chosen charted/manifold structure. No continuity of chart-varying mfderiv is
assumed independently. This result is local; no global frame, orientation,
coherent action, tubular model, polar germ, W or Gauss is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames

open Task0304ActualPacketNormalPlanes

private def gramDet (u v : SphereChart.E4) : ℝ :=
  ⟪u,u⟫_ℝ * ⟪v,v⟫_ℝ - ⟪u,v⟫_ℝ ^ 2

private def gramResidual (u v : SphereChart.E4) : SphereChart.E4 :=
  v - (⟪u,v⟫_ℝ / ⟪u,u⟫_ℝ) • u

private def unitVector (v : SphereChart.E4) : SphereChart.E4 := ‖v‖⁻¹ • v

private theorem gram_pos_left_ne_zero (u v : SphereChart.E4)
    (h : 0 < gramDet u v) : u ≠ 0 := by
  intro hu
  have hz : gramDet u v = 0 := by simp [gramDet, hu]
  exact (ne_of_gt h) hz

private theorem gram_pos_residual_ne_zero (u v : SphereChart.E4)
    (h : 0 < gramDet u v) : gramResidual u v ≠ 0 := by
  intro hr
  let c : ℝ := ⟪u,v⟫_ℝ / ⟪u,u⟫_ℝ
  have hv : v = c • u := sub_eq_zero.mp hr
  have hz : gramDet u v = 0 := by
    rw [hv]
    simp only [gramDet, real_inner_smul_left, real_inner_smul_right]
    ring
  exact (ne_of_gt h) hz

private theorem gramResidual_inner (u v : SphereChart.E4) (hu : u ≠ 0) :
    ⟪u,gramResidual u v⟫_ℝ = 0 := by
  have hden : ⟪u,u⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hu
  dsimp only [gramResidual]
  rw [inner_sub_right, real_inner_smul_right]
  field_simp [hden] <;> ring

private theorem unitVector_norm (v : SphereChart.E4) (hv : v ≠ 0) :
    ‖unitVector v‖ = 1 := by
  rw [unitVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem unitVector_inner (u v : SphereChart.E4) (huv : ⟪u,v⟫_ℝ = 0) :
    ⟪unitVector u,unitVector v⟫_ℝ = 0 := by
  simp only [unitVector, real_inner_smul_left, real_inner_smul_right, huv, mul_zero]

private theorem continuous_gramResidual {Y : Type u} [TopologicalSpace Y]
    (u v : Y → SphereChart.E4) (hu : Continuous u) (hv : Continuous v)
    (hun : ∀ y, u y ≠ 0) : Continuous (fun y => gramResidual (u y) (v y)) := by
  have hc : Continuous (fun y => ⟪u y,v y⟫_ℝ / ⟪u y,u y⟫_ℝ) :=
    (hu.inner hv).div (hu.inner hu) (fun y => inner_self_ne_zero.mpr (hun y))
  exact hv.sub (hc.smul hu)

private theorem continuous_unitVector {Y : Type u} [TopologicalSpace Y]
    (v : Y → SphereChart.E4) (hv : Continuous v) (hvn : ∀ y, v y ≠ 0) :
    Continuous (fun y => unitVector (v y)) := by
  have hinv : Continuous (fun y => ‖v y‖⁻¹) := by
    have hdiv : Continuous (fun y : Y => (1 : ℝ) / ‖v y‖) :=
      (continuous_const : Continuous (fun _ : Y => (1 : ℝ))).div hv.norm
        (fun y => norm_ne_zero_iff.mpr (hvn y))
    exact hdiv.congr (fun y => one_div ‖v y‖)
  exact hinv.smul hv

private def pairOperator (a b : SphereChart.E4) : Plane →L[ℝ] SphereChart.E4 :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight a +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight b

private theorem pairOperator_apply (a b : SphereChart.E4) (z : Plane) :
    pairOperator a b z = z 0 • a + z 1 • b := rfl

private theorem pairOperator_inner (a b : SphereChart.E4)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0) (z w : Plane) :
    ⟪pairOperator a b z,pairOperator a b w⟫_ℝ = ⟪z,w⟫_ℝ := by
  have haa : ⟪a,a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b,b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  simp only [pairOperator_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hba,
    mul_one, mul_zero, add_zero, zero_add]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    mul_comm, mul_left_comm, mul_assoc]

private def pairIsometry (a b : SphereChart.E4)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0) :
    Plane →ₗᵢ[ℝ] SphereChart.E4 :=
  (pairOperator a b).toLinearMap.isometryOfInner (pairOperator_inner a b ha hb hab)

private theorem pairIsometry_toContinuousLinearMap (a b : SphereChart.E4)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0) :
    (pairIsometry a b ha hb hab).toContinuousLinearMap = pairOperator a b := by
  ext z
  rfl

private theorem continuous_pairOperator {Y : Type u} [TopologicalSpace Y]
    (a b : Y → SphereChart.E4) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => pairOperator (a y) (b y)) := by
  have h0 : Continuous (fun y =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (a y)) :=
    (((ContinuousLinearMap.smulRightL ℝ Plane SphereChart.E4)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).continuous).comp ha
  have h1 : Continuous (fun y =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (b y)) :=
    (((ContinuousLinearMap.smulRightL ℝ Plane SphereChart.E4)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)).continuous).comp hb
  exact h0.add h1

private theorem pairIsometry_range (N : Submodule ℝ SphereChart.E4)
    (hN : Module.finrank ℝ N = 2) (a b : SphereChart.E4)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫_ℝ = 0)
    (haN : a ∈ N) (hbN : b ∈ N) :
    (pairIsometry a b ha hb hab).toLinearMap.range = N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨z,rfl⟩
    change z 0 • a + z 1 • b ∈ N
    exact N.add_mem (N.smul_mem _ haN) (N.smul_mem _ hbN)
  · calc
      Module.finrank ℝ (pairIsometry a b ha hb hab).toLinearMap.range =
          Module.finrank ℝ Plane :=
        LinearMap.finrank_range_of_inj (pairIsometry a b ha hb hab).injective
      _ = 2 := by simp [Plane]
      _ = Module.finrank ℝ N := hN.symm

/-- Every point has a genuine continuous LOCAL orthonormal normal 2-frame for
SAME i and SAME charted/manifold structure. The field A is a linear isometry
and is continuous as an operator-valued map; its actual range is SAME normalPlane.
No separation/metric/compactness or frame-provider hypothesis on X is added. -/
theorem actual_normal_local_orthonormal_frames
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ (a b : C(U, SphereChart.E4)) (A : U → Plane →ₗᵢ[ℝ] SphereChart.E4),
        Continuous (fun q => (A q).toContinuousLinearMap) ∧
        (∀ (q : U) (z : Plane), A q z = z 0 • a q + z 1 • b q) ∧
        (∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val) ∧
        (∀ q : U, ‖a q‖ = 1 ∧ ‖b q‖ = 1 ∧ ⟪a q,b q⟫_ℝ = 0 ∧
          a q ∈ normalPlane X i q.val ∧ b q ∈ normalPlane X i q.val) := by
  classical
  let Np := normalPlane X i p
  have hfin : Module.finrank ℝ Np = 2 := normalPlane_finrank X i p (hiImm p)
  let B : OrthonormalBasis (Fin 2) ℝ Np :=
    (stdOrthonormalBasis ℝ Np).reindex (finCongr hfin)
  let v0 : SphereChart.E4 := B 0
  let v1 : SphereChart.E4 := B 1
  have h00 : ⟪v0,v0⟫_ℝ = 1 := B.inner_eq_one 0
  have h11 : ⟪v1,v1⟫_ℝ = 1 := B.inner_eq_one 1
  have h01 : ⟪v0,v1⟫_ℝ = 0 := B.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hfix (j : Fin 2) : normalProjector X i p (B j : SphereChart.E4) = B j := by
    letI : CompleteSpace Np := FiniteDimensional.complete ℝ Np
    change Np.starProjection (B j : SphereChart.E4) = (B j : SphereChart.E4)
    exact (Np.starProjection_eq_self_iff).mpr (B j).property
  let u : X → SphereChart.E4 := fun q => normalProjector X i q v0
  let v : X → SphereChart.E4 := fun q => normalProjector X i q v1
  have hP := normalProjector_continuous X i hiSmooth hiImm
  have hu : Continuous u := hP.clm_apply continuous_const
  have hv : Continuous v := hP.clm_apply continuous_const
  have hup : u p = v0 := hfix 0
  have hvp : v p = v1 := hfix 1
  have hg : Continuous (fun q => gramDet (u q) (v q)) :=
    ((hu.inner hu).mul (hv.inner hv)).sub ((hu.inner hv).pow 2)
  let U : Set X := {q | 0 < gramDet (u q) (v q)}
  have hU : IsOpen U := isOpen_lt continuous_const hg
  have hp : p ∈ U := by
    change 0 < gramDet (u p) (v p)
    rw [hup,hvp]
    rw [gramDet,h00,h11,h01]
    norm_num
  have hun (q : U) : u q.val ≠ 0 := gram_pos_left_ne_zero _ _ q.property
  have hrn (q : U) : gramResidual (u q.val) (v q.val) ≠ 0 :=
    gram_pos_residual_ne_zero _ _ q.property
  have huU : Continuous (fun q : U => u q.val) := hu.comp continuous_subtype_val
  have hvU : Continuous (fun q : U => v q.val) := hv.comp continuous_subtype_val
  have hrU : Continuous (fun q : U => gramResidual (u q.val) (v q.val)) :=
    continuous_gramResidual _ _ huU hvU hun
  let a : C(U,SphereChart.E4) :=
    ⟨fun q => unitVector (u q.val), continuous_unitVector _ huU hun⟩
  let b : C(U,SphereChart.E4) :=
    ⟨fun q => unitVector (gramResidual (u q.val) (v q.val)), continuous_unitVector _ hrU hrn⟩
  have han (q : U) : ‖a q‖ = 1 := unitVector_norm _ (hun q)
  have hbn (q : U) : ‖b q‖ = 1 := unitVector_norm _ (hrn q)
  have hab (q : U) : ⟪a q,b q⟫_ℝ = 0 :=
    unitVector_inner _ _ (gramResidual_inner _ _ (hun q))
  have huN (q : U) : u q.val ∈ normalPlane X i q.val := by
    rw [← (projector_ranges X i q.val).2]
    exact ⟨v0,rfl⟩
  have hvN (q : U) : v q.val ∈ normalPlane X i q.val := by
    rw [← (projector_ranges X i q.val).2]
    exact ⟨v1,rfl⟩
  have haN (q : U) : a q ∈ normalPlane X i q.val :=
    (normalPlane X i q.val).smul_mem _ (huN q)
  have hbN (q : U) : b q ∈ normalPlane X i q.val := by
    apply (normalPlane X i q.val).smul_mem
    exact (normalPlane X i q.val).sub_mem (hvN q)
      ((normalPlane X i q.val).smul_mem _ (huN q))
  let A : U → Plane →ₗᵢ[ℝ] SphereChart.E4 :=
    fun q => pairIsometry (a q) (b q) (han q) (hbn q) (hab q)
  have hA : Continuous (fun q => (A q).toContinuousLinearMap) := by
    have H := continuous_pairOperator a b a.continuous b.continuous
    exact H.congr (fun q => (pairIsometry_toContinuousLinearMap
      (a q) (b q) (han q) (hbn q) (hab q)).symm)
  refine ⟨U,hU,hp,a,b,A,hA,?_,?_,?_⟩
  · intro q z
    exact pairOperator_apply (a q) (b q) z
  · intro q
    exact pairIsometry_range (normalPlane X i q.val)
      (normalPlane_finrank X i q.val (hiImm q.val)) (a q) (b q)
      (han q) (hbn q) (hab q) (haN q) (hbN q)
  · intro q
    exact ⟨han q,hbn q,hab q,haN q,hbN q⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames
