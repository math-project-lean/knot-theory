import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
import KnotHolonomy.Family.KnotTubularNeighborhood
import KnotHolonomy.Family.KnotBoundaryTorus
import KnotHolonomy.Family.KnotComplement
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedSphereAndItsPhysicalNormalCircleProjection

theorem the_sphere_punctured_on_the_knot_has_its_actual_open_cover_and_an_oriented_normal_projection_of_the_overlap :
  ∀ (K : Representative) (s : Circle),
    let X := ↥({K s}ᶜ : Set S3)
    let U : Set X := {x | x.val ∈ (tubeImageOpen K : Set S3)}
    let A : Set X := {x | x.val ∈ (complementOpen K : Set S3)}
    ContractibleSpace X ∧ IsOpen U ∧ IsOpen A ∧ U ∪ A = Set.univ ∧
    ∃ (e : C(Complement K, ↥A)) (F : C(↥(actualIntersectionInU X U A), Circle)),
      (∀ y, (e y).val.val = y.val) ∧
      ∀ (x : ↥(actualIntersectionInU X U A)) (z : Circle) (r : ℝ),
        0 < r → r < tubeRadius K →
        x.val.val.val = tubeMap K (1, r • circleCoordinates z) → F x = z := by
  intro K s X U A
  have hX : ContractibleSpace X := by
    have hn : ‖(K s).val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (K s).property
    exact ((stereographic hn).toHomeomorphSourceTarget.trans
      (Homeomorph.Set.univ _)).contractibleSpace_iff.mpr inferInstance
  have hu : IsOpen U := (tubeImageOpen K).isOpen.preimage continuous_subtype_val
  have ha : IsOpen A := (complementOpen K).isOpen.preimage continuous_subtype_val
  have hcover : U ∪ A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ Set.range K
    · exact Or.inl (knotImage_subset_tubeImage K hx)
    · exact Or.inr hx
  have hpunct (y : Complement K) : y.val ∈ ({K s}ᶜ : Set S3) := by
    intro hy
    exact point_not_mem_image y ⟨s, (Set.mem_singleton_iff.mp hy).symm⟩
  let e : C(Complement K, ↥A) :=
    ⟨fun y => ⟨⟨y.val, hpunct y⟩, y.property⟩,
      (continuous_subtype_val.subtype_mk hpunct).subtype_mk (fun y => y.property)⟩
  let Z := ↥(actualIntersectionInU X U A)
  let y : Z → ↥(tubeImageOpen K : Set S3) := fun x => ⟨x.val.val.val, x.val.property⟩
  have hy : Continuous y := by
    have hc : Continuous (fun x : Z => x.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc.subtype_mk (fun x => x.val.property)
  let p := fun x : Z => (tubeHomeomorph K).symm (y x)
  have hp : Continuous p := (tubeHomeomorph K).symm.continuous.comp hy
  have hread (x : Z) : tubeMap K (p x).val = x.val.val.val :=
    congrArg Subtype.val ((tubeHomeomorph K).apply_symm_apply (y x))
  let w := fun x : Z => Complex.orthonormalBasisOneI.repr.symm (p x).val.2
  have hw : Continuous w :=
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp (continuous_subtype_val.comp hp).snd
  have hne (x : Z) : w x ≠ 0 := by
    intro h
    have hzero : (p x).val.2 = 0 :=
      Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero Complex.orthonormalBasisOneI.repr.symm).symm)
    have heq : (p x).val = ((p x).val.1, 0) := Prod.ext rfl hzero
    have hout : x.val.val.val ∉ Set.range K := x.property
    apply hout
    refine ⟨(p x).val.1, ?_⟩
    exact (tubeMap_zero K _).symm.trans ((congrArg (tubeMap K) heq.symm).trans (hread x))
  have hnorm (x : Z) : ‖w x‖⁻¹ • w x ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
  let F : C(Z, Circle) :=
    ⟨fun x => ⟨‖w x‖⁻¹ • w x, hnorm x⟩,
      ((hw.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hw).subtype_mk hnorm⟩
  refine ⟨hX, hu, ha, hcover, e, F, fun _ => rfl, ?_⟩
  intro x z r hr hrK hx
  have hdom : ((1 : Circle), r • circleCoordinates z) ∈ (tubeDomainOpen K : Set Source) := by
    change ‖r • circleCoordinates z‖ < tubeRadius K
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, circleCoordinates_norm, mul_one] using hrK
  have hpz : (p x).val = (1, r • circleCoordinates z) :=
    tubeMap_injOn K (p x).property hdom ((hread x).trans hx)
  have hwz : w x = r • (z : ℂ) := by
    unfold w
    rw [hpz]
    exact (map_smul Complex.orthonormalBasisOneI.repr.symm r (circleCoordinates z)).trans
      (congrArg (fun a : ℂ => r • a) (Complex.orthonormalBasisOneI.repr.symm_apply_apply (z : ℂ)))
  apply Subtype.ext
  change ‖w x‖⁻¹ • w x = (z : ℂ)
  rw [hwz, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedSphereAndItsPhysicalNormalCircleProjection
