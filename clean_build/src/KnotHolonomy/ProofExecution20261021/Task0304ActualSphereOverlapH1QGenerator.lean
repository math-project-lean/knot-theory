import KnotHolonomy.ProofExecution20261021.Task0304ActualCircleH1QGenerator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The literal two-pole overlap of the lifted Euclidean unit 2-sphere has an
actual circle homotopy equivalence. Its actual rational H1 generator is
transported through the induced same-coefficient homology map.
-/
noncomputable section
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereOverlapH1QGenerator

open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleH1QGenerator
open scoped unitInterval
set_option autoImplicit false

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere3 := ↥(Metric.sphere (0 : E3) 1)
private abbrev SphereX := ULift.{u} Sphere3
private abbrev Upper : Set SphereX := {x | -(1 : ℝ) < x.down.val 0}
private abbrev Lower : Set SphereX := {x | x.down.val 0 < (1 : ℝ)}
private abbrev Overlap := ↥(Upper ∩ Lower)

private def sphereVector (a : Overlap.{u}) : E3 := a.val.down.val

private theorem sphereVector_continuous : Continuous (sphereVector : Overlap.{u} → E3) :=
  continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)

private theorem sphereVector_norm (a : Overlap.{u}) : ‖sphereVector a‖ = 1 :=
  (_root_.mem_sphere_zero_iff_norm).1 a.val.down.property

private theorem norm_sq_three (v : E3) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  simpa only [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq v

/-- The exact tail-to-complex map uses the actual [1,I] orthonormal coordinates. -/
private def tangentComplex (v : E3) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 ![v 1, v 2])

private theorem tangentComplex_eq_mk (v : E3) :
    tangentComplex v = Complex.mk (v 1) (v 2) := by
  simp [tangentComplex, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.mk_eq_add_mul_I]

private theorem tangentComplex_norm_sq (v : E3) :
    ‖tangentComplex v‖ ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [tangentComplex_eq_mk, Complex.sq_norm, Complex.normSq_mk]
  ring

private theorem tangentComplex_smul (r : ℝ) (v : E3) :
    tangentComplex (r • v) = r • tangentComplex v := by
  apply Complex.ext <;>
    simp [tangentComplex_eq_mk, Complex.smul_re, Complex.smul_im]

private theorem tangentComplex_continuous : Continuous tangentComplex := by
  have h1 : Continuous (fun v : E3 => v 1) := PiLp.continuous_apply (p := 2) _ _
  have h2 : Continuous (fun v : E3 => v 2) := PiLp.continuous_apply (p := 2) _ _
  have hraw : Continuous (fun v : E3 => ![v 1, v 2]) :=
    h1.matrixVecCons (h2.matrixVecCons continuous_const)
  exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).comp hraw)

private theorem tangentComplex_ne_zero (a : Overlap.{u}) :
    tangentComplex (sphereVector a) ≠ 0 := by
  intro h
  have hs := norm_sq_three (sphereVector a)
  have ht := tangentComplex_norm_sq (sphereVector a)
  have hn := sphereVector_norm a
  have hlo : -(1 : ℝ) < sphereVector a 0 := a.property.1
  have hhi : sphereVector a 0 < (1 : ℝ) := a.property.2
  rw [h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at ht
  have hp : 0 < (1 - sphereVector a 0) * (sphereVector a 0 + 1) :=
    mul_pos (sub_pos.mpr hhi) (by linarith)
  have hsq : (sphereVector a 0) ^ 2 < 1 := by nlinarith [hp]
  nlinarith

private theorem unit_between (v : E3) (hn : ‖v‖ = 1)
    (ht : tangentComplex v ≠ 0) : -(1 : ℝ) < v 0 ∧ v 0 < (1 : ℝ) := by
  have hs := norm_sq_three v
  have hc := tangentComplex_norm_sq v
  have hp : 0 < ‖tangentComplex v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
  constructor <;>
    nlinarith [sq_nonneg (v 0 + 1), sq_nonneg (v 0 - 1)]

private theorem normalizedFamily_continuous
    {T V : Type*} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : T → V} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    Continuous (fun a => NormedSpace.normalize (f a)) := by
  have hc := (hf.norm.inv₀ (fun a => norm_ne_zero_iff.mpr (h0 a))).smul hf
  have heq : ((fun a => ‖f a‖)⁻¹ • f) =
      (fun a => NormedSpace.normalize (f a)) := by
    funext a
    rfl
  exact heq ▸ hc

private def normalizedCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨NormedSpace.normalize z,
    (_root_.mem_sphere_zero_iff_norm).2 (NormedSpace.norm_normalize hz)⟩

private def forward : C(Overlap.{u}, ULift.{u} Circle) where
  toFun a := ULift.up (normalizedCircle (tangentComplex (sphereVector a))
    (tangentComplex_ne_zero a))
  continuous_toFun := by
    have hc := tangentComplex_continuous.comp sphereVector_continuous
    exact continuous_uliftUp.comp
      ((normalizedFamily_continuous hc tangentComplex_ne_zero).subtype_mk
        (fun a => (_root_.mem_sphere_zero_iff_norm).2
          (NormedSpace.norm_normalize (tangentComplex_ne_zero a))))

private def equatorVector (z : Circle) : E3 :=
  WithLp.toLp 2 ![0, (z : ℂ).re, (z : ℂ).im]

private theorem equatorVector_norm (z : Circle) : ‖equatorVector z‖ = 1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have hsq : ‖equatorVector z‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [norm_sq_three]
    simpa [equatorVector, pow_two] using hz
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem equatorVector_continuous : Continuous equatorVector := by
  have hre : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Circle => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hraw : Continuous (fun z : Circle => ![0, (z : ℂ).re, (z : ℂ).im]) :=
    continuous_const.matrixVecCons (hre.matrixVecCons (him.matrixVecCons continuous_const))
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp hraw

private def backward : C(ULift.{u} Circle, Overlap.{u}) where
  toFun z := ⟨ULift.up ⟨equatorVector z.down,
    (_root_.mem_sphere_zero_iff_norm).2 (equatorVector_norm z.down)⟩,
    by constructor <;> norm_num [Upper, Lower, equatorVector]⟩
  continuous_toFun := by
    have he := equatorVector_continuous.comp continuous_uliftDown
    exact (continuous_uliftUp.comp (he.subtype_mk
      (fun z => (_root_.mem_sphere_zero_iff_norm).2 (equatorVector_norm z.down)))).subtype_mk
        (fun z => by constructor <;> norm_num [Upper, Lower, equatorVector])

private theorem tangentComplex_equator (z : Circle) :
    tangentComplex (equatorVector z) = (z : ℂ) := by
  apply Complex.ext <;> simp [tangentComplex_eq_mk, equatorVector]

private theorem forward_backward (z : ULift.{u} Circle) :
    forward (backward z) = z := by
  apply ULift.ext
  apply Subtype.ext
  change NormedSpace.normalize (tangentComplex (equatorVector z.down)) = (z.down : ℂ)
  rw [tangentComplex_equator]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)

private def shrinkVector (t : ℝ) (v : E3) : E3 :=
  WithLp.toLp 2 ![t * v 0, v 1, v 2]

private theorem tangentComplex_shrink (t : ℝ) (v : E3) :
    tangentComplex (shrinkVector t v) = tangentComplex v := by
  apply Complex.ext <;> simp [tangentComplex_eq_mk, shrinkVector]

private theorem shrinkVector_ne_zero (t : ℝ) (a : Overlap.{u}) :
    shrinkVector t (sphereVector a) ≠ 0 := by
  intro h
  apply tangentComplex_ne_zero a
  calc
    tangentComplex (sphereVector a) =
        tangentComplex (shrinkVector t (sphereVector a)) :=
      (tangentComplex_shrink _ _).symm
    _ = 0 := by
      apply Complex.ext <;> simp [h, tangentComplex_eq_mk]

private theorem tangentComplex_normalize_shrink_ne_zero (t : ℝ) (a : Overlap.{u}) :
    tangentComplex (NormedSpace.normalize (shrinkVector t (sphereVector a))) ≠ 0 := by
  rw [NormedSpace.normalize, tangentComplex_smul, tangentComplex_shrink]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (shrinkVector_ne_zero t a)))
    (tangentComplex_ne_zero a)

private def overlapAt (t : ℝ) (a : Overlap.{u}) : Overlap.{u} :=
  ⟨ULift.up ⟨NormedSpace.normalize (shrinkVector t (sphereVector a)),
    (_root_.mem_sphere_zero_iff_norm).2
      (NormedSpace.norm_normalize (shrinkVector_ne_zero t a))⟩,
    unit_between _ (NormedSpace.norm_normalize (shrinkVector_ne_zero t a))
      (tangentComplex_normalize_shrink_ne_zero t a)⟩

private theorem shrinkFamily_continuous :
    Continuous (fun x : I × Overlap.{u} => shrinkVector (x.1 : ℝ) (sphereVector x.2)) := by
  have hv := sphereVector_continuous.comp (continuous_snd : Continuous (Prod.snd : I × Overlap.{u} → _))
  have ht : Continuous (fun x : I × Overlap.{u} => (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h0 : Continuous (fun x : I × Overlap.{u} => (x.1 : ℝ) * sphereVector x.2 0) :=
    ht.mul ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 0).comp hv)
  have h1 := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 1).comp hv
  have h2 := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 2).comp hv
  have hraw : Continuous (fun x : I × Overlap.{u} =>
      ![(x.1 : ℝ) * sphereVector x.2 0, sphereVector x.2 1, sphereVector x.2 2]) :=
    h0.matrixVecCons (h1.matrixVecCons (h2.matrixVecCons continuous_const))
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp hraw

private theorem overlapFamily_continuous :
    Continuous (fun x : I × Overlap.{u} => overlapAt (x.1 : ℝ) x.2) := by
  have hn := normalizedFamily_continuous shrinkFamily_continuous
    (fun x => shrinkVector_ne_zero (x.1 : ℝ) x.2)
  exact (continuous_uliftUp.comp (hn.subtype_mk
    (fun x => (_root_.mem_sphere_zero_iff_norm).2
      (NormedSpace.norm_normalize (shrinkVector_ne_zero (x.1 : ℝ) x.2))))).subtype_mk
        (fun x => unit_between _
          (NormedSpace.norm_normalize (shrinkVector_ne_zero (x.1 : ℝ) x.2))
          (tangentComplex_normalize_shrink_ne_zero (x.1 : ℝ) x.2))

private theorem shrink_zero_norm (v : E3) :
    ‖shrinkVector 0 v‖ = ‖tangentComplex v‖ := by
  have hsq : ‖shrinkVector 0 v‖ ^ 2 = ‖tangentComplex v‖ ^ 2 := by
    rw [norm_sq_three, tangentComplex_norm_sq]
    simp [shrinkVector]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem normalize_shrink_zero (v : E3) (hz : tangentComplex v ≠ 0) :
    NormedSpace.normalize (shrinkVector 0 v) =
      equatorVector (normalizedCircle (tangentComplex v) hz) := by
  have hn := shrink_zero_norm v
  change ‖shrinkVector 0 v‖⁻¹ • shrinkVector 0 v =
    equatorVector (normalizedCircle (tangentComplex v) hz)
  rw [hn]
  ext i
  fin_cases i <;>
    simp [NormedSpace.normalize, shrinkVector, equatorVector, normalizedCircle,
      tangentComplex_eq_mk, Complex.smul_re, Complex.smul_im]

private def overlapHomotopy :
    ContinuousMap.Homotopy (backward.comp forward) (ContinuousMap.id Overlap.{u}) where
  toFun x := overlapAt (x.1 : ℝ) x.2
  continuous_toFun := overlapFamily_continuous
  map_zero_left a := by
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    change NormedSpace.normalize (shrinkVector 0 (sphereVector a)) =
      equatorVector (normalizedCircle (tangentComplex (sphereVector a))
        (tangentComplex_ne_zero a))
    exact normalize_shrink_zero _ _
  map_one_left a := by
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    change NormedSpace.normalize (shrinkVector 1 (sphereVector a)) = sphereVector a
    have h : shrinkVector 1 (sphereVector a) = sphereVector a := by
      ext i
      fin_cases i <;> simp [shrinkVector]
    rw [h]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (sphereVector_norm a)

private def circleHomotopy :
    ContinuousMap.Homotopy (forward.comp backward) (ContinuousMap.id (ULift.{u} Circle)) where
  toFun x := x.2
  continuous_toFun := continuous_snd
  map_zero_left z := (forward_backward z).symm
  map_one_left _ := rfl

private def overlapCircleEquiv : ContinuousMap.HomotopyEquiv Overlap.{u} (ULift.{u} Circle) where
  toFun := forward
  invFun := backward
  left_inv := ⟨overlapHomotopy⟩
  right_inv := ⟨circleHomotopy⟩

/-- Actual same-coefficient overlap H1, with its genuine circle homotopy map. -/
theorem actual_sphere_overlap_h1q_generator :
    let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
    let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
    let A : Set X := U ∩ V
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
      (singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj R
    let HA : ModuleCat.{u} ℚ := F.obj (TopCat.of ↥A)
    let HC : ModuleCat.{u} ℚ := F.obj (TopCat.of (ULift.{u} Circle))
    ∃ e : ContinuousMap.HomotopyEquiv ↥A (ULift.{u} Circle),
      (∀ a : ↥A, ((e.toFun a).down : ℂ) =
        ‖Complex.mk (a.val.down.val 1) (a.val.down.val 2)‖⁻¹ •
          Complex.mk (a.val.down.val 1) (a.val.down.val 2)) ∧
      ∃ L : HA ≃ₗ[ℚ] HC,
        L.toLinearMap = (F.map (TopCat.ofHom e.toFun)).hom ∧
        ∃ g : HA, g ≠ 0 ∧ ∀ z : HA, ∃ q : ℚ, z = q • g := by
  dsimp only
  let e : ContinuousMap.HomotopyEquiv Overlap.{u} (ULift.{u} Circle) := overlapCircleEquiv
  let L : H1Q Overlap.{u} ≃ₗ[ℚ] H1Q (ULift.{u} Circle) := homotopyEquivH1LinearEquiv e
  refine ⟨e, ?_, L, ?_, ?_⟩
  · intro a
    change NormedSpace.normalize (tangentComplex (sphereVector a)) = _
    simp only [NormedSpace.normalize, tangentComplex_eq_mk, sphereVector]
  · rfl
  · obtain ⟨g, hg, hspan⟩ := actual_circle_h1q_generator.{u}
    refine ⟨L.symm g, ?_, ?_⟩
    · intro h
      apply hg
      simpa only [L.apply_symm_apply, map_zero] using congrArg L h
    · intro z
      obtain ⟨q, hq⟩ := hspan (L z)
      refine ⟨q, L.injective ?_⟩
      simpa only [map_smul, L.apply_symm_apply] using hq

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereOverlapH1QGenerator
