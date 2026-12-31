import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Linarith

/-! Actual topology-only input for the M569 sphere cover.
The spaces are literal inherited subtypes of the original ULift unit sphere.
No singular-chain object or homology model is replaced or recomputed here.
Source-only draft: no Lean/import/printer/probe/native execution. -/
noncomputable section
universe u
open Set Metric
open scoped Topology RealInnerProductSpace

namespace M576ActualSphereCover
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(Metric.sphere (0 : E3) 1)
private abbrev X : Type u := ULift.{u} S2
private abbrev U : Set X := {x | -(1 : ℝ) < x.down.val 0}
private abbrev V : Set X := {x | x.down.val 0 < (1 : ℝ)}
private def pole : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private theorem pole_norm : ‖pole‖ = 1 := by
  simp [pole, EuclideanSpace.norm_single]

private theorem neg_pole_norm : ‖-pole‖ = 1 := by
  simpa only [norm_neg] using pole_norm

/-- On the unit sphere, inner(v,x)<1 is precisely the complement of v. -/
private theorem stereographic_source_iff_inner_lt_one
    (v : E3) (hv : ‖v‖ = 1) (x : S2) :
    x ∈ (stereographic hv).source ↔ inner ℝ v x.val < 1 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [stereographic_source, Set.mem_compl_iff, Set.mem_singleton_iff,
    inner_lt_one_iff_real_of_norm_eq_one hv hx]
  constructor
  · intro h hvx
    apply h
    apply Subtype.ext
    exact hvx.symm
  · intro h hxp
    apply h
    exact (congrArg Subtype.val hxp).symm

private theorem U_eq_stereographic_source :
    U = {x : X | x.down ∈ (stereographic neg_pole_norm).source} := by
  ext x
  change (-(1 : ℝ) < x.down.val 0) ↔
    x.down ∈ (stereographic neg_pole_norm).source
  rw [stereographic_source_iff_inner_lt_one]
  have hinner : inner ℝ (-pole) x.down.val = -x.down.val 0 := by
    simp [pole, EuclideanSpace.inner_single_left]
  rw [hinner]
  constructor <;> intro hx <;> linarith

private theorem V_eq_stereographic_source :
    V = {x : X | x.down ∈ (stereographic pole_norm).source} := by
  ext x
  change (x.down.val 0 < (1 : ℝ)) ↔
    x.down ∈ (stereographic pole_norm).source
  simpa [pole, EuclideanSpace.inner_single_left] using
    (stereographic_source_iff_inner_lt_one pole pole_norm x.down).symm

/-- The lift is removed only by an actual homeomorphism of inherited subtypes. -/
private def unliftSource (s : Set S2) :
    ↥{x : X | x.down ∈ s} ≃ₜ ↥s where
  toFun x := ⟨x.val.down,x.property⟩
  invFun x := ⟨ULift.up x.val,x.property⟩
  left_inv x := by
    rcases x with ⟨⟨x⟩,hx⟩
    rfl
  right_inv x := by
    rcases x with ⟨x,hx⟩
    rfl
  continuous_toFun := by
    have h : Continuous (fun x : ↥{x : X | x.down ∈ s} => x.val.down) :=
      continuous_uliftDown.comp continuous_subtype_val
    exact h.subtype_mk (fun x => x.property)
  continuous_invFun := by
    have h : Continuous (fun x : ↥s => (ULift.up x.val : X)) :=
      continuous_uliftUp.comp continuous_subtype_val
    exact h.subtype_mk (fun x => x.property)

private def UHomeomorph : ↥U ≃ₜ (ℝ ∙ (-pole))ᗮ :=
  (Homeomorph.setCongr U_eq_stereographic_source).trans
    ((unliftSource (stereographic neg_pole_norm).source).trans
      ((stereographic neg_pole_norm).toHomeomorphSourceTarget.trans
        (Homeomorph.Set.univ _)))

private def VHomeomorph : ↥V ≃ₜ (ℝ ∙ pole)ᗮ :=
  (Homeomorph.setCongr V_eq_stereographic_source).trans
    ((unliftSource (stereographic pole_norm).source).trans
      ((stereographic pole_norm).toHomeomorphSourceTarget.trans
        (Homeomorph.Set.univ _)))

private theorem UHomeomorph_apply (x : ↥U) :
    UHomeomorph x = stereoToFun (-pole) x.val.down.val := rfl

private theorem VHomeomorph_apply (x : ↥V) :
    VHomeomorph x = stereoToFun pole x.val.down.val := rfl

/-- An explicit contraction: multiply the full vector-space chart by 1-t. -/
private def contractionThroughZero
    {Z : Type u} [TopologicalSpace Z]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Z ≃ₜ F) :
    ContinuousMap.Homotopy (ContinuousMap.id Z)
      (ContinuousMap.const Z (e.symm 0)) where
  toFun p := e.symm ((1 - (p.1 : ℝ)) • e p.2)
  continuous_toFun := by
    apply e.symm.continuous.comp
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (e.continuous.comp continuous_snd)
  map_zero_left x := by simp
  map_one_left x := by simp

private theorem contractionThroughZero_formula
    {Z : Type u} [TopologicalSpace Z]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Z ≃ₜ F) (t : unitInterval) (x : Z) :
    e (contractionThroughZero e (t,x)) = (1 - (t : ℝ)) • e x := by
  exact e.apply_symm_apply _
end M576ActualSphereCover

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereCoverContractible
open M576ActualSphereCover

/-- The actual two M569 sphere-cover opens are contractible, with literal stereo contractions. -/
theorem actual_sphere_cover_contractible :
  let E3 := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} ↥(Metric.sphere (0 : E3) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let pole : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  ∃ hU : ↥U ≃ₜ (ℝ ∙ (-pole))ᗮ,
    ∃ hV : ↥V ≃ₜ (ℝ ∙ pole)ᗮ,
      (∀ x : ↥U, hU x = stereoToFun (-pole) x.val.down.val) ∧
      (∀ x : ↥V, hV x = stereoToFun pole x.val.down.val) ∧
      ContractibleSpace ↥U ∧ ContractibleSpace ↥V ∧
      ∃ HU : ContinuousMap.Homotopy (ContinuousMap.id ↥U)
          (ContinuousMap.const ↥U (hU.symm 0)),
        ∃ HV : ContinuousMap.Homotopy (ContinuousMap.id ↥V)
            (ContinuousMap.const ↥V (hV.symm 0)),
          (∀ (t : unitInterval) (x : ↥U),
            hU (HU (t,x)) = (1 - (t : ℝ)) • hU x) ∧
          (∀ (t : unitInterval) (x : ↥V),
            hV (HV (t,x)) = (1 - (t : ℝ)) • hV x) := by
  refine ⟨UHomeomorph, VHomeomorph, UHomeomorph_apply, VHomeomorph_apply,
    UHomeomorph.contractibleSpace, VHomeomorph.contractibleSpace,
    contractionThroughZero UHomeomorph, contractionThroughZero VHomeomorph, ?_, ?_⟩
  · exact contractionThroughZero_formula UHomeomorph
  · exact contractionThroughZero_formula VHomeomorph

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereCoverContractible
