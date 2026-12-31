import KnotHolonomy.Geometry.SurfaceOuterCollar
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousOn

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedConnectedness

open Set Function
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- A continuous retraction onto the literal retained subset of the original surface. -/
theorem original_surface_retained_continuous_retraction
    (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  ∀ (a : ℝ), 0 < a → a < eps →
    let R := ↥{p : S.core.carrier | f p ≤ 1 - a}
    ∃ r : S.core.carrier → R,
      Continuous r ∧
      Function.LeftInverse r (Subtype.val : R → S.core.carrier) ∧
      Function.Surjective r := by
  classical
  intro f bc eps a ha haeps R
  let C : Set S.core.carrier := f ⁻¹' Icc (1 - eps) 1
  let Rset : Set S.core.carrier := {p | f p ≤ 1 - a}
  let T := ↥(Icc (0 : ℝ) eps)
  let E := collarHomeomorph f bc
  have hCclosed : IsClosed C := isClosed_Icc.preimage f.contMDiff.continuous
  have hRclosed : IsClosed Rset := isClosed_le f.contMDiff.continuous continuous_const
  have hcover : C ∪ Rset = univ := by
    ext p
    constructor
    · intro _
      trivial
    · intro _
      by_cases hp : 1 - eps ≤ f p
      · exact Or.inl ⟨hp, relative_f_le_one bc p⟩
      · right
        change f p ≤ 1 - a
        have hlt : f p < 1 - eps := lt_of_not_ge hp
        linarith
  let clamp : T → T := fun t =>
    ⟨max t.val a, le_trans t.property.1 (le_max_left _ _),
      max_le t.property.2 haeps.le⟩
  have hclamp : Continuous clamp :=
    (continuous_subtype_val.max continuous_const).subtype_mk
      (fun t => ⟨le_trans t.property.1 (le_max_left _ _),
        max_le t.property.2 haeps.le⟩)
  let P : Boundary (S := S.core.carrier) × T →
      Boundary (S := S.core.carrier) × T := fun x => (x.1, clamp x.2)
  have hP : Continuous P := continuous_fst.prodMk (hclamp.comp continuous_snd)
  let g : ↥C → S.core.carrier := fun p => (E (P (E.symm p))).val
  have hg : Continuous g :=
    continuous_subtype_val.comp (E.continuous.comp (hP.comp E.symm.continuous))
  have hgland (p : ↥C) : f (g p) ≤ 1 - a := by
    change f ((collarHomeomorph f bc)
      ((E.symm p).1, clamp (E.symm p).2)).val ≤ 1 - a
    rw [collarHomeomorph_value]
    change 1 - max (E.symm p).2.val a ≤ 1 - a
    exact sub_le_sub_left (le_max_right _ _) 1
  have hgfix (p : ↥C) (hp : p.val ∈ Rset) : g p = p.val := by
    have htime := collarHomeomorph_inverse_time f bc p
    change (E.symm p).2.val = 1 - f p.val at htime
    have ht : a ≤ (E.symm p).2.val := by
      change f p.val ≤ 1 - a at hp
      linarith
    have hclampEq : clamp (E.symm p).2 = (E.symm p).2 := by
      apply Subtype.ext
      change max (E.symm p).2.val a = (E.symm p).2.val
      exact max_eq_left ht
    change (E ((E.symm p).1, clamp (E.symm p).2)).val = p.val
    rw [hclampEq]
    exact congrArg Subtype.val (E.apply_symm_apply p)
  let r0 : S.core.carrier → S.core.carrier := fun p =>
    if hp : p ∈ C then g ⟨p, hp⟩ else p
  have hr0fix (p : S.core.carrier) (hp : p ∈ Rset) : r0 p = p := by
    by_cases hCp : p ∈ C
    · simpa only [r0, dite_eq_left hCp] using hgfix ⟨p, hCp⟩ hp
    · simp only [r0, dite_eq_right hCp]
  have hr0land (p : S.core.carrier) : r0 p ∈ Rset := by
    by_cases hCp : p ∈ C
    · change f (r0 p) ≤ 1 - a
      simpa only [r0, dite_eq_left hCp] using hgland ⟨p, hCp⟩
    · have hp : p ∈ Rset := by
        have hpcov : p ∈ C ∪ Rset := by
          rw [hcover]
          trivial
        exact hpcov.resolve_left hCp
      simpa only [r0, dite_eq_right hCp] using hp
  have hr0C : ContinuousOn r0 C := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hrestrict : C.domRestrict r0 = g := by
      funext p
      change r0 p.val = g p
      simp only [r0, dite_eq_left p.property]
    rw [hrestrict]
    exact hg
  have hr0R : ContinuousOn r0 Rset := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hrestrict : Rset.domRestrict r0 =
        (Subtype.val : ↥Rset → S.core.carrier) := by
      funext p
      exact hr0fix p.val p.property
    rw [hrestrict]
    exact continuous_subtype_val
  have hr0 : Continuous r0 := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hr0C.union_of_isClosed hr0R hCclosed hRclosed
  let r : S.core.carrier → R := fun p => ⟨r0 p, hr0land p⟩
  have hr : Continuous r := hr0.subtype_mk hr0land
  have hleft : Function.LeftInverse r (Subtype.val : R → S.core.carrier) := by
    intro p
    apply Subtype.ext
    exact hr0fix p.val p.property
  exact ⟨r, hr, hleft, fun p => ⟨p.val, hleft p⟩⟩

/-- Connectedness is inherited through the explicit retraction from the same original carrier. -/
theorem original_surface_retained_connected
    (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  ∀ (a : ℝ), 0 < a → a < eps →
    ConnectedSpace ↥{p : S.core.carrier | f p ≤ 1 - a} := by
  intro f bc eps a ha haeps
  let : ConnectedSpace S.core.carrier := S.core.connected
  obtain ⟨r, hr, _hleft, hsurj⟩ :=
    original_surface_retained_continuous_retraction S a ha haeps
  exact hsurj.connectedSpace hr

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedConnectedness
