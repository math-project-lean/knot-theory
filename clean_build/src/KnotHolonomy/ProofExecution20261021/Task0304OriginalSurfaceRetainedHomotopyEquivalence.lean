import KnotHolonomy.Geometry.SurfaceOuterCollar
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.Topology.ContinuousOn

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence

open Set Function
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition

/-- The same whole original collar gives a coupled strong deformation retraction,
its actual homotopy equivalence, and the induced actual rational H1 equivalence.
No native retained atlas or genus-existence assertion is supplied by this theorem. -/
theorem original_surface_retained_homotopy_equivalence
    (S : CompactOrientedSurface.{u}) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  ∀ (a : ℝ), 0 < a → a < eps →
    let R := ↥{p : S.core.carrier | f p ≤ 1 - a}
    ∃ r : C(S.core.carrier, R),
      let i : C(R, S.core.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id S.core.carrier) (i.comp r),
        (∀ (s : unitInterval) (p : R), H (s, p.val) = p.val) ∧
        Function.LeftInverse r (Subtype.val : R → S.core.carrier) ∧
        ∃ e : ContinuousMap.HomotopyEquiv S.core.carrier R,
          e.toFun = r ∧ e.invFun = i ∧
          ∃ L : SurfaceHomology.H1Q S.core.carrier ≃ₗ[ℚ] SurfaceHomology.H1Q R,
            L = SurfaceHomology.homotopyEquivH1LinearEquiv e ∧
            Module.finrank ℚ (SurfaceHomology.H1Q S.core.carrier) =
              Module.finrank ℚ (SurfaceHomology.H1Q R) ∧
            ∀ g : ℕ,
              SurfaceHomology.HasHomologicalGenus S.core.carrier g ↔
                SurfaceHomology.HasHomologicalGenus R g := by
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
  have hscale (s : unitInterval) : s.val * a ≤ a := by
    calc
      s.val * a ≤ 1 * a := mul_le_mul_of_nonneg_right s.property.2 ha.le
      _ = a := one_mul a
  let clamp : unitInterval × T → T := fun z =>
    ⟨max z.2.val (z.1.val * a),
      le_trans z.2.property.1 (le_max_left _ _),
      max_le z.2.property.2 ((hscale z.1).trans haeps.le)⟩
  have hclampVal : Continuous (fun z : unitInterval × T =>
      max z.2.val (z.1.val * a)) :=
    (continuous_subtype_val.comp continuous_snd).max
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hclamp : Continuous clamp := hclampVal.subtype_mk (fun z =>
    ⟨le_trans z.2.property.1 (le_max_left _ _),
      max_le z.2.property.2 ((hscale z.1).trans haeps.le)⟩)
  let P : unitInterval × (Boundary (S := S.core.carrier) × T) →
      Boundary (S := S.core.carrier) × T := fun z =>
    (z.2.1, clamp (z.1, z.2.2))
  have hcoord : Continuous
      (fun z : unitInterval × (Boundary (S := S.core.carrier) × T) =>
        (z.1, z.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hP : Continuous P :=
    (continuous_fst.comp continuous_snd).prodMk (hclamp.comp hcoord)
  let G : unitInterval × ↥C → S.core.carrier := fun z =>
    (E (P (z.1, E.symm z.2))).val
  have hEP : Continuous (fun z : unitInterval × ↥C => (z.1, E.symm z.2)) :=
    continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)
  have hG : Continuous G :=
    continuous_subtype_val.comp (E.continuous.comp (hP.comp hEP))
  have hGfix (s : unitInterval) (p : ↥C) (hp : p.val ∈ Rset) :
      G (s, p) = p.val := by
    have htime := collarHomeomorph_inverse_time f bc p
    change (E.symm p).2.val = 1 - f p.val at htime
    have ht : a ≤ (E.symm p).2.val := by
      change f p.val ≤ 1 - a at hp
      linarith
    have hclampEq : clamp (s, (E.symm p).2) = (E.symm p).2 := by
      apply Subtype.ext
      change max (E.symm p).2.val (s.val * a) = (E.symm p).2.val
      exact max_eq_left ((hscale s).trans ht)
    change (E ((E.symm p).1, clamp (s, (E.symm p).2))).val = p.val
    rw [hclampEq]
    exact congrArg Subtype.val (E.apply_symm_apply p)
  have hGzero (p : ↥C) : G (0, p) = p.val := by
    have hclampEq : clamp (0, (E.symm p).2) = (E.symm p).2 := by
      apply Subtype.ext
      change max (E.symm p).2.val ((0 : ℝ) * a) = (E.symm p).2.val
      rw [zero_mul, max_eq_left (E.symm p).2.property.1]
    change (E ((E.symm p).1, clamp (0, (E.symm p).2))).val = p.val
    rw [hclampEq]
    exact congrArg Subtype.val (E.apply_symm_apply p)
  have hGoneLand (p : ↥C) : f (G (1, p)) ≤ 1 - a := by
    change f ((collarHomeomorph f bc)
      ((E.symm p).1, clamp (1, (E.symm p).2))).val ≤ 1 - a
    rw [collarHomeomorph_value]
    change 1 - max (E.symm p).2.val ((1 : ℝ) * a) ≤ 1 - a
    rw [one_mul]
    exact sub_le_sub_left (le_max_right _ _) 1
  let H0 : unitInterval × S.core.carrier → S.core.carrier := fun z =>
    if hp : z.2 ∈ C then G (z.1, ⟨z.2, hp⟩) else z.2
  have hH0fix (s : unitInterval) (p : S.core.carrier) (hp : p ∈ Rset) :
      H0 (s, p) = p := by
    by_cases hCp : p ∈ C
    · simpa only [H0, dite_eq_left hCp] using hGfix s ⟨p, hCp⟩ hp
    · simp only [H0, dite_eq_right hCp]
  have hH0zero (p : S.core.carrier) : H0 (0, p) = p := by
    by_cases hCp : p ∈ C
    · simpa only [H0, dite_eq_left hCp] using hGzero ⟨p, hCp⟩
    · simp only [H0, dite_eq_right hCp]
  have hH0oneLand (p : S.core.carrier) : H0 (1, p) ∈ Rset := by
    change f (H0 (1, p)) ≤ 1 - a
    by_cases hCp : p ∈ C
    · simpa only [H0, dite_eq_left hCp] using hGoneLand ⟨p, hCp⟩
    · have hp : p ∈ Rset := by
        have hpcov : p ∈ C ∪ Rset := by
          rw [hcover]
          trivial
        exact hpcov.resolve_left hCp
      change f p ≤ 1 - a at hp
      simpa only [H0, dite_eq_right hCp] using hp
  let PC : Set (unitInterval × S.core.carrier) := {z | z.2 ∈ C}
  let PR : Set (unitInterval × S.core.carrier) := {z | z.2 ∈ Rset}
  have hPCclosed : IsClosed PC := hCclosed.preimage continuous_snd
  have hPRclosed : IsClosed PR := hRclosed.preimage continuous_snd
  have hprodcover : PC ∪ PR = univ := by
    ext z
    constructor
    · intro _
      trivial
    · intro _
      have hz : z.2 ∈ C ∪ Rset := by
        rw [hcover]
        trivial
      exact hz
  have hH0PC : ContinuousOn H0 PC := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let k : ↥PC → unitInterval × ↥C := fun z =>
      (z.val.1, ⟨z.val.2, z.property⟩)
    have hk : Continuous k :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun z => z.property))
    have hrestrict : PC.domRestrict H0 = G ∘ k := by
      funext z
      change H0 (z.val.1, z.val.2) = G (z.val.1, ⟨z.val.2, z.property⟩)
      have hzC : z.val.2 ∈ C := z.property
      simp only [H0, dite_eq_left hzC]
    rw [hrestrict]
    exact hG.comp hk
  have hH0PR : ContinuousOn H0 PR := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hrestrict : PR.domRestrict H0 =
        (fun z : ↥PR => z.val.2) := by
      funext z
      exact hH0fix z.val.1 z.val.2 z.property
    rw [hrestrict]
    exact continuous_snd.comp continuous_subtype_val
  have hH0 : Continuous H0 := by
    apply continuousOn_univ.mp
    rw [← hprodcover]
    exact hH0PC.union_of_isClosed hH0PR hPCclosed hPRclosed
  have hOne : Continuous (fun p : S.core.carrier => H0 (1, p)) :=
    hH0.comp (continuous_const.prodMk continuous_id)
  let r : C(S.core.carrier, R) :=
    ⟨(fun p => ⟨H0 (1, p), hH0oneLand p⟩), hOne.subtype_mk hH0oneLand⟩
  refine ⟨r, ?_⟩
  intro i
  let H : ContinuousMap.Homotopy (ContinuousMap.id S.core.carrier) (i.comp r) :=
    { toFun := H0
      continuous_toFun := hH0
      map_zero_left := hH0zero
      map_one_left := fun _ => rfl }
  have hfixed (s : unitInterval) (p : R) : H (s, p.val) = p.val :=
    hH0fix s p.val p.property
  have hleft : Function.LeftInverse r (Subtype.val : R → S.core.carrier) := by
    intro p
    apply Subtype.ext
    exact hH0fix 1 p.val p.property
  have hri : r.comp i = ContinuousMap.id R :=
    ContinuousMap.ext (fun p => hleft p)
  let e : ContinuousMap.HomotopyEquiv S.core.carrier R :=
    { toFun := r
      invFun := i
      left_inv := ⟨H.symm⟩
      right_inv := by
        simpa only [hri] using
          (ContinuousMap.Homotopic.refl (ContinuousMap.id R)) }
  let L := SurfaceHomology.homotopyEquivH1LinearEquiv e
  exact ⟨H, hfixed, hleft, e, rfl, rfl, L, rfl, L.finrank_eq,
    fun g => SurfaceHomology.hasHomologicalGenus_iff_of_homotopyEquiv e g⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
