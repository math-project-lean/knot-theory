import KnotHolonomy.ProofExecution20261021.Task0304ActualBoundaryCycle
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence

noncomputable section
open CategoryTheory Set
open scoped Manifold ContDiff Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceRelativeMorse SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
open KnotHolonomy.ProofExecution20261021.Task0304ActualBoundaryCycle
open KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRetainedBoundaryCycle

/-- The unchanged actual retained carrier with its inherited topology. -/
abbrev retainedCarrier (S : CompactOrientedSurface.{u}) (a : ℝ) : Type u :=
  ↥{p : S.core.carrier | initialRelativeFunction p ≤ 1 - a}

def retainedInclusion (S : CompactOrientedSurface.{u}) (a : ℝ) :
    C(retainedCarrier S a, S.core.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def originalBoundaryClock (S : CompactOrientedSurface.{u}) :
    C(Circle, S.core.carrier) :=
  ⟨S.boundary.map, S.boundary.map.contMDiff.continuous⟩

def originalBoundaryPoint (S : CompactOrientedSurface.{u}) (z : Circle) :
    Boundary (S := S.core.carrier) :=
  ⟨S.boundary.map z, by
    rw [← S.boundary.wholeBoundary]
    exact ⟨z, rfl⟩⟩

private theorem boundaryPoint_continuous (S : CompactOrientedSurface.{u}) :
    Continuous (originalBoundaryPoint S) :=
  S.boundary.map.contMDiff.continuous.subtype_mk
    (fun z => (originalBoundaryPoint S z).property)

/-- The original clock moved to exactly time a in the SAME actual collar. -/
def retainedCutClock (S : CompactOrientedSurface.{u}) (a : ℝ) (ha : 0 < a)
    (haeps : a < collarWidth (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core)) : C(Circle, retainedCarrier S a) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let t : ↥(Icc (0 : ℝ) (collarWidth f bc)) := ⟨a, ha.le, haeps.le⟩
  let E := collarHomeomorph f bc
  let gamma : C(Circle, S.core.carrier) :=
    ⟨(fun z => (E (originalBoundaryPoint S z, t)).val),
      (continuous_subtype_val.comp E.continuous).comp
        ((boundaryPoint_continuous S).prodMk continuous_const)⟩
  have hgamma (z : Circle) : gamma z ∈ {p | f p ≤ 1 - a} := by
    change f (E (originalBoundaryPoint S z, t)).val ≤ 1 - a
    rw [collarHomeomorph_value]
  exact ⟨(fun z => ⟨gamma z, hgamma z⟩), gamma.continuous.subtype_mk hgamma⟩

@[simp] theorem retainedCutClock_apply_val (S : CompactOrientedSurface.{u})
    (a : ℝ) (ha : 0 < a)
    (haeps : a < collarWidth (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core)) (z : Circle) :
    (retainedCutClock S a ha haeps z).val =
      curve (initialRelativeFunction (S := S.core.carrier))
        (core_boundary_conditions S.core) (originalBoundaryPoint S z, a) := rfl

/-- A literal collar homotopy, at the original clock and actual chosen cut time. -/
theorem retained_cutclock_original_homotopic (S : CompactOrientedSurface.{u})
    (a : ℝ) (ha : 0 < a)
    (haeps : a < collarWidth (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core)) :
    (originalBoundaryClock S).Homotopic
      ((retainedInclusion S a).comp (retainedCutClock S a ha haeps)) := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let eps := collarWidth f bc
  let E := collarHomeomorph f bc
  let time : unitInterval → ↥(Icc (0 : ℝ) eps) := fun t =>
    ⟨t.val * a, mul_nonneg t.property.1 ha.le, by
      calc
        t.val * a ≤ 1 * a := mul_le_mul_of_nonneg_right t.property.2 ha.le
        _ = a := one_mul a
        _ ≤ eps := haeps.le⟩
  have htime : Continuous time :=
    (continuous_subtype_val.mul continuous_const).subtype_mk
      (fun t => (time t).property)
  refine ⟨{
    toFun := fun q => (E (originalBoundaryPoint S q.2, time q.1)).val
    continuous_toFun := (continuous_subtype_val.comp E.continuous).comp
      (((boundaryPoint_continuous S).comp continuous_snd).prodMk
        (htime.comp continuous_fst))
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    change curve f bc (originalBoundaryPoint S z, (0 : ℝ) * a) = S.boundary.map z
    simp only [zero_mul, curve_zero, originalBoundaryPoint]
  · intro z
    change curve f bc (originalBoundaryPoint S z, (1 : ℝ) * a) =
      curve f bc (originalBoundaryPoint S z, a)
    rw [one_mul]

/-- On the original Type0 physical side the actual cut-clock H1 map is zero.
The general carrier and collar homotopy above keep arbitrary universe u. -/
theorem retained_cutclock_h1_zero (S : CompactOrientedSurface.{0})
    (a : ℝ) (ha : 0 < a)
    (haeps : a < collarWidth (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core))
    (hboundary : (H1Functor.map (TopCat.ofHom (originalBoundaryClock S))).hom = 0) :
    (H1Functor.map (TopCat.ofHom (retainedCutClock S a ha haeps))).hom = 0 := by
  let i := retainedInclusion S a
  let clock := retainedCutClock S a ha haeps
  obtain ⟨r, H, hfixed, hleft, e, heto, heinv, L, hL, hrank, hgenus⟩ :=
    original_surface_retained_homotopy_equivalence S a ha haeps
  have hinj := (homotopyEquivH1LinearEquiv e).symm.injective
  change Function.Injective (H1Functor.map (TopCat.ofHom e.invFun)).hom at hinj
  have hi : Function.Injective (H1Functor.map (TopCat.ofHom i)).hom := by
    simpa only [heinv, i, retainedInclusion, retainedCarrier] using hinj
  have hh := congrArg ModuleCat.Hom.hom
    (H1_map_eq_of_homotopic (retained_cutclock_original_homotopic S a ha haeps))
  have hcat : TopCat.ofHom (i.comp clock) =
      TopCat.ofHom clock ≫ TopCat.ofHom i := rfl
  change (H1Functor.map (TopCat.ofHom (originalBoundaryClock S))).hom =
    (H1Functor.map (TopCat.ofHom (i.comp clock))).hom at hh
  rw [hcat, Functor.map_comp, ModuleCat.hom_comp] at hh
  have hcomp : (H1Functor.map (TopCat.ofHom i)).hom.comp
      (H1Functor.map (TopCat.ofHom clock)).hom = 0 := hh.symm.trans hboundary
  apply LinearMap.ext
  intro x
  apply hi
  simpa only [LinearMap.comp_apply, map_zero, LinearMap.zero_apply] using
    (LinearMap.congr_fun hcomp x)

/-- The original physical F supplies the boundary-zero premise without reselection. -/
theorem physical_retained_cutclock_h1_zero (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a)
    (haeps : a < collarWidth
      (initialRelativeFunction (S := (physicalPositiveSurface m hm).core.carrier))
      (core_boundary_conditions (physicalPositiveSurface m hm).core)) :
    (H1Functor.map (TopCat.ofHom
      (retainedCutClock (physicalPositiveSurface m hm) a ha haeps))).hom = 0 := by
  apply retained_cutclock_h1_zero
  exact physical_original_boundary_h1_zero m hm

end KnotHolonomy.ProofExecution20261021.Task0304ActualRetainedBoundaryCycle
