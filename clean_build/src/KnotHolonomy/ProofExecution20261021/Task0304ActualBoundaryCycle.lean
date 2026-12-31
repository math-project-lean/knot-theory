import KnotHolonomy.Geometry.SurfaceClassificationGenus
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
import KnotHolonomy.Topology.SingularLoopNaturality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
open CategoryTheory Set
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
open SurfaceClassificationHomology SurfaceClassificationNativeBoundary
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBoundaryCycle

-- Physical F is originally Type 0. Its original boundary clock is retained;
-- no degree or orientation restriction is imposed on the resulting circle factor.
private theorem type0_boundary_h1_zero (S : CompactOrientedSurface.{0}) :
    let beta : C(Circle, S.core.carrier) :=
      ⟨S.boundary.map, S.boundary.map.contMDiff.continuous⟩
    (H1Functor.map (TopCat.ofHom beta)).hom = 0 := by
  dsimp only
  let beta : C(Circle, S.core.carrier) :=
    ⟨S.boundary.map, S.boundary.map.contMDiff.continuous⟩
  obtain ⟨p, ⟨e⟩⟩ :=
    SurfaceClassificationGenus.actualCore_orientable_singleBoundary_classification
      S.core (surface_boundary_connected S)
  let : T2Space (Quot (OrientableRel p 1)) := e.t2Space
  let ce : C(S.core.carrier, Quot (OrientableRel p 1)) := ⟨e, e.continuous⟩
  let W := orientableWrittenBoundaryHomeomorph p 1
  have hrBoundary (z : Circle) : e (beta z) ∈ orientableWrittenBoundary p 1 := by
    apply (orientable_native_boundary_mem_iff_written p 1
      (Or.inr (by omega)) e (beta z)).1
    rw [← S.boundary.wholeBoundary]
    exact ⟨z, rfl⟩
  let r : C(Circle, ↥(orientableWrittenBoundary p 1)) :=
    { toFun := fun z => ⟨e (beta z), hrBoundary z⟩
      continuous_toFun := (e.continuous.comp beta.continuous).subtype_mk hrBoundary }
  let k : C(Circle, Circle) :=
    ContinuousMap.snd.comp
      ((⟨W.symm, W.symm.continuous⟩ :
        C(↥(orientableWrittenBoundary p 1), Fin 1 × Circle)).comp r)
  have hfactor : (orientableBoundaryCircle p 1 0).comp k = ce.comp beta := by
    apply ContinuousMap.ext
    intro z
    have hw := congrArg Subtype.val (W.apply_symm_apply (r z))
    change orientableBoundaryMap p 1 (W.symm (r z)) = e (beta z) at hw
    have hindex : (W.symm (r z)).1 = (0 : Fin 1) := Subsingleton.elim _ _
    change orientableBoundaryCircle p 1 0 (W.symm (r z)).2 = e (beta z)
    simpa only [orientableBoundaryMap_apply, hindex] using hw
  have hmodel : orientableBoundaryH1Map p 1 0 = 0 := by
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun
      (orientableActualSingleBoundaryBoundaryH1_zero p) (circleH1Coordinates v)
    change orientableBoundaryH1Map p 1 0
      (circleH1Coordinates.symm (circleH1Coordinates v)) = 0 at h
    simpa only [LinearEquiv.symm_apply_apply, LinearMap.zero_apply] using h
  have hcomp : (H1Functor.map (TopCat.ofHom (ce.comp beta))).hom = 0 := by
    rw [← hfactor]
    have hcat : TopCat.ofHom ((orientableBoundaryCircle p 1 0).comp k) =
        TopCat.ofHom k ≫ TopCat.ofHom (orientableBoundaryCircle p 1 0) := rfl
    rw [hcat, Functor.map_comp, ModuleCat.hom_comp]
    change (orientableBoundaryH1Map p 1 0).comp _ = 0
    rw [hmodel]
    rfl
  let cei : C(Quot (OrientableRel p 1), S.core.carrier) :=
    ⟨e.symm, e.symm.continuous⟩
  have hback_cont : cei.comp (ce.comp beta) = beta := by
    apply ContinuousMap.ext
    intro z
    exact e.symm_apply_apply (beta z)
  have hback_cat : TopCat.ofHom (ce.comp beta) ≫ TopCat.ofHom cei =
      TopCat.ofHom beta := congrArg TopCat.ofHom hback_cont
  have hback : (H1Functor.map (TopCat.ofHom cei)).hom.comp
      (H1Functor.map (TopCat.ofHom (ce.comp beta))).hom =
      (H1Functor.map (TopCat.ofHom beta)).hom := by
    rw [← ModuleCat.hom_comp, ← Functor.map_comp, hback_cat]
  calc
    (H1Functor.map (TopCat.ofHom beta)).hom =
        (H1Functor.map (TopCat.ofHom cei)).hom.comp
          (H1Functor.map (TopCat.ofHom (ce.comp beta))).hom := hback.symm
    _ = 0 := by rw [hcomp, LinearMap.comp_zero]

-- This is the concrete quotient description of the SAME actual singular H1.
-- It produces a literal two-chain, not an abstract filling axiom.
private theorem loop_zero_has_actual_chain
    (X : Type u) [TopologicalSpace X] {x : X} (gamma : Path x x)
    (hgamma : loopClass gamma = 0) :
    ∃ c : (chainComplexQ X).X 2,
      ((chainComplexQ X).d 2 1).hom c =
        (pathChain gamma).hom (ULift.up (1 : ℚ)) := by
  let C := chainComplexQ X
  let A := C.sc 1
  let z : A.cycles := (loopCycle gamma).hom (ULift.up (1 : ℚ))
  let t := A.moduleCatCyclesIso.hom.hom z
  have hz : A.homologyπ.hom z = 0 := by
    change loopClass gamma = 0
    exact hgamma
  have hpi := congrArg
    (fun k : A.cycles ⟶ A.moduleCatLeftHomologyData.H => k.hom z)
    A.π_moduleCatCyclesIso_hom
  change A.moduleCatHomologyIso.hom.hom (A.homologyπ.hom z) =
    A.moduleCatLeftHomologyData.π.hom t at hpi
  rw [hz, map_zero] at hpi
  have hquot : A.moduleCatToCycles.range.mkQ t = 0 := hpi.symm
  have ht : t ∈ A.moduleCatToCycles.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hquot
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hfill : ∃ c : C.X ((ComplexShape.down ℕ).prev 1),
      (C.d ((ComplexShape.down ℕ).prev 1) 1).hom c =
        (pathChain gamma).hom (ULift.up (1 : ℚ)) := by
    obtain ⟨c, hc⟩ := ht
    refine ⟨c, ?_⟩
    have hv := congrArg Subtype.val hc
    have hi := congrArg (fun k : A.cycles ⟶ A.X₂ => k.hom z)
      A.moduleCatCyclesIso_hom_i
    change Subtype.val t = A.iCycles.hom z at hi
    have hl := congrArg
      (fun k : rationalCoefficient.{u} ⟶ C.X 1 => k.hom (ULift.up (1 : ℚ)))
      (loopCycle_iCycles gamma)
    change A.iCycles.hom z = (pathChain gamma).hom (ULift.up (1 : ℚ)) at hl
    exact hv.trans (hi.trans hl)
  rw [hprev] at hfill
  exact hfill

/-- The original physical F boundary clock induces the zero map on actual rational H1. -/
theorem physical_original_boundary_h1_zero (m : ℕ) (hm : 0 < m) :
    let SF := physicalPositiveSurface m hm
    let beta : C(Circle, SF.core.carrier) :=
      ⟨SF.boundary.map, SF.boundary.map.contMDiff.continuous⟩
    (H1Functor.map (TopCat.ofHom beta)).hom = 0 := by
  exact type0_boundary_h1_zero (physicalPositiveSurface m hm)

/-- Every actual loop in the original F boundary has a literal actual two-chain filling. -/
theorem physical_original_boundary_loop_has_actual_two_chain
    (m : ℕ) (hm : 0 < m) (z : Circle) (gamma : Path z z) :
    let SF := physicalPositiveSurface m hm
    let beta : C(Circle, SF.core.carrier) :=
      ⟨SF.boundary.map, SF.boundary.map.contMDiff.continuous⟩
    ∃ c : (chainComplexQ SF.core.carrier).X 2,
      ((chainComplexQ SF.core.carrier).d 2 1).hom c =
        (pathChain (gamma.map beta.continuous)).hom (ULift.up (1 : ℚ)) := by
  dsimp only
  let SF := physicalPositiveSurface m hm
  let beta : C(Circle, SF.core.carrier) :=
    ⟨SF.boundary.map, SF.boundary.map.contMDiff.continuous⟩
  apply loop_zero_has_actual_chain SF.core.carrier (gamma.map beta.continuous)
  rw [← loopClass_map beta gamma]
  have hzero : (H1Functor.map (TopCat.ofHom beta)).hom = 0 :=
    physical_original_boundary_h1_zero m hm
  rw [hzero]
  rfl

/-- Original arbitrary-universe genus-zero surfaces fill their actual singular loops. -/
theorem genus_zero_loop_has_actual_two_chain
    (S : CompactOrientedSurface.{u})
    (hzero : HasHomologicalGenus S.core.carrier 0)
    (x : S.core.carrier) (gamma : Path x x) :
    ∃ c : (chainComplexQ S.core.carrier).X 2,
      ((chainComplexQ S.core.carrier).d 2 1).hom c =
        (pathChain gamma).hom (ULift.up (1 : ℚ)) := by
  obtain ⟨E⟩ := hzero
  apply loop_zero_has_actual_chain S.core.carrier gamma
  apply E.injective
  ext i
  exact Fin.elim0 i

end KnotHolonomy.ProofExecution20261021.Task0304ActualBoundaryCycle
