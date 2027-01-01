import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNativeLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryInvariantFullDomain
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualColourTransition

/-! Concrete local full-chart data extracted from the same original S,hS.
All domains use the original native Cartesian chart, contain its branch axis,
and lie inside the original inner-radius region. The finite deck restriction
keeps the actual lift and its signed deck equation unchanged. This file is
local geometry; full-overlap completeness is constructed separately from the
four-dimensional partial diffeomorphism extending these local lift formulas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullChart
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open ASDSectors ASDAdjoint BoundaryNativeEndChart BoundaryConnectionRestriction
open BoundaryI01Atlas BoundaryInvariantFullDomain BoundaryActualNativeLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

abbrev E3 := BoundaryI01Atlas.E3

def sliceTime : Completion.PositiveTime := ⟨2,by change (0 : ℝ) < 2; norm_num⟩

theorem sliceTime_gt_one : 1 < sliceTime.val := by norm_num [sliceTime]

def originalChart (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (c : Circle) :
    OrbifoldChart S.bundle n omega :=
  S.atlas.charts (endSurfacePoint (d := d) side sliceTime c)

/-- Only geometric data already produced by actual_native_lift. No core,
jet smoothness, connection extension, norm estimate or L2 field occurs here. -/
structure LiftData (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (c : Circle) where
  domain : Set Source
  map : Source → Model 4
  reverse : Bool
  domain_open : IsOpen domain
  axis_mem : (c,(0 : E2)) ∈ domain
  domain_subset : domain ⊆ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side)
  smooth : ContMDiffOn sourceModel 𝓘(ℝ,Model 4) ∞ map domain
  mapsTo : MapsTo map domain
    (ASDGeometry.uniformizingSource S.completion n (originalChart S side c).chart)
  projects : ∀ x ∈ domain,
    ASDGeometry.uniformizingMap S.completion n (originalChart S side c).chart (map x) =
      endTubePoint (d := d) side sliceTime (tubeSourceCover n x)
  deck : ∀ (k : ℤ) (x : Source), x ∈ domain →
    map (BoundaryFullCore.rotateSource (deckCircle n k) x) =
      deckCoordinates n (if reverse then -k else k) (map x)

theorem exists_liftData (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : Nonempty (LiftData S side c) := by
  obtain ⟨U,L,reverse,hU,hcenter,hsub,hL,hmem,hproj,hdeck⟩ :=
    actual_native_lift S hS side sliceTime sliceTime_gt_one c
  exact ⟨⟨U,L,reverse,hU,hcenter,hsub,hL,hmem,hproj,fun k x _ => hdeck k x⟩⟩

/-- A derived choice, not a new input. The final full-overlap construction
uses lift data together with its actual four-dimensional extension. -/
def chosenLift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : LiftData S side c :=
  Classical.choice (exists_liftData S hS side c)

variable {S : ASDSetup.Raw.{u} d n omega} {side : Bool} {c : Circle}

def rawDomain (D : LiftData S side c) : Set E3 :=
  ((fullChart c).target ∩ (fullChart c).symm ⁻¹' D.domain) ∩
    {x | ‖(splitModel x).2‖ < innerRadius (ASDGeometry.endKnot (K := K) side)}

theorem rawDomain_open (D : LiftData S side c) : IsOpen (rawDomain D) :=
  ((fullChart c).continuousOn_symm.isOpen_inter_preimage
    (fullChart c).open_target D.domain_open).inter
      (isOpen_lt (continuous_snd.comp splitModel.continuous).norm continuous_const)

def domain (D : LiftData S side c) (hn : n ≠ 0) : Set E3 :=
  restrictedDomain (ASDGeometry.endKnot (K := K) side) n hn c (rawDomain D)

theorem domain_open (D : LiftData S side c) (hn : n ≠ 0) : IsOpen (domain D hn) :=
  restrictedDomain_isOpen _ n hn c (rawDomain_open D)

theorem domain_subset_original (D : LiftData S side c) (hn : n ≠ 0) :
    domain D hn ⊆ fullChartDomain (ASDGeometry.endKnot (K := K) side) c := inter_subset_left

theorem domain_lift_mem (D : LiftData S side c) (hn : n ≠ 0)
    {x : E3} (hx : x ∈ domain D hn) : (fullChart c).symm x ∈ D.domain :=
  (restrictedDomain_subset _ n hn c (rawDomain D) hx).1.2

theorem domain_innerRadius (D : LiftData S side c) (hn : n ≠ 0)
    {x : E3} (hx : x ∈ domain D hn) :
    ‖(splitModel x).2‖ < innerRadius (ASDGeometry.endKnot (K := K) side) :=
  (restrictedDomain_subset _ n hn c (rawDomain D) hx).2

theorem domain_deck (D : LiftData S side c) (hn : n ≠ 0) (g : ZMod n)
    {x : E3} (hx : x ∈ domain D hn) : fullDeck n hn g x ∈ domain D hn :=
  restrictedDomain_mem _ n hn c (rawDomain D) g hx

def axisCoordinate (c : Circle) : E3 := fullChart c (c,(0 : E2))

theorem axisCoordinate_source (c : Circle) : (c,(0 : E2)) ∈ (fullChart c).source := by
  simpa [fullChart,longitudeChart] using mem_chart_source E1 c

theorem axisCoordinate_lift (c : Circle) :
    (fullChart c).symm (axisCoordinate c) = (c,(0 : E2)) :=
  (fullChart c).left_inv (axisCoordinate_source c)

theorem axisCoordinate_normal (c : Circle) : (splitModel (axisCoordinate c)).2 = 0 := by
  simp only [axisCoordinate,fullChart_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem axisCoordinate_mem (D : LiftData S side c) (hn : n ≠ 0) :
    axisCoordinate c ∈ domain D hn := by
  apply axis_mem_restrictedDomain _ n hn c (rawDomain D) (axisCoordinate_normal c)
  · exact ⟨(fullChart c).map_source (axisCoordinate_source c),by
      change ‖(splitModel (axisCoordinate c)).2‖ < tubeRadius _
      rw [axisCoordinate_normal,norm_zero]
      exact tubeRadius_pos _⟩
  · refine ⟨⟨(fullChart c).map_source (axisCoordinate_source c),?_⟩,?_⟩
    · change (fullChart c).symm (axisCoordinate c) ∈ D.domain
      rw [axisCoordinate_lift]
      exact D.axis_mem
    · change ‖(splitModel (axisCoordinate c)).2‖ < innerRadius _
      rw [axisCoordinate_normal,norm_zero]
      exact innerRadius_pos _

def coordinateLift (D : LiftData S side c) : E3 → Model 4 := D.map ∘ (fullChart c).symm

theorem coordinateLift_smooth (D : LiftData S side c) (hn : n ≠ 0) :
    ContDiffOn ℝ ∞ (coordinateLift D) (domain D hn) := by
  have h := D.smooth.comp
    ((fullChart_symm_contMDiffOn c).mono
      ((domain_subset_original D hn).trans inter_subset_left))
    (fun x hx => domain_lift_mem D hn hx)
  exact h.contDiffOn

theorem coordinateLift_mem (D : LiftData S side c) (hn : n ≠ 0)
    {x : E3} (hx : x ∈ domain D hn) :
    coordinateLift D x ∈
      ASDGeometry.uniformizingSource S.completion n (originalChart S side c).chart :=
  D.mapsTo (domain_lift_mem D hn hx)

theorem coordinateLift_projects (D : LiftData S side c) (hn : n ≠ 0)
    {x : E3} (hx : x ∈ domain D hn) :
    ASDGeometry.uniformizingMap S.completion n (originalChart S side c).chart
      (coordinateLift D x) =
      ASDGeometry.openEndMap (d := d) side
        (fullProjection (ASDGeometry.endKnot (K := K) side) n c x,sliceTime) :=
  D.projects _ (domain_lift_mem D hn hx)

theorem axisCoordinate_projects (D : LiftData S side c) (hn : n ≠ 0) :
    fullProjection (ASDGeometry.endKnot (K := K) side) n c (axisCoordinate c) =
      ASDGeometry.endKnot (K := K) side c := by
  simp only [fullProjection,axisCoordinate_lift,tubeSourceCover,normalCover_zero,tubeMap_zero]

theorem deckRoot_integer (n : ℕ) (hn : n ≠ 0) (k : ℤ) :
    deckRoot n hn (k : ZMod n) = deckCircle n k := by
  rw [deckRoot_intCast,primitiveDeckRoot,← Circle.exp_intCast_mul]
  unfold deckCircle
  congr 1
  ring

theorem coordinateLift_deck (D : LiftData S side c) (hn : n ≠ 0) (k : ℤ) (x : E3)
    (hx : x ∈ domain D hn) :
    coordinateLift D (fullDeck n hn (k : ZMod n) x) =
      deckCoordinates n (if D.reverse then -k else k) (coordinateLift D x) := by
  have he : (fullChart c).symm (fullDeck n hn (k : ZMod n) x) =
      BoundaryFullCore.rotateSource (deckCircle n k) ((fullChart c).symm x) := by
    simp only [fullChart_symm_apply,split_fullDeck,deckRoot_integer,BoundaryFullCore.rotateSource]
  change D.map ((fullChart c).symm (fullDeck n hn (k : ZMod n) x)) = _
  rw [he,D.deck k _ (domain_lift_mem D hn hx)]
  rfl

#print axioms exists_liftData
#print axioms axisCoordinate_mem
#print axioms coordinateLift_smooth
#print axioms coordinateLift_deck

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullChart
