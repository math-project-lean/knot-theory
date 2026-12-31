import KnotHolonomy.Handoff20261011.BirthPeriodicCoverLift
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarDeckFibers
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarDeckGenerators

/-!
# A genuine primitive-cover lift on the actual open collar

The two actual collar periods are forced by fixed monodromy at one common
fiber point.  Their exact integer fiber description gives descent, and the
existing true local inverse branches prove continuity.  The final consumer
retains the original positive meridian and framed longitude deck classes.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Function Manifold

namespace KnotHolonomy.Handoff20261011.BirthPeripheralCollarLift

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open BirthPeriodicCoverLift BirthMeridionalCircleLift BirthPeripheralTorusLift
attribute [local instance] LieRing.ofAssociativeRing
local instance collarLiftSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
local instance collarLiftComplementLocallyPathConnected (K : Representative) :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- The continuous composite with the original unrestricted collar cover. -/
def collarCoverComposite (R : ℝ) (hR : 0 < R) {X : Type*} [TopologicalSpace X]
    (f : C(collarSourceOpen R, X)) : C(CollarLogCoordinates, X) :=
  f.comp ⟨collarOpenCover R hR, (collarOpenCover_contMDiff R hR).continuous⟩

/-- The longitude period is inherited from the genuine collar map. -/
theorem collarCoverComposite_longitude_period (R : ℝ) (hR : 0 < R)
    {X : Type*} [TopologicalSpace X] (f : C(collarSourceOpen R, X)) :
    Function.Periodic (collarCoverComposite R hR f) collarLongitudeDeck := by
  intro w
  apply congrArg f
  apply Subtype.ext
  exact collarInnerPolar_longitude_period R w

/-- The positive normal period is inherited from the same genuine collar map. -/
theorem collarCoverComposite_meridian_period (R : ℝ) (hR : 0 < R)
    {X : Type*} [TopologicalSpace X] (f : C(collarSourceOpen R, X)) :
    Function.Periodic (collarCoverComposite R hR f) collarMeridianDeck := by
  intro w
  apply congrArg f
  apply Subtype.ext
  exact collarInnerPolar_meridian_period R w

/-- The proved integer fiber description applies to an arbitrary target, including a cover total space. -/
theorem collar_fiber_invariant_of_periods (R : ℝ) (hR : 0 < R)
    {T : Type*} (G : CollarLogCoordinates → T)
    (hL : Function.Periodic G collarLongitudeDeck)
    (hM : Function.Periodic G collarMeridianDeck)
    (u v : CollarLogCoordinates) (huv : collarOpenCover R hR u = collarOpenCover R hR v) :
    G u = G v := by
  obtain ⟨n, m, rfl⟩ := collarOpenCover_fiber R hR huv
  have he := ((hL.zsmul n).add_period (hM.zsmul m)) v
  have hv : v + (n • collarLongitudeDeck + m • collarMeridianDeck) =
      (v.1 + n * (2 * Real.pi), (v.2.1, v.2.2 + m * (2 * Real.pi))) := by
    ext <;> simp [collarLongitudeDeck, collarMeridianDeck, Prod.smul_mk, zsmul_eq_mul]
  rw [hv] at he
  exact he

/-- Descent is continuous because all true local branches give the same value. -/
def collarDescendedContinuousMap (R : ℝ) (hR : 0 < R)
    {T : Type*} [TopologicalSpace T] (G : C(CollarLogCoordinates, T))
    (hG : ∀ u v, collarOpenCover R hR u = collarOpenCover R hR v → G u = G v) :
    C(collarSourceOpen R, T) where
  toFun x := G (collarOpenLocalLift R 0 x)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨w, rfl⟩ := collarOpenCover_surjective R hR x
    have hc := G.continuous.continuousAt.comp
      (collarOpenLocalLift_contMDiffAt R hR w).continuousAt
    apply hc.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    apply hG
    rw [collarOpenLocalLift_projects R hR 0 y, collarOpenLocalLift_projects R hR w y]

/-- The descended map recovers the supplied continuous value at every actual cover point. -/
theorem collarDescendedContinuousMap_cover (R : ℝ) (hR : 0 < R)
    {T : Type*} [TopologicalSpace T] (G : C(CollarLogCoordinates, T))
    (hG : ∀ u v, collarOpenCover R hR u = collarOpenCover R hR v → G u = G v)
    (w : CollarLogCoordinates) :
    collarDescendedContinuousMap R hR G hG (collarOpenCover R hR w) = G w :=
  hG _ w (collarOpenLocalLift_projects R hR 0 (collarOpenCover R hR w))

/-- Two fixed actual return loops construct a lift on the entire original open collar. -/
theorem exists_collar_lift_of_peripheral_fixed
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {projection : T → X} (hp : IsCoveringMap projection)
    (R : ℝ) (hR : 0 < R) (f : C(collarSourceOpen R, X))
    (e : projection ⁻¹' {collarCoverComposite R hR f 0})
    (hmu : hp.monodromy (straightPeriodClass (collarCoverComposite R hR f)
      collarMeridianDeck (by simpa only [zero_add] using
        collarCoverComposite_meridian_period R hR f 0)) e = e)
    (hell : hp.monodromy (straightPeriodClass (collarCoverComposite R hR f)
      collarLongitudeDeck (by simpa only [zero_add] using
        collarCoverComposite_longitude_period R hR f 0)) e = e) :
    ∃ lift : C(collarSourceOpen R, T), projection ∘ lift = f := by
  let F := collarCoverComposite R hR f
  obtain ⟨Q, hQ, _⟩ := hp.existsUnique_continuousMap_lifts F 0 e.val e.property
  have hpoint : (⟨Q 0, congrFun hQ.2 0⟩ : projection ⁻¹' {F 0}) = e :=
    Subtype.ext hQ.1
  have hM : Function.Periodic Q collarMeridianDeck :=
    covering_lift_periodic_of_straight_monodromy_fixed hp F Q hQ.2 collarMeridianDeck
      (collarCoverComposite_meridian_period R hR f) (by rw [hpoint]; exact hmu)
  have hL : Function.Periodic Q collarLongitudeDeck :=
    covering_lift_periodic_of_straight_monodromy_fixed hp F Q hQ.2 collarLongitudeDeck
      (collarCoverComposite_longitude_period R hR f) (by rw [hpoint]; exact hell)
  let hInv := collar_fiber_invariant_of_periods R hR Q hL hM
  refine ⟨collarDescendedContinuousMap R hR Q hInv, ?_⟩
  funext x
  obtain ⟨w, rfl⟩ := collarOpenCover_surjective R hR x
  change projection (collarDescendedContinuousMap R hR Q hInv (collarOpenCover R hR w)) = _
  rw [collarDescendedContinuousMap_cover]
  exact congrFun hQ.2 w

variable {ι : Type*} (K : Representative) (b : Complement K)
  (C : SimplyConnectedOpenCover (Complement K) ι)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2) (q : ι → Complement K → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
        primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- A common coboundary at the unchanged actual based deck loops gives the native collar cover lift. -/
theorem primitive_peripheral_coboundary_collar_lift
    (η : Path.Homotopic.Quotient b (collarComplementCover K 0)) (Y : su2)
    (hmu : (primitiveMonodromyCocycle C p ρ q hshift - coboundaryCocycle ρ Y)
      (collarBasedDeckClass K b η collarMeridianDeck (by
        simpa only [zero_add, collarMeridianDeck] using collarComplementCover_meridian_period K 0)) = 0)
    (hell : (primitiveMonodromyCocycle C p ρ q hshift - coboundaryCocycle ρ Y)
      (collarBasedDeckClass K b η collarLongitudeDeck (by
        simpa only [zero_add, collarLongitudeDeck] using collarComplementCover_longitude_period K 0)) = 0) :
    ∃ lift : C(collarSourceOpen (innerRadius K), (adjointPrimitiveCore C p ρ q hshift).TotalSpace),
      (adjointPrimitiveCore C p ρ q hshift).proj ∘ lift = collarTubeMap K := by
  let A := adjointPrimitiveCore C p ρ q hshift
  let hp := discreteBundleCovering A
  let f : C(collarSourceOpen (innerRadius K), Complement K) :=
    ⟨collarTubeMap K, (collarTubeMap_contMDiff K).continuous⟩
  let F := collarCoverComposite (innerRadius K) (innerRadius_pos K) f
  let e := discreteFiberPoint A b
    (adjointLinear (show SU2 from representationBaseFrame C p ρ) (-Y))
  let mu := straightPeriodClass F collarMeridianDeck (by
    simpa only [zero_add] using
      (collarCoverComposite_meridian_period (innerRadius K) (innerRadius_pos K) f 0))
  let ell := straightPeriodClass F collarLongitudeDeck (by
    simpa only [zero_add] using
      (collarCoverComposite_longitude_period (innerRadius K) (innerRadius_pos K) f 0))
  have hmuFixed : hp.monodromy ((η.trans mu).trans η.symm) e = e :=
    primitive_cover_fixed_of_framed_value C p ρ q hshift (-Y) _
      (primitive_framed_fixed_of_coboundary_value C p ρ q hshift Y _ hmu)
  have hellFixed : hp.monodromy ((η.trans ell).trans η.symm) e = e :=
    primitive_cover_fixed_of_framed_value C p ρ q hshift (-Y) _
      (primitive_framed_fixed_of_coboundary_value C p ρ q hshift Y _ hell)
  have hmuAt := covering_monodromy_unwhisker_fixed hp η mu e hmuFixed
  have hellAt := covering_monodromy_unwhisker_fixed hp η ell e hellFixed
  obtain ⟨lift, hlift⟩ := exists_collar_lift_of_peripheral_fixed hp
    (innerRadius K) (innerRadius_pos K) f (hp.monodromy η e) hmuAt hellAt
  exact ⟨lift, hlift⟩

end KnotHolonomy.Handoff20261011.BirthPeripheralCollarLift
