import CT04ActualOriginalWRegularPointInjection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalWAllPointInjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology







open Metric KnotHolonomy.Unknotting.KnotType
open NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRegularDensity
open CT04ActualOriginalWRegularPointInjection

section ChartSupport
variable {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Literal identity on the ambient type, with only the support changed. -/
def nativeSupportRestrict (n : ℕ) {Y : Type} [TopologicalSpace Y] {K L : Set Y}
    (h : L ⊆ K) :=
  integralRelativeHomologyMap n (ContinuousMap.id Y)
    (show MapsTo (ContinuousMap.id Y) Kᶜ Lᶜ from fun _ ha hb => ha (h hb))

/-- A single genuine compact chart ball detects its entire relative support
group at each of its physical points, irrespective of exceptional geometry. -/
theorem ambientClosedBallSupportPoint_bijective (n : ℕ)
    (e : OpenPartialHomeomorph X E) (c : E) (r : ℝ) (inside : closedBall c r ⊆ e.target)
    (p : X) (hp : p ∈ e.symm '' closedBall c r) :
    Bijective (nativeSupportRestrict n (singleton_subset_iff.mpr hp)) := by
  let K := closedBall c r
  have hc : IsCompact K := isCompact_closedBall c r
  have hp' : e p ∈ K := by
    rcases hp with ⟨q,hq,rfl⟩
    exact (e.right_inv (inside hq)).symm ▸ hq
  have hs : StarConvex ℝ (e p) K := (convex_closedBall c r).starConvex hp'
  have hbound : Bornology.IsBounded K := isBounded_closedBall
  let m := integralBoundedStarConvexLocalHomologyIso n hp' hs hbound
  have hm : Bijective (nativeSupportRestrict n (singleton_subset_iff.mpr hp')) := by
    change Bijective (integralRelativeHomologyMap n (ContinuousMap.id _) _)
    rw [←integralBoundedStarConvexLocalHomologyIso_hom n hp' hs hbound]
    exact m.toLinearEquiv.bijective
  let A := integralRelativeHomologyOpenPartialHomeomorphIso n e K hc inside
  have ps : p ∈ e.source := by
    rcases hp with ⟨q,hq,rfl⟩
    exact e.map_target (inside hq)
  let B := integralLocalHomologyOpenPartialHomeomorphIso n e p ps
  have compat (u : _) :
      B.toLinearEquiv (nativeSupportRestrict n (singleton_subset_iff.mpr hp) u) =
        nativeSupportRestrict n (singleton_subset_iff.mpr hp') (A.toLinearEquiv u) :=
    DFunLike.congr_fun (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction
      n e K hc inside p hp) u
  constructor
  · intro a b hab
    exact A.toLinearEquiv.injective (hm.1 ((compat a).symm.trans
      ((congrArg B.toLinearEquiv hab).trans (compat b))))
  · intro b
    obtain ⟨u,hu⟩ := hm.2 (B.toLinearEquiv b)
    obtain ⟨a,ha⟩ := A.toLinearEquiv.surjective u
    exact ⟨a,B.toLinearEquiv.injective ((compat a).trans
      ((congrArg (nativeSupportRestrict n (singleton_subset_iff.mpr hp')) ha).trans hu))⟩
end ChartSupport

variable {K : Representative} (d : ImmersedDisk K)
local notation "W" => GlobalBlowup d
local notation "J" => OriginalBoundary d

/-- Injection of original W top-relative H4 at every unchanged genuine
intrinsic interior point, including exceptional ones. Density is only used
inside one actual compact chart support ball; the target point is fixed. -/
theorem actual_CT04_original_W_any_point_restriction_injective
    (q : W) (hq : q ∉ J) :
    Injective (integralRelativeHomologyMap 4 (ContinuousMap.id W)
      (originalWBoundaryPointMaps d q hq)) := by
  have hi : (𝓡∂ 4).IsInteriorPoint q :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mpr hq
  obtain ⟨a,ha⟩ := actualOriginalAmbientInteriorCharts_cover d q hi
  let e := actualOriginalAmbientInteriorChart d a
  have qe : q ∈ e.source := ha
  let Wint : Set W := Jᶜ
  have oW : IsOpen Wint :=
    ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := W) (by simp)).isOpen_compl
  let T : Set E4 := e.target ∩ e.symm ⁻¹' Wint
  have oT : IsOpen T := e.symm.isOpen_inter_preimage oW
  have eqT : e q ∈ T := ⟨e.map_source qe,by
    change e.symm (e q) ∈ Wint
    rw [e.left_inv qe]
    exact hq⟩
  obtain ⟨r,hr,rT⟩ := Metric.isOpen_iff.mp oT (e q) eqT
  have hp : 0 < r/2 := by linarith
  let L : Set E4 := closedBall (e q) (r/2)
  have Lsub : L ⊆ T := (Metric.closedBall_subset_ball (by linarith)).trans rT
  have Ltarget : L ⊆ e.target := fun _ h => (Lsub h).1
  let B : Set W := e.symm '' L
  have BI : B ⊆ Wint := by
    rintro _ ⟨z,hz,rfl⟩
    exact (Lsub hz).2
  have qB : q ∈ B := ⟨e q,mem_closedBall_self hp.le,e.left_inv qe⟩
  let O : Set W := e.source ∩ e ⁻¹' ball (e q) (r/2)
  have oO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have nO : O.Nonempty := ⟨q,qe,mem_ball_self hp⟩
  obtain ⟨p,hpO,hpreg⟩ := (actualGlobalRegularSource_dense d).inter_open_nonempty O oO nO
  have pB : p ∈ B :=
    ⟨e p,ball_subset_closedBall hpO.2,e.left_inv hpO.1⟩
  have hip : p ∉ J := BI pB
  have hrp : globalBlowdown d p ∉ doubleImages d.map := hpreg
  have injp := actual_CT04_original_W_regular_point_restriction_injective d p hip hrp
  have injBall := (ambientClosedBallSupportPoint_bijective 4 e (e q) (r/2)
    Ltarget q qB).injective
  let sb : MapsTo (ContinuousMap.id W) J Bᶜ := fun _ h hb => BI hb h
  let f := integralRelativeHomologyMap 4 (ContinuousMap.id W) sb
  have comp (w : W) (hw : w ∈ B) (hwI : w ∉ J) :
      (nativeSupportRestrict 4 (singleton_subset_iff.mpr hw)).comp f =
        integralRelativeHomologyMap 4 (ContinuousMap.id W) (originalWBoundaryPointMaps d w hwI) := by
    have hBP : MapsTo (ContinuousMap.id W) Bᶜ ({w}:Set W)ᶜ :=
      fun _ h h' => h ((singleton_subset_iff.mpr hw) h')
    exact (integralRelativeHomologyMap_comp 4 (ContinuousMap.id W)
      (ContinuousMap.id W) sb hBP).symm
  intro u v huv
  have near : nativeSupportRestrict 4 (singleton_subset_iff.mpr qB) (f u) =
      nativeSupportRestrict 4 (singleton_subset_iff.mpr qB) (f v) :=
    (DFunLike.congr_fun (comp q qB hq) u).trans
      (huv.trans (DFunLike.congr_fun (comp q qB hq) v).symm)
  have con := congrArg (nativeSupportRestrict 4 (singleton_subset_iff.mpr pB)) (injBall near)
  exact injp ((DFunLike.congr_fun (comp p pB hip) u).symm.trans
    (con.trans (DFunLike.congr_fun (comp p pB hip) v)))

#print axioms ambientClosedBallSupportPoint_bijective
#print axioms actual_CT04_original_W_any_point_restriction_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalWAllPointInjection
