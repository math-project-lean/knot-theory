import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SurfaceTypedPositiveOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalTwoPhysicalFiniteReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualSigmaConsumesOriginalPositiveStars
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
open GC02 GC03
local notation "I2" => 𝓡 2

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC11 GC05 GC07
open DifferentialGeometry.Topology
theorem actualSigma_original_positive_finite_cover (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    :
    let g := S.completion
    let Y := OriginalSigma x d g
    letI := originalSigmaChartedSpace x d g
    letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
    letI := originalSigma_compact x d g
    letI := originalSigmaHausdorff x d g
    let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
    let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
    ∃ O : SmoothOrientation (n:=2) Y, (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d g (actualGP01 x d n S) q w) ∧
    ∀ (K : Set Y), IsCompact K → ∀ (U V : K → Set Y),
      (∀ p,IsOpen (U p)) → (∀ p,IsOpen (V p)) → (∀ p : K,p.val ∈ U p ∩ V p) →
    ∃ (P : (p : K) → ClosedNativePatch I2 D.metric (ordinaryManifoldChart e p.val) p.val) (a : Finset K),
      let T := ⋃ p ∈ a,(P p).carrier
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p ∩ V p) ∧ K ⊆ interior T ∧ IsCompact T ∧
      PD05.TwoFiniteGeometry (PD06.surfacePointChart O) (fun p => (P p).carrier) ∧
      PD05.allPointRestrictionInjective 2 T ∧
      ∃! z : PD05.supportH 2 T,PD05.positiveReadback 2 (PD05.trueTwoPointOrientation (PD06.surfacePointChart O) (PD06.surfacePointChart_source O)) z := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
  let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
  dsimp only
  obtain ⟨O,ray,R,work⟩ := actualSigma_original_typed_stars x d n S
  classical
  refine ⟨O,ray,?_⟩
  intro K kc U V uo vo pt
  obtain ⟨P,a,fit,cover,cp,charts⟩ := work K kc U V uo vo pt
  have geom : PD05.TwoFiniteGeometry (PD06.surfacePointChart O) (fun p => (P p).carrier) := by
    intro b bn tne
    obtain ⟨i,hi⟩ := bn
    let Z := (⋂ k ∈ (b : Set K),(P k).carrier) ∩ (univ : Set Y)
    have eq : PD05.closedStarIntersection (fun p => (P p).carrier) b = Z := by
      ext y;simp [PD05.closedStarIntersection,Z]
    rw [eq] at tne
    obtain ⟨q,hq⟩ := tne
    obtain ⟨Φ,ins,val,star,pos⟩ := charts univ rfl (b : Set K) i hi q hq
    refine ⟨Φ.toOpenPartialHomeomorph,?_⟩
    change PD05.closedStarIntersection _ b ⊆ _ ∧ _ ∧ _
    rw [eq]
    refine ⟨ins,star,?_⟩
    intro p hp
    exact PD06.typed_surface_positive_overlap O i.val p Φ ((P i).location (mem_iInter₂.mp hp.1 i hi)).1.1 (ins hp) _ val (pos p hp)
  have pos := PD05.originalTwoPhysicalFinitePositive (PD06.surfacePointChart O) (PD06.surfacePointChart_source O)
    (fun p => (P p).carrier) (fun p => (P p).carrier_compact) geom a
  exact ⟨P,a,fit,cover,cp,geom,pos.2⟩
#print axioms actualSigma_original_positive_finite_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
