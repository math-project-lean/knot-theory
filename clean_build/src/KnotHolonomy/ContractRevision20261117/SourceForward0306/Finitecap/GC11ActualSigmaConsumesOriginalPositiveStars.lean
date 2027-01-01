import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalSigmaWithoutOrientationPremise
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CanonicalTypedStars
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
theorem actualSigma_original_typed_stars (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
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
    ∃ R : Y → V2 →L[ℝ] V2, ∀ (K : Set Y), IsCompact K → ∀ (U V : K → Set Y),
      (∀ p,IsOpen (U p)) → (∀ p,IsOpen (V p)) → (∀ p : K,p.val ∈ U p ∩ V p) →
    ∃ (P : (p : K) → ClosedNativePatch I2 D.metric (ordinaryManifoldChart e p.val) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p ∩ V p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ T : Set Y, T = univ → ∀ J : Set K, ∀ j ∈ J, let Z := (⋂ k ∈ J,(P k).carrier) ∩ T
      ∀ q ∈ Z,
        let c :=  ordinaryManifoldChart e j.val
        let A := fderiv ℝ (fun v : Coord 2 => ((P j).B.chart (c.chart q,v)).2) 0
        let H := fun u : V2 => R j.val (e.symm (A (normalLog (P j).B (c.chart q) (e u))))
        ∃ Φ : PartialDiffeomorph I2 I2 Y V2 ∞, Z ⊆ Φ.source ∧
          (∀ y,Φ y = H (chartAt V2 j.val y)) ∧ StarConvex ℝ 0 (Φ '' Z) ∧
          ∀ y ∈ Z, 0 < (fderiv ℝ H (chartAt V2 j.val y)).det * GC11.physicalSurfaceChartCoefficient O j.val y := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
  let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
  dsimp only
  obtain ⟨O,ray,_,_,R,rr,cert⟩ := actualSigma_GC11Data_original x d n S
  refine ⟨O,ray,R,?_⟩
  intro K kc U V uo vo pt
  have rn : ∀ p,(R p).det ≠ 0 := by
    intro p
    rcases rr p with h|h
    · rw [h]; simp [ContinuousLinearMap.det]
    · rw [h,GC11.sigmaReferenceReflection_det]; norm_num
  obtain ⟨P,a,fit,ki,cp,stars⟩ := GC11.canonical_typed_positive_stars cert D.metric_smooth D.metric_symm D.metric_pos rn K kc (subset_univ _) U V uo vo pt
  exact ⟨P,a,fit,ki,cp,fun T ht => stars T (Or.inl ht)⟩
#print axioms actualSigma_original_typed_stars
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
