import P037GlobalMetricTransport
import P037ActualCylinderMetrics
import P037OriginalBoundaryActions
import P037OutgoingDeckSmooth
import P037IncomingCapSmoothAction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037DeckMetric
open P037GlobalMetric P037MetricGluing P037OriginalFlat
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback

section Pullback
variable {M N E F H K : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace H M] [ChartedSpace K N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)

/-- Restriction through an actual equivariant smooth map inherits the
original metric isometry in both tangent slots. -/

theorem pullback_isometry (P : M → N) (hP : ContMDiff I J ∞ P)
    (f : M → M) (hf : ContMDiff I I ∞ f)
    (F₀ : N → N) (hF : ContMDiff J J ∞ F₀)
    (commutes : ∀ p, P (f p) = F₀ (P p))
    (g : N → F →L[ℝ] F →L[ℝ] ℝ)
    (preserves : ∀ p v w, g (F₀ p) (mfderiv J J F₀ p v) (mfderiv J J F₀ p w) = g p v w)
    (p : M) (v w : E) :
    smoothTensorPullback I J P g (f p) (mfderiv I I f p v) (mfderiv I I f p w) =
      smoothTensorPullback I J P g p v w := by
  have he : P ∘ f =ᶠ[𝓝 p] F₀ ∘ P := Filter.Eventually.of_forall commutes
  have hd := he.mfderiv_eq (I := I) (I' := J)
  change (mfderiv I J (P ∘ f) p : E →L[ℝ] F) = mfderiv I J (F₀ ∘ P) p at hd
  rw [mfderiv_comp p ((hP _).mdifferentiableAt (by simp)) ((hf p).mdifferentiableAt (by simp)),
    mfderiv_comp p ((hF _).mdifferentiableAt (by simp)) ((hP p).mdifferentiableAt (by simp))] at hd
  have hs (a : E) : mfderiv I J P (f p) (mfderiv I I f p a) =
      mfderiv J J F₀ (P p) (mfderiv I J P p a) := congrArg (fun D => D a) hd
  change g (P (f p)) (mfderiv I J P (f p) (mfderiv I I f p v))
    (mfderiv I J P (f p) (mfderiv I I f p w)) = _
  erw [commutes p,hs v,hs w]
  exact preserves (P p) _ _
end Pullback

section Product
variable {Y T E H : Type*} [TopologicalSpace Y] [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H Y] [ChartedSpace ℝ T]
  (I : ModelWithCorners ℝ E H)

theorem product_isometry
    (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (f : Y → Y) (hf : ContMDiff I I ∞ f)
    (preserves : ∀ p v w, g (f p) (mfderiv I I f p v) (mfderiv I I f p w) = g p v w)
    (G : Y × T → (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
    (hG : ∀ p v w, G p v w = g p.1 v.1 w.1 + v.2*w.2)
    (p : Y × T) (v w : E × ℝ) :
    G (Prod.map f id p)
      (mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (Prod.map f (id : T → T)) p v)
      (mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (Prod.map f (id : T → T)) p w) = G p v w := by
  have hd (a : E × ℝ) :
      mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)) (Prod.map f (id : T → T)) p a =
        (mfderiv I I f p.1 a.1,a.2) := by
    rw [mfderiv_prodMap ((hf p.1).mdifferentiableAt (by simp)) mdifferentiableAt_id,mfderiv_id]
    rfl
  rw [hd v,hd w,hG,hG]
  exact congrArg (fun a : ℝ => a+v.2*w.2) (preserves p.1 v.1 w.1)
end Product

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceCapFullDiskTransition
open SourceOpenCollarGluing SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG25Canonical
open P037ActualNative GG39bActualDeck
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]


theorem incoming_boundary_generator (y : UnitS3) (v w : EuclideanSpace ℝ (Fin 3)) :
    incomingNativeBoundaryTensor x d S hn (incomingPositive n y)
      (mfderiv (𝓡 3) (𝓡 3) (incomingPositive n) y v)
      (mfderiv (𝓡 3) (𝓡 3) (incomingPositive n) y w) =
      incomingNativeBoundaryTensor x d S hn y v w := by
  rw [incomingNativeBoundaryTensor_eq_pullback]
  apply pullback_isometry (𝓡 3) (𝓡 4) (incomingBoundarySlice x d)
    (incomingBoundarySlice_smooth x d) (incomingPositive n) (incomingPositive_smooth n)
    (incomingMetricDeck n 1) (incomingMetricDeck n 1).contMDiff
  · intro p
    exact incomingNativeProductRotation_cap x d (deckCircle n 1) (p,incomingBoundaryReferenceTime x d)
  · exact incomingGlobalTensor_deck_metric x d S hn 1

section Outgoing
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "J" => 𝓘(ℝ,BoundaryCoord)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)


theorem outgoing_boundary_generator (y : OutgoingBoundary x d n) (v w : BoundaryCoord) :
    outgoingBoundaryMetric x d n hn B.g (outgoingPositive x d n hn y)
      (mfderiv J J (outgoingPositive x d n hn) y v)
      (mfderiv J J (outgoingPositive x d n hn) y w) =
      outgoingBoundaryMetric x d n hn B.g y v w := by
  rw [outgoingBoundaryMetric_pullback]
  exact pullback_isometry J K (fun y : OutgoingBoundary x d n => y.val.1)
    (outgoingBoundaryCapInclusion_smooth x d n (NeZero.pos n))
    (outgoingPositive x d n hn) (outgoingPositive_smooth x d n (NeZero.pos n))
    (capFilledPositiveDeck x d n) (capFilledPositiveDeck_smooth x d n (NeZero.pos n))
    (outgoingPositive_cap x d n hn) B.g B.physical.2.2.2.1 y v w


theorem outgoing_cap_generator (p : nativeAuxCapInterior x d n) (v w : E4) :
    P037OutgoingMetric.capMetric x d n hn S anchor B (outgoingActualPositiveDeckInterior x d n p)
      (mfderiv K K (outgoingActualPositiveDeckInterior x d n) p v)
      (mfderiv K K (outgoingActualPositiveDeckInterior x d n) p w) =
      P037OutgoingMetric.capMetric x d n hn S anchor B p v w := by
  let f := outgoingActualPositiveDeckInterior x d n
  let F := capFilledPositiveDeck x d n
  let inc : nativeAuxCapInterior x d n → CapFilledCarrier x d n := Subtype.val
  have he : inc ∘ f =ᶠ[𝓝 p] F ∘ inc := Filter.Eventually.of_forall (fun _ => rfl)
  have hd := he.mfderiv_eq (I := K) (I' := K)
  change (mfderiv K K (inc ∘ f) p : E4 →L[ℝ] E4) = mfderiv K K (F ∘ inc) p at hd
  rw [mfderiv_comp p
      (((contMDiff_subtype_val (I := K) (n := ∞) (U := nativeAuxCapInterior x d n)) (f p)).mdifferentiableAt (by simp))
      (((P037OutgoingDeck.capDeck_smooth x d n) p).mdifferentiableAt (by simp)),
    mfderiv_comp p
      (((capFilledPositiveDeck_smooth x d n (NeZero.pos n)) p.val).mdifferentiableAt (by simp))
      (((contMDiff_subtype_val (I := K) (n := ∞) (U := nativeAuxCapInterior x d n)) p).mdifferentiableAt (by simp))] at hd
  change (mfderiv K K inc (f p) : E4 →L[ℝ] E4).comp (mfderiv K K f p) =
    (mfderiv K K F p.val).comp (mfderiv K K inc p) at hd
  erw [GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hd
  change (mfderiv K K f p : E4 →L[ℝ] E4) = mfderiv K K F p.val at hd
  change B.g (F p.val) (mfderiv K K f p v) (mfderiv K K f p w) = B.g p.val v w
  erw [hd]
  exact B.physical.2.2.2.1 p.val v w


theorem outgoing_tail_generator (p : OutgoingBoundary x d n × gg40SignedTailTime B.gamma)
    (v w : Model) :
    P037OutgoingMetric.tailMetric x d n hn S anchor B (P037OutgoingDeck.shortTailDeck x d n hn S anchor B p)
      (mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
        (P037OutgoingDeck.shortTailDeck x d n hn S anchor B) p v)
      (mfderiv OutgoingNativeProductModel OutgoingNativeProductModel
        (P037OutgoingDeck.shortTailDeck x d n hn S anchor B) p w) =
      P037OutgoingMetric.tailMetric x d n hn S anchor B p v w := by
  exact product_isometry J (outgoingBoundaryMetric x d n hn B.g)
    (outgoingPositive x d n hn) (outgoingPositive_smooth x d n (NeZero.pos n))
    (outgoing_boundary_generator x d n hn S anchor B)
    (P037OutgoingMetric.tailMetric x d n hn S anchor B) (fun _ _ _ => rfl) p v w


theorem outgoing_cylinder_generator (p : OutgoingCylinder x d n) (v w : Model) :
    realProductForm (outgoingBoundaryMetric x d n hn B.g (outgoingCylinderPositive x d n hn p).1)
      (mfderiv OutgoingNativeProductModel OutgoingNativeProductModel (outgoingCylinderPositive x d n hn) p v)
      (mfderiv OutgoingNativeProductModel OutgoingNativeProductModel (outgoingCylinderPositive x d n hn) p w) =
      realProductForm (outgoingBoundaryMetric x d n hn B.g p.1) v w :=
  product_isometry J (outgoingBoundaryMetric x d n hn B.g)
    (outgoingPositive x d n hn) (outgoingPositive_smooth x d n (NeZero.pos n))
    (outgoing_boundary_generator x d n hn S anchor B)
    (fun q : OutgoingCylinder x d n => realProductForm (outgoingBoundaryMetric x d n hn B.g q.1))
    (fun _ _ _ => rfl) p v w
end Outgoing


theorem incoming_cap_generator (p : incomingCapBall) (v w : E4) :
    P037IncomingMetric.capMetric x d n hn S (incomingMetricDeck n 1 p)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck n 1) p v)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck n 1) p w) =
      P037IncomingMetric.capMetric x d n hn S p v w :=
  incomingGlobalTensor_deck_metric x d S hn 1 p v w


theorem incoming_tail_generator (p : P037IncomingShort.ShortTail B.gamma)
    (v w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    P037IncomingMetric.tailMetric x d n hn S anchor B
      (P037IncomingGeometry.shortTailRotation B.gamma (deckCircle n 1) p)
      (mfderiv SphereTimeModel SphereTimeModel
        (P037IncomingGeometry.shortTailRotation B.gamma (deckCircle n 1)) p v)
      (mfderiv SphereTimeModel SphereTimeModel
        (P037IncomingGeometry.shortTailRotation B.gamma (deckCircle n 1)) p w) =
      P037IncomingMetric.tailMetric x d n hn S anchor B p v w :=
  product_isometry (𝓡 3) (incomingNativeBoundaryTensor x d S hn)
    (incomingPositive n) (incomingPositive_smooth n) (incoming_boundary_generator x d n hn S)
    (P037IncomingMetric.tailMetric x d n hn S anchor B) (fun _ _ _ => rfl) p v w


theorem incoming_cylinder_generator (p : IncomingCylinder)
    (v w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    realProductForm (incomingNativeBoundaryTensor x d S hn (incomingCylinderPositive n p).1)
      (mfderiv SphereTimeModel SphereTimeModel (incomingCylinderPositive n) p v)
      (mfderiv SphereTimeModel SphereTimeModel (incomingCylinderPositive n) p w) =
      realProductForm (incomingNativeBoundaryTensor x d S hn p.1) v w :=
  product_isometry (𝓡 3) (incomingNativeBoundaryTensor x d S hn)
    (incomingPositive n) (incomingPositive_smooth n) (incoming_boundary_generator x d n hn S)
    (fun q : IncomingCylinder => realProductForm (incomingNativeBoundaryTensor x d S hn q.1))
    (fun _ _ _ => rfl) p v w

#print axioms incoming_boundary_generator
#print axioms outgoing_boundary_generator
#print axioms outgoing_cap_generator
#print axioms outgoing_tail_generator
#print axioms incoming_tail_generator
#print axioms outgoing_cylinder_generator
#print axioms incoming_cylinder_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037DeckMetric
