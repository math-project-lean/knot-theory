import CT09ActualCapResidualBounds
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SignedActualResidualPrism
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
open EndpointIndexContracts

private theorem push_comp {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (f : C(A,B)) (g : C(B,Y)) (i : ℕ) (c : (chains A).X i) :
    (push (g.comp f)).f i c = (push g).f i ((push f).f i c) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) c

private theorem boundary_push {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    (f : C(A,Y)) (v : (chains A).X 2) :
    (chains Y).d 2 1 ((push f).f 2 v) = (push f).f 1 ((chains A).d 2 1 v) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) v

/-- Cancel the two prism boundary terms for the same restricted homotopy, with
Mathlib's f₀−f₁ sign. The actual positive endpoint term has coefficient +1. -/
theorem actual_CT09_signed_same_prism_difference {J U X : Type}
    [TopologicalSpace J] [TopologicalSpace U] [TopologicalSpace X]
    (a : C(J,U)) (f₀ f₁ : C(U,X)) (g₀ g₁ : C(J,X))
    (H : TopCat.Homotopy (TopCat.ofHom f₀) (TopCat.ofHom f₁))
    (K : TopCat.Homotopy (TopCat.ofHom g₀) (TopCat.ofHom g₁))
    (hs : ∀ (u : unitInterval) (b : J), H (u,a b) = K (u,b))
    (r : (chains U).X 2) (eW : (chains J).X 2) (c : (chains X).X 2) (v : (chains X).X 3)
    (hDr : (chains U).d 2 1 r = (push a).f 1 ((chains J).d 2 1 eW))
    (hEq : (push f₁).f 2 r = c + (chains X).d 3 2 v + (push g₁).f 2 eW) :
    ∃ b : (chains X).X 3, (push f₀).f 2 r = c + (chains X).d 3 2 b + (push g₀).f 2 eW := by
  let L := H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  let P := K.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 2
  have k := P.comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h k
  have hh := ConcreteCategory.congr_hom h r
  have kk := ConcreteCategory.congr_hom k eW
  change (push f₀).f 2 r =
    (L.hom 1 2) ((chains U).d 2 1 r) + (chains X).d 3 2 ((L.hom 2 3) r) +
      (push f₁).f 2 r at hh
  change (push g₀).f 2 eW =
    (P.hom 1 2) ((chains J).d 2 1 eW) + (chains X).d 3 2 ((P.hom 2 3) eW) +
      (push g₁).f 2 eW at kk
  have pp := ConcreteCategory.congr_hom
    (actual_CT09_prism_restriction a f₀ f₁ g₀ g₁ H K hs 1 2) ((chains J).d 2 1 eW)
  change (L.hom 1 2) ((push a).f 1 ((chains J).d 2 1 eW)) =
    (P.hom 1 2) ((chains J).d 2 1 eW) at pp
  refine ⟨v + (L.hom 2 3) r - (P.hom 2 3) eW,?_⟩
  change _ = c + ((chains X).d 3 2).hom (_ + _ - _) + _
  rw [map_sub,map_add,hh,hDr,pp,hEq,kk]
  abel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d

def actualCT09WInX :
    let := actualAmbientTopology x d G
    C(W,X) := by
  let := actualAmbientTopology x d G
  exact (singularSubspaceInclusion U).comp (actual_CT01_retained_W_inclusion x d G)

def actualCT09PositiveBoundaryInX (t : T) :
    let := actualAmbientTopology x d G
    C(J,X) := by
  let := actualAmbientTopology x d G
  exact (singularSubspaceInclusion U).comp (actualCT09PositiveRetainedBoundary x d G t)

/-- Once the signed same-prism identity is read on the retained chain, the
actual selected CT08 closed chain differs from the unchanged original chosen
h_s cycle by the boundary of a concrete sum, using literal cap H₂=0. -/
theorem actual_CT09_closed_signed_residual_from_prism
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface)
    (t : T) (r : (chains R).X 2)
    (inc : (chains physicalIncomingDisk).X 2) (out : (chains Out).X 2)
    (eW : (chains J).X 2)
    (hCW : (chains W).d 2 1 (Classical.choose hs) = 0) :
    let := actualAmbientTopology x d G
    let Z := (push (retainedMap x d G)).f 2 r +
      (push (incomingMap x d G)).f 2 inc - (push (physicalCapMap x d G)).f 2 out
    (chains Y).d 2 1 Z = 0 →
    (∃ b : (chains X).X 3,
      (push ((actualCT09SigmaInX x d G).comp (retainedMap x d G))).f 2 r =
        (push (actualCT09WInX x d G)).f 2 (Classical.choose hs) +
          (chains X).d 3 2 b + (push (actualCT09PositiveBoundaryInX x d G t)).f 2 eW) →
    ∃ bTotal : (chains X).X 3,
      (push (actualCT09SigmaInX x d G)).f 2 Z =
        (push (actualCT09WInX x d G)).f 2 (Classical.choose hs) +
        (chains X).d 3 2 bTotal := by
  let := actualAmbientTopology x d G
  intro _ Z hZ hP
  obtain ⟨b,hb⟩ := hP
  obtain ⟨i,o,hi,ho⟩ := actual_CT09_original_cap_fill_maps_factor x d G
  obtain ⟨j,hj⟩ := actual_CT09_positive_boundary_posts_in_caps x d G t
  let v := singularSubspaceInclusion V
  let s := actualCT09SigmaInX x d G
  let m := actualCT09WInX x d G
  have hJ : v.comp j = actualCT09PositiveBoundaryInX x d G t := by
    apply ContinuousMap.ext
    exact hj
  let e : (chains ↥V).X 2 := (push j).f 2 eW + (push i).f 2 inc - (push o).f 2 out
  have eq : (push s).f 2 Z =
      (push m).f 2 (Classical.choose hs) + (chains X).d 3 2 b + (push v).f 2 e := by
    change ((push s).f 2).hom (_ + _ - _) = _ + _ + ((push v).f 2).hom (_ + _ - _)
    rw [map_sub,map_add,map_sub,map_add]
    change (push s).f 2 ((push (retainedMap x d G)).f 2 r) +
      (push s).f 2 ((push (incomingMap x d G)).f 2 inc) -
      (push s).f 2 ((push (physicalCapMap x d G)).f 2 out) =
      (push m).f 2 (Classical.choose hs) + (chains X).d 3 2 b +
        ((push v).f 2 ((push j).f 2 eW) + (push v).f 2 ((push i).f 2 inc) -
          (push v).f 2 ((push o).f 2 out))
    rw [← push_comp _ s, ← push_comp _ s, ← push_comp _ s,
      ← push_comp _ v, ← push_comp _ v, ← push_comp _ v, hi, ho, hJ, hb]
    abel
  have dZ : (chains X).d 2 1 ((push s).f 2 Z) = 0 := by
    rw [boundary_push,hZ,map_zero]
  have dc : (chains X).d 2 1 ((push m).f 2 (Classical.choose hs)) = 0 := by
    rw [boundary_push,hCW,map_zero]
  have db : (chains X).d 2 1 ((chains X).d 3 2 b) = 0 :=
    ConcreteCategory.congr_hom ((chains X).d_comp_d 3 2 1) b
  have de : (chains X).d 2 1 ((push v).f 2 e) = 0 := by
    rw [eq] at dZ
    change ((chains X).d 2 1).hom (_ + _ + _) = 0 at dZ
    rw [map_add,map_add,dc,db,zero_add,zero_add] at dZ
    exact dZ
  obtain ⟨B,hB⟩ := actual_CT09_closed_ambient_cap_residual_bounds x d G e de
  have dB := ConcreteCategory.congr_hom ((push v).comm 3 2) B
  change (chains X).d 3 2 ((push v).f 3 B) = (push v).f 2 ((chains ↥V).d 3 2 B) at dB
  rw [hB] at dB
  refine ⟨b + (push v).f 3 B,?_⟩
  change (push s).f 2 Z = (push m).f 2 (Classical.choose hs) + ((chains X).d 3 2).hom (_ + _)
  rw [map_add,dB,eq]
  abel

#print RepresentsH2
#print axioms actual_CT09_signed_same_prism_difference
#print axioms actual_CT09_closed_signed_residual_from_prism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09SignedActualResidualPrism
