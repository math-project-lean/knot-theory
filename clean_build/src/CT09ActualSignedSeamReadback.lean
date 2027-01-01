import CT09ActualBoundaryCancel
import Mathlib.Topology.Category.TopCat.EpiMono
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Manifold DifferentialGeometry.Topology
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualSignedSeamReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01LiteralRetainedW CT01CurrentAmbientRetainedOpenSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "R" => originalSurfacePortion x d G
local notation "W" => GlobalBlowup d.disk
local notation "T" => capAttachmentTimeOpen x d
local notation "J" => AmbientBoundary d.disk


open CT09RetainedCappingBoundary CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open EndpointIndexContracts


open CategoryTheory.Limits

private theorem push_injective_of_injective {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A,B)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((push f).f n) := by
  let : Mono (TopCat.ofHom f) := (TopCat.mono_iff_injective _).2 hf
  let F := TopCat.toSSet.map (TopCat.ofHom f)
  let : Mono F := Functor.map_mono _ _
  apply (ModuleCat.mono_iff_injective _).1
  change Mono ((SSet.chainComplexMap F (ModuleCat.of ℤ (ULift.{0} ℤ))).f n)
  change Mono ((sigmaConst.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (F.app _))
  infer_instance

open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulusPrism
open CT01OriginalIncomingExactSeamFill CT01OriginalClockPrismLocalization

local notation "Y" => OriginalSigma x d G

/-- The given CT08 posted boundary is the same retained seam before posting,
and its unchanged collapse to W factors through the literal boundary. -/
theorem actual_CT09_CT08_signed_boundary_on_W (t : T) (r : (chains R).X 2)
    (a b : (chains Circle).X 1)
    (h : (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 r) =
      (push ((incomingMap x d G).comp (originalIncomingAngleSeam x d t))).f 1 a +
      (push ((physicalCapMap x d G).comp (outgoingSeam x d G t))).f 1 b) :
    let iTop := (exactCT08IncomingClock x d G t).comp (prismEnd 1)
    let oTop := (outgoingOriginalCylinder x d G t).comp (prismEnd 1)
    (chains R).d 2 1 r = (push iTop).f 1 a + (push oTop).f 1 b ∧
    ∃ (i o : C(Circle,J)),
      (∀ θ, i θ = boundarySurfaceMap d.disk (innerSourceBoundary d.disk θ)) ∧
      (∀ θ, o θ = boundarySurfaceMap d.disk (outerSourceBoundary d.disk θ)) ∧
      (push (actualCT09RetainedToW x d G)).f 1 ((chains R).d 2 1 r) =
        (push (singularSubspaceInclusion (J : Set W))).f 1
          ((push i).f 1 a + (push o).f 1 b) := by
  intro iTop oTop
  let F := retainedMap x d G
  let K := actualCT09RetainedToW x d G
  let j := singularSubspaceInclusion (J : Set W)
  have comp {A₀ B₀ C₀ : Type} [TopologicalSpace A₀] [TopologicalSpace B₀]
      [TopologicalSpace C₀] (f : C(A₀,B₀)) (g : C(B₀,C₀)) (c : (chains A₀).X 1) :
      (push (g.comp f)).f 1 c = (push g).f 1 ((push f).f 1 c) :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.f 1) (integralSingularChainMap_comp f g)) c
  have mI : F.comp iTop = (incomingMap x d G).comp (originalIncomingAngleSeam x d t) := by
    apply ContinuousMap.ext
    exact exactCT08IncomingClock_top_posts x d G t
  have mO : F.comp oTop = (physicalCapMap x d G).comp (outgoingSeam x d G t) := by
    apply ContinuousMap.ext
    exact exactCT08OutgoingClock_top_posts x d G t
  have dr : (chains R).d 2 1 r = (push iTop).f 1 a + (push oTop).f 1 b := by
    apply push_injective_of_injective F (retainedInDivisor_open x d G).injective 1
    have hD := ConcreteCategory.congr_hom ((push F).comm 2 1) r
    change (chains Y).d 2 1 ((push F).f 2 r) =
      (push F).f 1 ((chains R).d 2 1 r) at hD
    rw [← hD]
    change (chains Y).d 2 1 ((push F).f 2 r) =
      ((push F).f 1).hom ((push iTop).f 1 a + (push oTop).f 1 b)
    rw [map_add]
    change _ = (push F).f 1 ((push iTop).f 1 a) + (push F).f 1 ((push oTop).f 1 b)
    rw [← comp iTop F, ← comp oTop F, mI, mO]
    exact h
  have ei (θ : Circle) : K (iTop θ) = (boundarySurfaceMap d.disk (innerSourceBoundary d.disk θ)).val :=
    (actual_CT09_retained_capping_clocks_hit_W_boundary x d G t (1,θ)).1
  have eo (θ : Circle) : K (oTop θ) = (boundarySurfaceMap d.disk (outerSourceBoundary d.disk θ)).val :=
    (actual_CT09_retained_capping_clocks_hit_W_boundary x d G t (1,θ)).2
  have mi (θ : Circle) : K (iTop θ) ∈ (J : Set W) :=
    ei θ ▸ (boundarySurfaceMap d.disk (innerSourceBoundary d.disk θ)).property
  have mo (θ : Circle) : K (oTop θ) ∈ (J : Set W) :=
    eo θ ▸ (boundarySurfaceMap d.disk (outerSourceBoundary d.disk θ)).property
  let i : C(Circle,J) := ⟨fun θ => ⟨K (iTop θ),mi θ⟩,
    (K.continuous.comp iTop.continuous).subtype_mk _⟩
  let o : C(Circle,J) := ⟨fun θ => ⟨K (oTop θ),mo θ⟩,
    (K.continuous.comp oTop.continuous).subtype_mk _⟩
  refine ⟨dr,i,o,fun θ => Subtype.ext (ei θ),fun θ => Subtype.ext (eo θ),?_⟩
  change (push K).f 1 ((chains R).d 2 1 r) = (push j).f 1 _
  rw [dr]
  change ((push K).f 1).hom _ = ((push j).f 1).hom _
  rw [map_add,map_add]
  change (push K).f 1 ((push iTop).f 1 a) + (push K).f 1 ((push oTop).f 1 b) =
    (push j).f 1 ((push i).f 1 a) + (push j).f 1 ((push o).f 1 b)
  rw [← comp iTop K, ← comp oTop K, ← comp i j, ← comp o j]
  rfl

#print axioms actual_CT09_CT08_signed_boundary_on_W
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualSignedSeamReadback
