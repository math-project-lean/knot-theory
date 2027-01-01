import CT09ActualPositiveCapEndpoint
import CT01ActualIntegralWToClosedH2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualCapResidualBounds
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "Out" => outgoingParameterOpen x d
local notation "T" => capAttachmentTimeOpen x d

def actualCT09SigmaInX :
    let := actualAmbientTopology x d G
    C(Y,X) := by
  let := actualAmbientTopology x d G
  exact ⟨Subtype.val,continuous_subtype_val⟩

/-- Both original signed CT08 cap terms map into the genuine ambient caps,
without substituting other local representatives or reducing to a point. -/
theorem actual_CT09_original_cap_fill_maps_factor :
    let := actualAmbientTopology x d G
    ∃ (i : C(physicalIncomingDisk,↥V)) (o : C(Out,↥V)),
      (singularSubspaceInclusion V).comp i = (actualCT09SigmaInX x d G).comp (incomingMap x d G) ∧
      (singularSubspaceInclusion V).comp o = (actualCT09SigmaInX x d G).comp (physicalCapMap x d G) := by
  let := actualAmbientTopology x d G
  let iX := (actualCT09SigmaInX x d G).comp (incomingMap x d G)
  let oX := (actualCT09SigmaInX x d G).comp (physicalCapMap x d G)
  have hi (z : physicalIncomingDisk) : iX z ∈ V := by
    exact ⟨Sum.inr (incomingPlaneDiskHomeomorph z).val,rfl⟩
  have ho (z : Out) : oX z ∈ V := by
    exact ⟨Sum.inl (outgoingSurfaceHomeomorph x d z).val,rfl⟩
  exact ⟨⟨fun z => ⟨iX z,hi z⟩,iX.continuous.subtype_mk hi⟩,
    ⟨fun z => ⟨oX z,ho z⟩,oX.continuous.subtype_mk ho⟩,rfl,rfl⟩

/-- A literal cap-supported residual which is closed in the original X already
bounds in the literal caps. The inclusion is cancelled before applying H₂=0. -/
theorem actual_CT09_closed_ambient_cap_residual_bounds
    (e : (chains ↥V).X 2)
    (he : (chains X).d 2 1 ((push (singularSubspaceInclusion V)).f 2 e) = 0) :
    ∃ b : (chains ↥V).X 3, (chains ↥V).d 3 2 b = e := by
  let j := singularSubspaceInclusion V
  have hm := push_injective_of_injective j Subtype.val_injective 1
  have ec : (chains ↥V).d 2 1 e = 0 := by
    apply hm
    have hc := ConcreteCategory.congr_hom ((push j).comm 2 1) e
    change (chains X).d 2 1 ((push j).f 2 e) =
      (push j).f 1 ((chains ↥V).d 2 1 e) at hc
    rw [← hc,he,map_zero]
  have hZ := actual_CT01_ambient_caps_positive_integral_zero x d G 2 (by decide)
  have hE : (chains ↥V).ExactAt 2 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hZ
  have hS : ((chains ↥V).sc 2).Exact := hE
  have eg : ((chains ↥V).sc 2).g e = 0 := by
    change (chains ↥V).d 2 ((ComplexShape.down ℕ).next 2) e = 0
    rw [ChainComplex.next_nat_succ 1]
    exact ec
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS e eg
  have H : ∃ v : (chains ↥V).X ((ComplexShape.down ℕ).prev 2),
      (chains ↥V).d ((ComplexShape.down ℕ).prev 2) 2 v = e := ⟨b,hb⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at H
  exact H

#print axioms actual_CT09_original_cap_fill_maps_factor
#print axioms actual_CT09_closed_ambient_cap_residual_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualCapResidualBounds
