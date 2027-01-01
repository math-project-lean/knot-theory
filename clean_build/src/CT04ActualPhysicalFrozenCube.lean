import CT04PhysicalCubeCarrierTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPhysicalFrozenCube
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




open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport

def literalNativeAffineFour (p : E4) (r : ℝ) : C(E4,E4) :=
  ⟨fun v => p + r • v, by fun_prop⟩

theorem literalNativeAffineFour_point_maps (p : E4) (r : ℝ) (hr : 0<r) :
    MapsTo (literalNativeAffineFour p r) ({(0:E4)}:Set E4)ᶜ ({p}:Set E4)ᶜ := by
  intro z hz eq
  have hz0 : z ≠ 0 := hz
  have eq' : p + r • z = p := Set.mem_singleton_iff.mp eq
  exact smul_ne_zero hr.ne' hz0 (add_left_cancel (eq'.trans (add_zero p).symm))

/-- The native ball factor computes the globally defined affine map
on the exact model cube, without restricting the frozen radius. -/
theorem literal_native_affine_four_cube_normalizes (p : E4) (r : ℝ) (hr : 0<r) :
    actualAmbientFourLocalNormalization p
      (integralRelativeHomologyMap 4 (literalNativeAffineFour p r)
        (literalNativeAffineFour_point_maps p r hr) actualOriginalCubeFourLocalClass) =
      actualOriginalCubeFourLocalClass := by
  let inc : C(ActualAmbientCubeBall,E4) := singularSubspaceInclusion (Metric.ball (0:E4) 3)
  have hi : MapsTo inc ({actualAmbientCubeBallOrigin}:Set ActualAmbientCubeBall)ᶜ ({(0:E4)}:Set E4)ᶜ := by
    intro z hz eq
    exact hz (Subtype.ext eq)
  let f := literalNativeAffineFour p r
  let hf := literalNativeAffineFour_point_maps p r hr
  have ci : integralRelativeHomologyMap 4 inc hi actualAmbientCubeBallFourClass =
      actualOriginalCubeFourLocalClass := actualAmbientCubeBallFourClass_inclusion
  have hd := DFunLike.congr_fun (integralRelativeHomologyMap_comp 4 inc f hi hf)
    actualAmbientCubeBallFourClass
  have af : f.comp inc = actualAmbientScaledFourBallMap p r := by
    ext z
    rfl
  simp only [LinearMap.comp_apply,ci] at hd
  calc
    _ = actualAmbientFourLocalNormalization p
        (integralRelativeHomologyMap 4 (f.comp inc) (hf.comp hi) actualAmbientCubeBallFourClass) :=
      congrArg (actualAmbientFourLocalNormalization p) hd.symm
    _ = _ := by
      have hcomp (F : C(ActualAmbientCubeBall,E4))
          (hF : MapsTo F ({actualAmbientCubeBallOrigin}:Set ActualAmbientCubeBall)ᶜ ({p}:Set E4)ᶜ)
          (hEq : F = actualAmbientScaledFourBallMap p r) :
          actualAmbientFourLocalNormalization p
            (integralRelativeHomologyMap 4 F hF actualAmbientCubeBallFourClass) =
              actualOriginalCubeFourLocalClass := by
        subst F
        exact actualAmbientScaledFourBallFourClass_normalization p r hr
      exact hcomp _ _ af

private theorem relativeFourClass_chain_congr {Y : Type} [TopologicalSpace Y]
    (A : Set Y) {u v : (chains Y).X 4} (eq : u=v)
    (hu : SupportedIn 3 A ((chains Y).d 4 3 u)) (hv : SupportedIn 3 A ((chains Y).d 4 3 v)) :
    originalRelativeFourClass A u hu = originalRelativeFourClass A v hv := by
  subst v
  rfl

private abbrev FourFamily (Y : Type) [TopologicalSpace Y] :=
  Equiv.Perm (Fin 4) → C(Convexity.StdSimplex ℝ (Fin 5),Y)

variable {K0 : Representative} (d0 : ImmersedDisk K0)
local notation "W" => GlobalBlowup d0
local notation "GChart" => globalPieceChart d0
local notation "E" => 𝓡∂ 4

/-- Read the whole frozen signed cube in its exact original chart carrier.
The resulting local class is the independently normalized canonical W
point class. The frozen radius, simplex family and all signs are preserved,
even if some cube simplices reach the model halfspace edge. -/
theorem actual_original_frozen_signed_cube_is_canonical_W_point
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q)
    (a : GlobalBlowupPieces d0) (ha : q ∈ (GChart a).source)
    (r : ℝ) (hr : 0<r) (g : FourFamily W)
    (ht : ∀ π s, ((GChart a).extend E) q + r • cubeSimplexValue 4 π s ∈ ((GChart a).extend E).target)
    (hg : ∀ π s, (g π) s = ((GChart a).extend E).symm
      (((GChart a).extend E) q + r • cubeSimplexValue 4 π s)) :
    let k : ℤ := if 0 < globalOrientationCoefficient d0 a (((GChart a).extend E) q) then 1 else -1
    let m := k • cubeChain 4 g
    ∀ hm : SupportedIn 3 ({q}:Set W)ᶜ ((chains W).d 4 3 m),
    originalRelativeFourClass ({q}:Set W)ᶜ m hm = actualOriginalAmbientLocalFourClass d0 q hq := by
  let A : Set W := ({q}:Set W)ᶜ
  let e0 := GChart a
  let ex := e0.extend E
  let e := actualOriginalAmbientInteriorChart d0 a
  let S : Set W := e0.source
  have hqE : q ∈ e.source := actualOriginalAmbientInteriorChart_mem_source d0 a q ha hq
  have ES : e.source ⊆ S := by
    rw [actualOriginalAmbientInteriorChart_source]
    exact inter_subset_left
  let p := e q
  have pq : p = ex q := actualOriginalAmbientInteriorChart_apply d0 a q
  let k : ℤ := if 0 < globalOrientationCoefficient d0 a (ex q) then 1 else -1
  let m := k • cubeChain 4 g
  dsimp only
  intro hm
  change SupportedIn 3 A ((chains W).d 4 3 m) at hm
  have hs : ∀ π s, (g π) s ∈ S := by
    intro π s
    rw [hg]
    have h := ex.map_target (ht π s)
    simpa only [ex,e0,S,OpenPartialHomeomorph.extend_source] using h
  let gg : FourFamily ↥S := fun π =>
    ⟨fun s => ⟨(g π) s,hs π s⟩,(g π).continuous.subtype_mk (hs π)⟩
  let j : C(↥S,W) := singularSubspaceInclusion S
  have cex : ContinuousOn ex ex.source := e0.continuousOn_extend
  have cs : ContinuousOn ex S := by
    simpa only [ex,S,OpenPartialHomeomorph.extend_source] using cex
  let F : C(↥S,E4) := ⟨fun u => ex u.val, cs.domRestrict⟩
  let L := literalNativeAffineFour p r
  let hL := literalNativeAffineFour_point_maps p r hr
  let Q : Set ↥S := ({(⟨q,ha⟩:S)}:Set ↥S)ᶜ
  let P : Set E4 := ({p}:Set E4)ᶜ
  let O : Set E4 := ({(0:E4)}:Set E4)ᶜ
  have hF : MapsTo F Q P := by
    intro w hw eq
    change ex w.val = p at eq
    apply hw
    apply Subtype.ext
    rw [pq] at eq
    apply ex.injOn _ _ eq
    · simpa only [ex,OpenPartialHomeomorph.extend_source] using w.property
    · simpa only [ex,OpenPartialHomeomorph.extend_source] using ha
  let M := k • cubeChain 4 gg
  have readJ : (push j).f 4 M = m := by
    change ((push j).f 4).hom (k • cubeChain 4 gg) = k • cubeChain 4 g
    rw [map_zsmul,originalCubeFourChain_map]
    rfl
  have closeM : SupportedIn 3 Q ((chains ↥S).d 4 3 M) := by
    apply native_reflect_punctured_support q ha
    have h := ConcreteCategory.congr_hom ((push j).comm 4 3) M
    change (chains W).d 4 3 ((push j).f 4 M) =
      (push j).f 3 ((chains ↥S).d 4 3 M) at h
    rw [←h,readJ]
    exact hm
  let base := cubeChain 4 originalAmbientCubeSimplex
  have closeBase : SupportedIn 3 O ((chains E4).d 4 3 base) := originalAmbientCubeChain_boundary_supported
  let baseSigned := k • base
  have closeSigned : SupportedIn 3 O ((chains E4).d 4 3 baseSigned) :=
    originalRelativeFourChain_zsmul_boundary_supported O base closeBase k
  have readF : (push F).f 4 M = (push L).f 4 baseSigned := by
    change ((push F).f 4).hom (k • cubeChain 4 gg) =
      ((push L).f 4).hom (k • cubeChain 4 originalAmbientCubeSimplex)
    rw [map_zsmul,map_zsmul,originalCubeFourChain_map,originalCubeFourChain_map]
    have eq : (fun π => F.comp (gg π)) = (fun π => L.comp (originalAmbientCubeSimplex π)) := by
      funext π
      apply ContinuousMap.ext
      intro s
      change ex ((g π) s) = p + r • (originalAmbientCubeSimplex π) s
      rw [hg,ex.right_inv (ht π s),originalAmbientCubeSimplex_apply,pq]
    rw [eq]
  let co := integralLocalHomologyOpenPartialHomeomorphIso 4 e q hqE
  let nj := integralLocalHomologyNeighborhoodIso 4 q S e0.open_source ha
  let u := originalRelativeFourClass Q M closeM
  have Wread : nj.hom.hom u = originalRelativeFourClass A m hm := by
    change (integralLocalHomologyNeighborhoodIso 4 q S e0.open_source ha).hom.hom u = _
    rw [integralLocalHomologyNeighborhoodIso_hom]
    exact (originalRelativeFourClass_map j
      (neighborhoodPointComplement_mapsTo q S ha) M closeM).trans
      (relativeFourClass_chain_congr A readJ _ hm)
  have Fread : integralRelativeHomologyMap 4 F hF u =
      integralRelativeHomologyMap 4 L hL (originalRelativeFourClass O baseSigned closeSigned) := by
    have f1 := originalRelativeFourClass_map F hF M closeM
    have f2 := originalRelativeFourClass_map L hL baseSigned closeSigned
    exact f1.trans ((relativeFourClass_chain_congr P readF _ _).trans f2.symm)
  have WFe : co.hom.hom (nj.hom.hom u) = integralRelativeHomologyMap 4 F hF u := by
    exact DFunLike.congr_fun
      (whole_chart_source_relative_coordinate 4 e e0.open_source ES q hqE F
        (fun y _ => (actualOriginalAmbientInteriorChart_apply d0 a y).symm) hF) u
  let N := actualAmbientFourLocalNormalization p
  have readLocal : N (co.hom.hom (originalRelativeFourClass A m hm)) =
      k • actualOriginalCubeFourLocalClass := by
    rw [←Wread,WFe,Fread]
    have b := originalRelativeFourClass_zsmul O base closeBase k
    change _ = k • actualOriginalCubeFourLocalClass
    rw [b,map_zsmul,map_zsmul]
    change k • N (integralRelativeHomologyMap 4 L hL actualOriginalCubeFourLocalClass) = _
    rw [literal_native_affine_four_cube_normalizes p r hr]
  have canon : N (co.hom.hom (actualOriginalAmbientLocalFourClass d0 q hq)) =
      k • actualOriginalCubeFourLocalClass :=
    actualOriginalAmbientChartFourValue_normalization d0 a q hqE
  exact co.toLinearEquiv.injective
    (actualAmbientFourLocalNormalization_injective p (readLocal.trans canon.symm))

#print axioms literal_native_affine_four_cube_normalizes
#print axioms actual_original_frozen_signed_cube_is_canonical_W_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPhysicalFrozenCube
