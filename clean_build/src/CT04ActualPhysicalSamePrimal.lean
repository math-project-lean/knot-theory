import CT04ActualPhysicalFrozenCube
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPhysicalSamePrimal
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





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType

private theorem relativeClass_congr_chain {Y : Type} [TopologicalSpace Y]
    (A : Set Y) {u v : (chains Y).X 4} (eq : u=v)
    (hu : SupportedIn 3 A ((chains Y).d 4 3 u)) (hv : SupportedIn 3 A ((chains Y).d 4 3 v)) :
    originalRelativeFourClass A u hu = originalRelativeFourClass A v hv := by
  subst v
  rfl

theorem closed_class_point_readback {Y : Type} [TopologicalSpace Y]
    (A : Set Y) (z : (chains Y).X 4) (hz : (chains Y).d 4 3 z=0)
    (hs : SupportedIn 3 A ((chains Y).d 4 3 z)) :
    integralAbsoluteToRelative 4 A (actualClosedFourClass z hz) =
      originalRelativeFourClass A z hs := by
  let P := (integralRelativeChainSequence A).g
  let S := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4
  let u := actualClosedFourKernel z hz
  have h := moduleHomologyClass_map (S.map P) u
  change integralAbsoluteToRelative 4 A (actualClosedFourClass z hz) =
    moduleHomologyClass ((integralRelativeChains A).sc 4) (moduleCycleMap (S.map P) u) at h
  exact h

private theorem standard_four_normalization_surj (p : E4) :
    Surjective (actualAmbientFourLocalNormalization p) := by
  obtain ⟨r,_,hr⟩ := actual_original_cube_four_integral_positive
  let C := actualOriginalCubeFourLocalClass
  let y := integralRelativeHomologyMap 4 (literalNativeAffineFour p 1)
    (literalNativeAffineFour_point_maps p 1 (by norm_num)) C
  have hy : actualAmbientFourLocalNormalization p y = C :=
    literal_native_affine_four_cube_normalizes p 1 (by norm_num)
  intro t
  exact ⟨r t • y,(map_zsmul _ _ _).trans
    ((congrArg (fun a => r t • a) hy).trans (hr t).symm)⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk
local notation "E" => 𝓡∂ 4

theorem retainedPointOriginalMaps (q : W) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    MapsTo jW ({q}:Set W)ᶜ ({jW q}:Set X)ᶜ := by
  let := actualAmbientTopology x d G
  change MapsTo (actualCT09WInX x d G) ({q}:Set W)ᶜ ({actualCT09WInX x d G q}:Set X)ᶜ
  intro z hz hz'
  exact hz (actual_CT04_retained_W_injective x d G hz')

/-- Independent actual retained point orientation mark, obtained from the
canonical W orientation class before an ambient D, fill or closed Z is
selected. It is the literal point class on the same actual original X. -/
def actualRetainedPositivePointMark (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    integralLocalHomology 4 (actualCT09WInX x d G q) := by
  let := actualAmbientTopology x d G
  exact integralRelativeHomologyMap 4 (actualCT09WInX x d G)
    (retainedPointOriginalMaps x d G q) (actualOriginalAmbientLocalFourClass d.disk q hq)

/-- The canonical retained original orientation mark is the primitive +1
class in the original sign-corrected physical chart. -/
theorem actualRetainedPositivePointMark_literal_plus_one (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    ∃ e : integralLocalHomology 4 (actualCT09WInX x d G q) ≃ₗ[ℤ] ℤ,
       e (actualRetainedPositivePointMark x d G q hq) = 1 := by
  let := actualAmbientTopology x d G
  have hJ : q ∉ (J:Set W) := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨_,j,ej⟩ := actual_CT04_retained_W_point_excision x d G 4 q hJ
  obtain ⟨a,ha⟩ := actualOriginalAmbientInteriorCharts_cover d.disk q hq
  let e := actualOriginalAmbientInteriorChart d.disk a
  let p := e q
  let N := actualAmbientFourLocalNormalization p
  let EN := LinearEquiv.ofBijective N
    ⟨actualAmbientFourLocalNormalization_injective p,standard_four_normalization_surj p⟩
  obtain ⟨e0,h0,_⟩ := actual_original_cube_four_integral_positive
  let F := integralLocalHomologyOpenPartialHomeomorphIso 4 e q ha
  let g := j.symm.trans (F.toLinearEquiv.trans (EN.trans e0))
  have Jread : j (actualOriginalAmbientLocalFourClass d.disk q hq) =
      actualRetainedPositivePointMark x d G q hq :=
    DFunLike.congr_fun ej (actualOriginalAmbientLocalFourClass d.disk q hq)
  let k := globalOrientationCoefficient d.disk a (((globalPieceChart d.disk a).extend E) q)
  have read : g (actualRetainedPositivePointMark x d G q hq) =
      e0 ((if 0 < k then (1:ℤ) else -1) • actualOriginalCubeFourLocalClass) := by
    rw [←Jread]
    change e0 (N (F.hom.hom (j.symm (j (actualOriginalAmbientLocalFourClass d.disk q hq))))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg e0 (actualOriginalAmbientChartFourValue_normalization d.disk a q ha)
  by_cases h : 0 < k
  · refine ⟨g,?_⟩
    rw [read]
    simp [h,h0]
  · let neg : ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.neg ℤ
    refine ⟨g.trans neg,?_⟩
    change -(g (actualRetainedPositivePointMark x d G q hq)) = 1
    rw [read]
    simp [h,h0]

/-- Any allowed original D ambient class coincides with the independently
selected native positive W-boundary class. The same physical chart mark,
rather than any arbitrary absolute cap cycle, detects the equality. -/
theorem actual_CT04_normalized_W_relative_class_eq_independent
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    originalRelativeFourClass (J:Set W) D.ambientCycle hz.1 =
      actualOriginalAmbientRelativeFourClass d.disk := by
  let A : Set W := ({q}:Set W)ᶜ
  have hJ : q ∉ (J:Set W) := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,r,g,ha,hr,ht,hg,hlocal⟩ := hz.2 q hq
  let k : ℤ := if 0 < globalOrientationCoefficient d.disk a
     (((globalPieceChart d.disk a).extend E) q) then 1 else -1
  let m := k • cubeChain 4 g
  have sub : (J:Set W) ⊆ A := by
    intro z hzB hzA
    have eq : z = q := Set.mem_singleton_iff.mp hzA
    subst z
    exact hJ hzB
  have hDA : SupportedIn 3 A ((chains W).d 4 3 D.ambientCycle) :=
    native_supportedIn_mono sub 3 hz.1
  have hm := native_homologousModulo_four_boundary_support D.ambientCycle m hDA hlocal
  have c := (originalRelativeFourClass_eq_iff A D.ambientCycle m hDA hm).mpr hlocal
  have s := actual_original_frozen_signed_cube_is_canonical_W_point d.disk q hq a ha r hr g ht hg hm
  have hh := originalWBoundaryPointMaps d.disk q hJ
  apply actual_CT04_original_W_any_point_restriction_injective d.disk q hJ
  have o := originalRelativeFourClass_map (ContinuousMap.id W) hh D.ambientCycle hz.1
  have ei : (push (ContinuousMap.id W)).f 4 D.ambientCycle = D.ambientCycle := by
    have hi : push (ContinuousMap.id W) = 𝟙 (chains W) := integralSingularChainMap_id
    exact ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m 4)
      hi) D.ambientCycle
  have f := o.trans (relativeClass_congr_chain A ei _ hDA)
  exact f.trans (c.trans s)

/-- Actual same primal: the exact closed Z used in the native integral CT05
topPush lies in the uniquely characterized absolute class with canonical
orientation at the retained physical point. No reselected Z or substitute
ambient orientation. The named w,u project the exact original chains. -/
theorem actual_CT04_same_primal_has_original_positive_point_mark
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let p := actualCT09WInX x d G q
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    ∃ (Z : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      w.val = (WP.singularChainComplexπ (coef ℤ)).f 4 D.ambientCycle ∧
      u.val = (XP.singularChainComplexπ (coef ℤ)).f 4 Z ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u ∧
      integralAbsoluteToRelative 4 ({p}:Set X)ᶜ (actualClosedFourClass Z hZ) =
        actualRetainedPositivePointMark x d G q hq ∧
      (∀ z : integralSingularHomology 4 X, integralAbsoluteToRelative 4 ({p}:Set X)ᶜ z =
        actualRetainedPositivePointMark x d G q hq → z = actualClosedFourClass Z hZ) := by
  let := actualAmbientTopology x d G
  let jW := actualCT09WInX x d G
  let A : Set W := ({q}:Set W)ᶜ
  let B : Set X := ({jW q}:Set X)ᶜ
  have hJ : q ∉ (J:Set W) := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,r,g,ha,hr,ht,hg,hlocal⟩ := hz.2 q hq
  let k : ℤ := if 0 < globalOrientationCoefficient d.disk a
     (((globalPieceChart d.disk a).extend E) q) then 1 else -1
  let m := k • cubeChain 4 g
  have sub : (J:Set W) ⊆ A := by
    intro z hzB hzA
    have eq : z = q := Set.mem_singleton_iff.mp hzA
    subst z
    exact hJ hzB
  have hDA : SupportedIn 3 A ((chains W).d 4 3 D.ambientCycle) :=
    native_supportedIn_mono sub 3 hz.1
  have hm := native_homologousModulo_four_boundary_support D.ambientCycle m hDA hlocal
  have c := actual_original_frozen_signed_cube_is_canonical_W_point d.disk q hq a ha r hr g ht hg hm
  obtain ⟨_,_,_,_,Z,w,u,_,_,_,_,_,hZ,hw,hu,hlocalX,hTop⟩ :=
    actual_CT04_one_primal_named_integral_hTop_and_local x d G K D hz q hJ m hlocal
  have hClose : SupportedIn 3 B ((chains X).d 4 3 Z) := by
    refine ⟨0,?_⟩
    rw [hZ]
    exact map_zero _
  let j := retainedPointOriginalMaps x d G q
  have hJM := originalRelativeFourChain_map_boundary_supported jW j m hm
  have classEq := (originalRelativeFourClass_eq_iff B Z ((push jW).f 4 m)
    hClose hJM).mpr hlocalX
  have norm : integralAbsoluteToRelative 4 B (actualClosedFourClass Z hZ) =
      actualRetainedPositivePointMark x d G q hq := by
    refine (closed_class_point_readback B Z hZ hClose).trans (classEq.trans ?_)
    refine (originalRelativeFourClass_map jW j m hm).symm.trans ?_
    exact congrArg (integralRelativeHomologyMap 4 jW j) c
  exact ⟨Z,hZ,w,u,hw,hu,hTop,norm,fun z hz' =>
    actual_CT04_X_same_point_H4_injective x d G K q hJ (hz'.trans norm.symm)⟩

#print axioms actualRetainedPositivePointMark_literal_plus_one
#print axioms actual_CT04_normalized_W_relative_class_eq_independent
#print axioms actual_CT04_same_primal_has_original_positive_point_mark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPhysicalSamePrimal
