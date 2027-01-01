import KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycleBundle
import KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCapBundle
import KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainsBundle
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceCapBundle
import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSiteCounts

/-! Exact-body ownership composition for original arbitrary-z PD/Q.
Every original nonimport byte is retained below. Historical status comments
inside bodies remain unchanged; current provenance is external.
UNEXECUTED: requires fresh unchanged-source strict99-103 authority receipts
and the unchanged frozen SOURCE/AUDIT/SAME_SOURCE/collision gates.
No new mathematical proof credit, external restoration or adoption is claimed. -/

/- BEGIN ORIGINAL BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal -/

/-!
The actual extended ambient chart on its WHOLE original chart source.

An arbitrary cube in the original AmbientFundamentalCycle contract is only
known to have each of its twenty-four simplex images in the extended target.
Those images may meet the intrinsic boundary.  This module therefore uses
the whole original chart source, and compares its actual physical coordinate
map with the already constructed interior-chart local homology isomorphism
at each original interior point.  It does not assume an extra ball in the
target or discard any original simplex image.

This supplies the actual local map needed by the subsequent arbitrary
fundamental-chain comparison.  It does not assert global fundamental-chain
uniqueness, arbitrary intersection-form uniqueness, or normal Euler.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal.actualOriginalAmbientWholeChartMap,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal.actualOriginalAmbientWholeChartMap_point_mapsTo,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal.actualOriginalAmbientWholeChartMap_local_square,
    `KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal.actualOriginalAmbientWholeChartMap_local_bijective
  ] do
    if env.contains name then
      throwError "The actual whole ambient chart local map already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal

private theorem larger_neighborhood_chart_square
    {X : Type} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X E4)
    (U : Set X) (hU : IsOpen U) (heU : e.source ⊆ U)
    (q : X) (hq : q ∈ e.source) (F : C(U, E4))
    (hF : MapsTo F ({(⟨q, heU hq⟩ : U)}ᶜ : Set U) ({e q}ᶜ : Set E4))
    (hFe : ∀ x : e.source, F ⟨x.val, heU x.property⟩ = e x.val) :
    (integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 4 q U hU (heU hq)).hom.hom =
      integralRelativeHomologyMap 4 F hF := by
  let J := integralLocalHomologyNeighborhoodIso 4 q U hU (heU hq)
  let V := integralLocalHomologyNeighborhoodIso 4 q e.source e.open_source hq
  let I := integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq
  let f : C(e.source, U) :=
    ⟨fun x => ⟨x.val, heU x.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hf : MapsTo f ({(⟨q, hq⟩ : e.source)}ᶜ : Set e.source)
      ({(⟨q, heU hq⟩ : U)}ᶜ : Set U) := by
    intro x hx h
    change f x = (⟨q, heU hq⟩ : U) at h
    have hv : x.val = q := congrArg (fun y : U => y.val) h
    exact hx (Subtype.ext hv)
  let L := integralRelativeHomologyMap 4 f hf
  have hJV : J.hom.hom.comp L = V.hom.hom := by
    change (integralRelativeHomologyMap 4 (singularSubspaceInclusion U)
      (neighborhoodPointComplement_mapsTo q U (heU hq))).comp
      (integralRelativeHomologyMap 4 f hf) = _
    rw [← integralRelativeHomologyMap_comp]
    rfl
  have hL : Surjective L := by
    intro c
    refine ⟨V.inv.hom (J.hom.hom c), ?_⟩
    apply J.toLinearEquiv.injective
    change J.hom.hom (L (V.inv.hom (J.hom.hom c))) = J.hom.hom c
    have h := LinearMap.congr_fun hJV (V.inv.hom (J.hom.hom c))
    exact h.trans (V.toLinearEquiv.apply_symm_apply (J.hom.hom c))
  have hmaps : F.comp f =
      (⟨fun x : e.source => e x.val, e.continuousOn.domRestrict⟩ : C(e.source, E4)) := by
    apply ContinuousMap.ext
    intro x
    exact hFe x
  have hcomp : (I.hom.hom.comp J.hom.hom).comp L =
      (integralRelativeHomologyMap 4 F hF).comp L := by
    rw [LinearMap.comp_assoc, hJV]
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      4 e q e.source e.open_source hq Subset.rfl]
    dsimp only [L]
    rw [← integralRelativeHomologyMap_comp]
    simp only [hmaps] <;> rfl
  apply LinearMap.ext
  intro c
  obtain ⟨v, rfl⟩ := hL c
  exact LinearMap.congr_fun hcomp v

variable {K : Representative}

/-- The SAME physical extended coordinates, on the WHOLE original chart source. -/
def actualOriginalAmbientWholeChartMap (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    C(((globalPieceChart d a).extend (𝓡∂ 4)).source, E4) :=
  ⟨fun x => ((globalPieceChart d a).extend (𝓡∂ 4)) x.val,
    (globalPieceChart d a).continuousOn_extend.domRestrict⟩

/-- The actual chart is injective at the same original interior point. -/
theorem actualOriginalAmbientWholeChartMap_point_mapsTo
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    MapsTo (actualOriginalAmbientWholeChartMap d a)
      ({(⟨q, hq.1⟩ : ((globalPieceChart d a).extend (𝓡∂ 4)).source)}ᶜ :
        Set ((globalPieceChart d a).extend (𝓡∂ 4)).source)
      ({(actualOriginalAmbientInteriorChart d a) q}ᶜ : Set E4) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  exact ((globalPieceChart d a).extend (𝓡∂ 4)).injOn x.property hq.1 h

private theorem whole_chart_source_open (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    IsOpen ((globalPieceChart d a).extend (𝓡∂ 4)).source := by
  rw [OpenPartialHomeomorph.extend_source]
  exact (globalPieceChart d a).open_source

/-- The whole-source map has exactly the already proved interior local map. -/
theorem actualOriginalAmbientWholeChartMap_local_square
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    (integralLocalHomologyOpenPartialHomeomorphIso 4
      (actualOriginalAmbientInteriorChart d a) q hq).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 4 q
        ((globalPieceChart d a).extend (𝓡∂ 4)).source
        (whole_chart_source_open d a) hq.1).hom.hom =
      integralRelativeHomologyMap 4 (actualOriginalAmbientWholeChartMap d a)
        (actualOriginalAmbientWholeChartMap_point_mapsTo d a q hq) := by
  exact larger_neighborhood_chart_square
    (actualOriginalAmbientInteriorChart d a)
    ((globalPieceChart d a).extend (𝓡∂ 4)).source (whole_chart_source_open d a)
    inter_subset_left q hq (actualOriginalAmbientWholeChartMap d a)
    (actualOriginalAmbientWholeChartMap_point_mapsTo d a q hq) (fun _ => rfl)

/-- Thus the literal whole-chart map is bijective on the ORIGINAL local H4. -/
theorem actualOriginalAmbientWholeChartMap_local_bijective
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (q : GlobalBlowup d)
    (hq : q ∈ (actualOriginalAmbientInteriorChart d a).source) :
    Bijective (integralRelativeHomologyMap 4 (actualOriginalAmbientWholeChartMap d a)
      (actualOriginalAmbientWholeChartMap_point_mapsTo d a q hq)) := by
  rw [← actualOriginalAmbientWholeChartMap_local_square d a q hq]
  exact (integralLocalHomologyOpenPartialHomeomorphIso 4
    (actualOriginalAmbientInteriorChart d a) q hq).toLinearEquiv.bijective.comp
      (integralLocalHomologyNeighborhoodIso 4 q
        ((globalPieceChart d a).extend (𝓡∂ 4)).source
        (whole_chart_source_open d a) hq.1).toLinearEquiv.bijective

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal
end

/- BEGIN ORIGINAL BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryAmbientLocalClass -/

/-!
Every original AmbientFundamentalCycle has the constructed local class at
every original interior point.  The original witness cube is used literally,
on the WHOLE extended chart source: no containing ball, smaller radius or
replacement cube is assumed.  The signed chain's boundary support follows
from the original HomologousModulo witness and its actual five-chain.

This is a local comparison for arbitrary original z4.  Global relative H4
injectivity and the consequent arbitrary Q comparison remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientWholeChartLocal

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryAmbientLocalClass.actualAmbientFundamental_local_class_eq
  ] do
    if env.contains name then
      throwError "Original arbitrary ambient local comparison already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryAmbientLocalClass

private theorem supported_mono {X : Type} [TopologicalSpace X]
    (n : ℕ) {A B : Set X} (hAB : A ⊆ B) {c : Chain n X}
    (hc : SupportedIn n A c) : SupportedIn n B c := by
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f n).hom at hc
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion B)).f n).hom
  rw [← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

private theorem homologous_boundary {X : Type} [TopologicalSpace X]
    (A : Set X) (c e : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c))
    (hce : HomologousModulo 4 A c e) :
    SupportedIn 3 A ((integralSingularChains X).d 4 3 e) := by
  obtain ⟨b, hb⟩ := hce
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f 4).hom at hb
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f 3).hom at hc ⊢
  rw [← integralSingularChainsIn_eq_range] at hb hc ⊢
  have hd := integralSingularChainsIn_boundary 3 A hb
  have hdd : (integralSingularChains X).d 4 3
      ((integralSingularChains X).d 5 4 b) = 0 :=
    congrArg (fun f : (integralSingularChains X).X 5 ⟶
      (integralSingularChains X).X 3 => f b) ((integralSingularChains X).d_comp_d 5 4 3)
  rw [map_sub, map_sub, hdd, sub_zero] at hd
  have he := (integralSingularChainsIn 3 A).sub_mem hc hd
  simpa only [sub_sub_cancel] using he

private theorem same_class {X : Type} [TopologicalSpace X]
    (A : Set X) (c e : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c))
    (he : SupportedIn 3 A ((integralSingularChains X).d 4 3 e)) (h : c = e) :
    originalRelativeFourClass A c hc = originalRelativeFourClass A e he := by
  subst e
  rfl

variable {K : Representative}

private theorem boundary_to_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    OriginalBoundary d ⊆ ({q}ᶜ : Set (GlobalBlowup d)) := by
  intro x hx he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (he ▸ hx)

/-- All original chains and all original interior points, without a restricted
chart, chosen cap or assumed uniqueness statement. -/
theorem actualAmbientFundamental_local_class_eq
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d))
      (boundary_to_point d q hq)
      (originalRelativeFourClass (OriginalBoundary d) z hz.1) =
        actualOriginalAmbientLocalFourClass d q hq := by
  obtain ⟨a, r, g, hqa, hr, htarget, hg, hzg⟩ := hz.2 q hq
  let e := (globalPieceChart d a).extend (𝓡∂ 4)
  let U := e.source
  have hqi : q ∈ (actualOriginalAmbientInteriorChart d a).source :=
    actualOriginalAmbientInteriorChart_mem_source d a q hqa hq
  have hqU : q ∈ U := hqi.1
  have hU : IsOpen U := by
    change IsOpen ((globalPieceChart d a).extend (𝓡∂ 4)).source
    rw [OpenPartialHomeomorph.extend_source]
    exact (globalPieceChart d a).open_source
  let qU : U := ⟨q, hqU⟩
  let p : E4 := e q
  let k : ℤ := if 0 < globalOrientationCoefficient d a (e q) then 1 else -1
  have hgU (π : Equiv.Perm (Fin 4)) (t : Convexity.StdSimplex ℝ (Fin 5)) :
      g π t ∈ U := by
    rw [hg π t]
    exact e.map_target (htarget π t)
  let G : Equiv.Perm (Fin 4) → C(Convexity.StdSimplex ℝ (Fin 5), U) := fun π =>
    ⟨fun t => ⟨g π t, hgU π t⟩, (g π).continuous.subtype_mk _⟩
  let cU := k • cubeChain 4 G
  let I := singularSubspaceInclusion U
  have hIc : (integralSingularChainMap I).f 4 cU = k • cubeChain 4 g := by
    rw [map_zsmul, originalCubeFourChain_map]
    rfl
  have hzc : SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3 z) :=
    supported_mono 3 (boundary_to_point d q hq) hz.1
  have hgc : SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3 (k • cubeChain 4 g)) :=
    homologous_boundary ({q}ᶜ : Set (GlobalBlowup d)) z _ hzc hzg
  have hUc : SupportedIn 3 ({qU}ᶜ : Set U)
      ((integralSingularChains U).d 4 3 cU) := by
    have hA : subspaceIntersection ({q}ᶜ : Set (GlobalBlowup d)) U =
        ({qU}ᶜ : Set U) := by
      ext v
      change (v.val ≠ q) ↔ v ≠ qU
      exact ⟨fun h hv => h (congrArg Subtype.val hv), fun h hv => h (Subtype.ext hv)⟩
    change _ ∈ LinearMap.range ((integralSingularChainMap
      (singularSubspaceInclusion ({qU}ᶜ : Set U))).f 3).hom
    rw [← integralSingularChainsIn_eq_range, ← hA,
      integralSingularChainsIn_subspace_iff, integralSingularChainMap_boundary, hIc,
      integralSingularChainsIn_eq_range]
    exact hgc
  let vU := originalRelativeFourClass ({qU}ᶜ : Set U) cU hUc
  let J := integralLocalHomologyNeighborhoodIso 4 q U hU hqU
  let F := actualOriginalAmbientWholeChartMap d a
  have hF : MapsTo F ({qU}ᶜ : Set U) ({p}ᶜ : Set E4) :=
    actualOriginalAmbientWholeChartMap_point_mapsTo d a q hqi
  have hJ : J.hom.hom vU = originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d))
      (k • cubeChain 4 g) hgc := by
    change integralRelativeHomologyMap 4 I _
      (originalRelativeFourClass ({qU}ᶜ : Set U) cU hUc) = _
    rw [originalRelativeFourClass_map]
    exact same_class _ _ _ _ _ hIc
  have hzJ : originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d)) z hzc =
      J.hom.hom vU :=
    ((originalRelativeFourClass_eq_iff _ z _ hzc hgc).mpr hzg).trans hJ.symm
  let S := actualAmbientScaledFourBallMap p r
  have hS := actualAmbientScaledFourBallMap_mapsTo p r hr
  let cS := (integralSingularChainMap S).f 4 (cubeChain 4 actualAmbientCubeBallSimplex)
  have hcS := originalRelativeFourChain_map_boundary_supported S hS
    (cubeChain 4 actualAmbientCubeBallSimplex) actualAmbientCubeBallChain_boundary_supported
  have hFc : (integralSingularChainMap F).f 4 cU = k • cS := by
    rw [map_zsmul, originalCubeFourChain_map]
    dsimp only [cS]
    rw [originalCubeFourChain_map]
    congr 2
    funext π
    apply ContinuousMap.ext
    intro t
    change e (g π t) = p + r • (originalAmbientCubeSimplex π t)
    rw [hg π t, e.right_inv (htarget π t)]
    rfl
  have hFclass : integralRelativeHomologyMap 4 F hF vU =
      k • integralRelativeHomologyMap 4 S hS actualAmbientCubeBallFourClass := by
    change integralRelativeHomologyMap 4 F hF
      (originalRelativeFourClass ({qU}ᶜ : Set U) cU hUc) = _
    rw [originalRelativeFourClass_map]
    have he := same_class ({p}ᶜ : Set E4) _ _
      (originalRelativeFourChain_map_boundary_supported F hF cU hUc)
      (originalRelativeFourChain_zsmul_boundary_supported ({p}ᶜ : Set E4) cS hcS k) hFc
    rw [originalRelativeFourClass_zsmul ({p}ᶜ : Set E4) cS hcS k] at he
    exact he.trans (congrArg (fun v => k • v)
      (originalRelativeFourClass_map S hS
        (cubeChain 4 actualAmbientCubeBallSimplex) actualAmbientCubeBallChain_boundary_supported).symm)
  have hloc : integralRelativeHomologyMap 4 (ContinuousMap.id (GlobalBlowup d))
      (boundary_to_point d q hq)
      (originalRelativeFourClass (OriginalBoundary d) z hz.1) =
        originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d)) z hzc := by
    rw [originalRelativeFourClass_map]
    apply same_class
    rw [integralSingularChainMap_id]
    rfl
  rw [hloc, hzJ]
  apply (integralLocalHomologyOpenPartialHomeomorphIso 4
    (actualOriginalAmbientInteriorChart d a) q hqi).toLinearEquiv.injective
  apply actualAmbientFourLocalNormalization_injective p
  have hsquare := LinearMap.congr_fun
    (actualOriginalAmbientWholeChartMap_local_square d a q hqi) vU
  change (integralLocalHomologyOpenPartialHomeomorphIso 4
    (actualOriginalAmbientInteriorChart d a) q hqi).hom.hom (J.hom.hom vU) =
      integralRelativeHomologyMap 4 F hF vU at hsquare
  change actualAmbientFourLocalNormalization p
    ((integralLocalHomologyOpenPartialHomeomorphIso 4
      (actualOriginalAmbientInteriorChart d a) q hqi).hom.hom (J.hom.hom vU)) =
    actualOriginalAmbientChartFourValue d a q hqi
  rw [hsquare, hFclass, map_zsmul,
    actualAmbientScaledFourBallFourClass_normalization p r hr]
  exact (actualOriginalAmbientChartFourValue_normalization d a q hqi).symm

end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryAmbientLocalClass
end

/- BEGIN ORIGINAL BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingBundle -/

/-!
Exact original SOURCE bodies, ownership group 4: Actual original PD, intersection form and Output.
Every original nonimport byte, complete public type, private helper, scope,
proof, local option, sign, weight and quantifier is preserved below.
Original individual imports migrate only to their unique earlier owner.
Qualified historical owners remain external. This reassembly creates
zero new distinct mathematical declarations and has not yet passed
whole SOURCE, strict SOURCE/AUDIT/SAME_SOURCE, external restoration
or formal adoption. Creation-time comments in exact bodies are historical.
Full Thom--Euler, full03.06 and integrated6--10 remain separate obligations.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalRelativeTwoCocycles,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalPoincareDuality,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_symmetric,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_combination,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_realizes,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing_nonpos,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing_neg_of_ne_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalPositiveIndex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalNegativeIndex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalSignature,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRankEuler_add_signature,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection.actualOriginalSurfaceCoefficientSelfIntersection,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection.exists_actualOriginalSourceSurfaceClass_with_intersection,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingOutput.actualOriginalExceptionalPairingOutput
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section ExceptionalOutputGroup4ExactBody01

/-!
Actual full degree-two PD for the SAME already constructed original zW.

The original cap formula is made linear in its existing integer cochain.
The actual positive exceptional cap construction supplies one relative
cocycle at each original signed site, with cap class E_y and evaluation
minus the original y-coordinate on EVERY representing cycle. These actual
cocycles form a finite family; the empty original index is allowed.

For an arbitrary given relative cocycle, subtract its actual exceptional
coordinate combination. The SAME difference vanishes on every actual
two-cycle, so the existing original relative primitive theorem constructs
its relative one-cochain primitive. The qualified original AW coboundary
cap theorem then identifies the SAME cap classes. This supplies the actual
cap coordinate formula, surjectivity, and the reverse kernel implication.
The already qualified cycle and forward coboundary implications are reused.

There is no assumed cap matrix, degree, PD output, intersection form or
topological replacement. The only inputs to the final original PD theorem
are the original immersed disk data. All unexecuted predecessor gates,
SOURCE, strict, restoration and adoption remain separate. UNEXECUTED.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalRelativeTwoCocycles,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalAmbientCapClass_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality.actualOriginalPoincareDuality
  ] do
    if env.contains name then
      throwError "Actual original Poincare duality already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality

universe u
variable {X : Type u} [TopologicalSpace X]
variable {K : Representative}

/-- The original predicate, as its literal integer submodule. -/
def actualOriginalRelativeTwoCocycles (A : Set X) : Submodule ℤ (Cochain 2 X) where
  carrier := {φ | RelativeCocycleTwo A φ}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' := by
    intro φ χ hφ hχ
    constructor
    · intro c hc
      change φ c + χ c = 0
      rw [hφ.1 c hc, hχ.1 c hc, add_zero]
    · intro b
      change φ ((integralSingularChains X).d 3 2 b) +
        χ ((integralSingularChains X).d 3 2 b) = 0
      rw [hφ.2 b, hχ.2 b, add_zero]
  smul_mem' := by
    intro n φ hφ
    constructor
    · intro c hc
      change n • φ c = 0
      rw [hφ.1 c hc, smul_zero]
    · intro b
      change n • φ ((integralSingularChains X).d 3 2 b) = 0
      rw [hφ.2 b, smul_zero]

private def originalCapCochainAdditive :
    Cochain 2 X →+ (Chain 4 X →ₗ[ℤ] Chain 2 X) where
  toFun := capTwoFour X
  map_zero' := by
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [originalCapTwoFour_simplex, LinearMap.zero_apply, zero_zsmul]
  map_add' := by
    intro φ χ
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [originalCapTwoFour_simplex, LinearMap.add_apply, add_zsmul]

/-- Pin the actual integer-module dictionaries before converting the SAME
additive map. This is the existing literal cochain-interface construction. -/
private def actualIntegerLinearMap {V W : Type*}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa only [Int.cast_id, RingHom.id_apply] using (map_intCast_smul f ℤ ℤ n v)

private def originalCapCochainLinear :
    Cochain 2 X →ₗ[ℤ] (Chain 4 X →ₗ[ℤ] Chain 2 X) :=
  actualIntegerLinearMap originalCapCochainAdditive

private abbrev ambientCocycles (d : ImmersedDisk K) :=
  actualOriginalRelativeTwoCocycles (OriginalBoundary d)

private def ambientCapCyclesAdditive (d : ImmersedDisk K) :
    ambientCocycles d →+ integralSingularCycles 1 (GlobalBlowup d) where
  toFun φ := ⟨capTwoFour (GlobalBlowup d) φ.val (actualOriginalAmbientBoundaryFourChain d),
    originalCapTwoFour_cycle_of_relative (OriginalBoundary d)
      (actualOriginalAmbientBoundaryFourChain d)
      (actualOriginalAmbientBoundaryFourChain_boundary_supported d) φ.val φ.property⟩
  map_zero' := by
    apply Subtype.ext
    exact LinearMap.congr_fun originalCapCochainLinear.map_zero
      (actualOriginalAmbientBoundaryFourChain d)
  map_add' := by
    intro φ χ
    apply Subtype.ext
    exact LinearMap.congr_fun (originalCapCochainLinear.map_add φ.val χ.val)
      (actualOriginalAmbientBoundaryFourChain d)

private def ambientCapCycles (d : ImmersedDisk K) :
    ambientCocycles d →ₗ[ℤ] integralSingularCycles 1 (GlobalBlowup d) where
  toFun := ambientCapCyclesAdditive d
  map_add' := (ambientCapCyclesAdditive d).map_add
  map_smul' := by
    intro n φ
    simpa only [Int.cast_id, RingHom.id_apply] using (map_intCast_smul (ambientCapCyclesAdditive d) ℤ ℤ n φ)

/-- The class of the literal original cap of the SAME zW and given cochain. -/
def actualOriginalAmbientCapClass (d : ImmersedDisk K) :
    actualOriginalRelativeTwoCocycles (OriginalBoundary d) →ₗ[ℤ]
      integralSingularHomology 2 (GlobalBlowup d) :=
  (actualOriginalTwoCycleClass (GlobalBlowup d)).comp (ambientCapCycles d)

theorem actualOriginalAmbientCapClass_represents (d : ImmersedDisk K)
    (φ : actualOriginalRelativeTwoCocycles (OriginalBoundary d)) :
    RepresentsH2
      (capTwoFour (GlobalBlowup d) φ.val (actualOriginalAmbientBoundaryFourChain d))
      (actualOriginalAmbientCapClass d φ) :=
  actualOriginalTwoCycleClass_represents (ambientCapCycles d φ)

private theorem capClass_iff (d : ImmersedDisk K) (φ : ambientCocycles d)
    (h : integralSingularHomology 2 (GlobalBlowup d)) :
    actualOriginalAmbientCapClass d φ = h ↔
      RepresentsH2
        (capTwoFour (GlobalBlowup d) φ.val (actualOriginalAmbientBoundaryFourChain d)) h :=
  (actualOriginalRepresentsH2_iff_class _ (ambientCapCycles d φ).property h).symm

/-- Select only from the actual SAME-data positive cap endpoint. The displayed
evaluation and cap value are its proved outputs, not premises of this file. -/
private theorem positiveCocycle_exists (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∃ φ : ambientCocycles d,
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ.val c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      actualOriginalAmbientCapClass d φ = exceptionalClass d y := by
  obtain ⟨b, φ, hF, hC, hB, hvalues, hfibers, hcycle, hsupport, hcap, hclass⟩ :=
    exists_actualExceptionalPositiveCap d y
  refine ⟨⟨φ, hB⟩, hvalues, ?_⟩
  exact (capClass_iff d ⟨φ, hB⟩ (exceptionalClass d y)).mpr hclass

private def positiveCocycle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ambientCocycles d :=
  Classical.choose (positiveCocycle_exists d y)

private theorem positiveCocycle_values (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d))
    (hc : RepresentsH2 c h) :
    (positiveCocycle d y).val c = -actualGlobalH2ExceptionalCoordinates d h y :=
  (Classical.choose_spec (positiveCocycle_exists d y)).1 c h hc

private theorem positiveCocycle_cap (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    actualOriginalAmbientCapClass d (positiveCocycle d y) = exceptionalClass d y :=
  (Classical.choose_spec (positiveCocycle_exists d y)).2

private def cocycleCombination (d : ImmersedDisk K) (a : ActualDoublePoint d → ℤ) :
    ambientCocycles d :=
  ∑ y : ActualDoublePoint d, a y • positiveCocycle d y

private def cochainAt (A : Set X) (c : Chain 2 X) :
    actualOriginalRelativeTwoCocycles A →ₗ[ℤ] ℤ where
  toFun φ := φ.val c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cocycleCombination_values (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℤ) (c : Chain 2 (GlobalBlowup d))
    (h : integralSingularHomology 2 (GlobalBlowup d)) (hc : RepresentsH2 c h) :
    (cocycleCombination d a).val c =
      -(∑ y : ActualDoublePoint d, a y * actualGlobalH2ExceptionalCoordinates d h y) := by
  calc
    _ = ∑ y : ActualDoublePoint d, a y • (positiveCocycle d y).val c := by
      change cochainAt (OriginalBoundary d) c
        (∑ y : ActualDoublePoint d, a y • positiveCocycle d y) = _
      simp only [map_sum, map_zsmul]
      rfl
    _ = ∑ y : ActualDoublePoint d, a y • (-actualGlobalH2ExceptionalCoordinates d h y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [positiveCocycle_values d y c h hc]
    _ = _ := by
      simp only [Int.zsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]

private theorem cocycleCombination_cap (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℤ) :
    actualOriginalAmbientCapClass d (cocycleCombination d a) = exceptionalCombination d a := by
  change actualOriginalAmbientCapClass d
      (∑ y : ActualDoublePoint d, a y • positiveCocycle d y) =
    ∑ y : ActualDoublePoint d, a y • exceptionalClass d y
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_zsmul, positiveCocycle_cap]

/-- Every given relative cocycle has the original cap coordinates determined
by its actual values on the original exceptional classes. The missing
cohomological comparison is filled by an ACTUAL relative primitive. -/
theorem actualOriginalAmbientCapClass_coordinates (d : ImmersedDisk K)
    (φ : actualOriginalRelativeTwoCocycles (OriginalBoundary d))
    (y : ActualDoublePoint d) :
    actualGlobalH2ExceptionalCoordinates d (actualOriginalAmbientCapClass d φ) y =
      -actualOriginalCocycleEvaluation φ.val φ.property.2 (exceptionalClass d y) := by
  let α := actualOriginalCocycleEvaluation φ.val φ.property.2
  let a : ActualDoublePoint d → ℤ := fun z => -α (exceptionalClass d z)
  let χ := cocycleCombination d a
  let δ : ambientCocycles d := φ - χ
  have hzero : ∀ c : Chain 2 (GlobalBlowup d),
      (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 → δ.val c = 0 := by
    intro c hc
    let h := actualOriginalTwoCycleClass (GlobalBlowup d) ⟨c, hc⟩
    have hr : RepresentsH2 c h := actualOriginalTwoCycleClass_represents ⟨c, hc⟩
    have hφc := actualOriginalCocycleEvaluation_exceptional_expansion
      d φ.val φ.property.2 c h hr
    have hχc : χ.val c = φ.val c := by
      change (cocycleCombination d a).val c = φ.val c
      rw [cocycleCombination_values d a c h hr, hφc]
      simp only [a, neg_mul, Finset.sum_neg_distrib, neg_neg]
      apply Finset.sum_congr rfl
      intro z _
      exact mul_comm _ _
    change φ.val c - χ.val c = 0
    exact sub_eq_zero.mpr hχc.symm
  obtain ⟨ψ, hψ, hδ⟩ := actualOriginalRelativeCocyclePrimitive d δ.val δ.property hzero
  have hcapδ : actualOriginalAmbientCapClass d δ = 0 := by
    apply (capClass_iff d δ 0).mpr
    exact originalCapTwoFour_represents_zero_of_coboundary (OriginalBoundary d)
      (actualOriginalAmbientBoundaryFourChain d)
      (actualOriginalAmbientBoundaryFourChain_boundary_supported d) δ.val ψ hψ hδ
  have hclasses : actualOriginalAmbientCapClass d φ = actualOriginalAmbientCapClass d χ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hcapδ
  rw [hclasses]
  change actualGlobalH2ExceptionalCoordinates d
    (actualOriginalAmbientCapClass d (cocycleCombination d a)) y = _
  rw [cocycleCombination_cap, actualGlobalH2ExceptionalCoordinates_combination]

/-- The entire original PD predicate for the SAME zW. Surjectivity and the
reverse kernel implication use the actual family and actual primitive above;
the qualified original cycle/coboundary implications are imported unchanged. -/
theorem actualOriginalPoincareDuality (d : ImmersedDisk K) :
    PoincareDualityCondition d (actualOriginalAmbientBoundaryFourChain d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    exact originalAmbientFundamental_cap_cycle d (actualOriginalAmbientBoundaryFourChain d)
      (actualOriginalAmbientBoundaryFourChain_fundamental d) φ hφ
  · intro h
    let φ := cocycleCombination d (actualGlobalH2ExceptionalCoordinates d h)
    refine ⟨φ.val, φ.property, ?_⟩
    apply (capClass_iff d φ h).mp
    change actualOriginalAmbientCapClass d
      (cocycleCombination d (actualGlobalH2ExceptionalCoordinates d h)) = h
    rw [cocycleCombination_cap]
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    rw [actualGlobalH2ExceptionalCoordinates_combination]
  · intro φ hφ
    constructor
    · intro hcap
      let Φ : ambientCocycles d := ⟨φ, hφ⟩
      have hcap0 : actualOriginalAmbientCapClass d Φ = 0 :=
        (capClass_iff d Φ 0).mpr hcap
      have heval : ∀ y : ActualDoublePoint d,
          actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) = 0 := by
        intro y
        have hy := actualOriginalAmbientCapClass_coordinates d Φ y
        rw [hcap0, map_zero] at hy
        change (0 : ℤ) = -actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) at hy
        exact neg_eq_zero.mp hy.symm
      apply actualOriginalRelativeCocyclePrimitive d φ hφ
      intro c hc
      let h := actualOriginalTwoCycleClass (GlobalBlowup d) ⟨c, hc⟩
      have hr : RepresentsH2 c h := actualOriginalTwoCycleClass_represents ⟨c, hc⟩
      have hexp := actualOriginalCocycleEvaluation_exceptional_expansion d φ hφ.2 c h hr
      simpa only [heval, mul_zero, Finset.sum_const_zero] using hexp
    · intro hprimitive
      exact originalAmbientFundamental_coboundary_cap_zero d
        (actualOriginalAmbientBoundaryFourChain d)
        (actualOriginalAmbientBoundaryFourChain_fundamental d) φ hprimitive

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality

end
end ExceptionalOutputGroup4ExactBody01

section ExceptionalOutputGroup4ExactBody02

/-!
The actual original intrinsic intersection form for the SAME zW.

Use the already constructed original exceptional coordinate isomorphism to
write a concrete integer bilinear map. Its negative coordinate expression
is not treated as an assumed intersection form: the original cap coordinate
formula and the actual PD construction identify its value with EVERY
original relative cocycle/cycle evaluation for the SAME fundamental chain.
That is precisely the original RealizesIntersection predicate.

All actual source objects, all original relative cocycles, all representing
cycles and the entire finite signed index, including the empty index, are
retained. This file introduces no PD, cap matrix, degree or orientation
premise. Source, strict, restoration and adoption are separate. UNEXECUTED;
the actual positive-cap and PD predecessor SOURCE gates remain incomplete.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_symmetric,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_combination,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm.actualOriginalIntersectionForm_realizes
  ] do
    if env.contains name then
      throwError "Actual original intersection form already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm

variable {K : Representative}

/-- A literal integer bilinear map on the original actual H2. The following
realization theorem supplies its intrinsic cap/evaluation characterization. -/
def actualOriginalIntersectionForm (d : ImmersedDisk K) : IntersectionForm d :=
  -(LinearMap.compl₁₂
    (dotProductBilin ℤ ℤ :
      (ActualDoublePoint d → ℤ) →ₗ[ℤ] (ActualDoublePoint d → ℤ) →ₗ[ℤ] ℤ)
    (actualGlobalH2ExceptionalCoordinates d).toLinearMap
    (actualGlobalH2ExceptionalCoordinates d).toLinearMap)

theorem actualOriginalIntersectionForm_apply (d : ImmersedDisk K)
    (h k : integralSingularHomology 2 (GlobalBlowup d)) :
    actualOriginalIntersectionForm d h k =
      -(∑ y : ActualDoublePoint d,
        actualGlobalH2ExceptionalCoordinates d h y *
          actualGlobalH2ExceptionalCoordinates d k y) := rfl

theorem actualOriginalIntersectionForm_symmetric (d : ImmersedDisk K)
    (h k : integralSingularHomology 2 (GlobalBlowup d)) :
    actualOriginalIntersectionForm d h k = actualOriginalIntersectionForm d k h := by
  rw [actualOriginalIntersectionForm_apply, actualOriginalIntersectionForm_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact mul_comm _ _

/-- The existing actual exceptional basis is consumed, not reconstructed. -/
theorem actualOriginalIntersectionForm_combination (d : ImmersedDisk K)
    (a b : ActualDoublePoint d → ℤ) :
    actualOriginalIntersectionForm d (exceptionalCombination d a) (exceptionalCombination d b) =
      -(∑ y : ActualDoublePoint d, a y * b y) := by
  rw [actualOriginalIntersectionForm_apply,
    actualGlobalH2ExceptionalCoordinates_combination,
    actualGlobalH2ExceptionalCoordinates_combination]

/-- Original positive exceptional generators, with the actual cap-derived minus sign. -/
theorem actualOriginalIntersectionForm_exceptional (d : ImmersedDisk K)
    (y z : ActualDoublePoint d) :
    actualOriginalIntersectionForm d (exceptionalClass d y) (exceptionalClass d z) =
      if y = z then -1 else 0 := by
  classical
  rw [actualOriginalIntersectionForm_apply]
  change -(dotProduct
    (actualGlobalH2ExceptionalCoordinates d (exceptionalClass d y))
    (actualGlobalH2ExceptionalCoordinates d (exceptionalClass d z))) = _
  rw [actualGlobalH2ExceptionalCoordinates_exceptional,
    actualGlobalH2ExceptionalCoordinates_exceptional, single_dotProduct]
  by_cases hyz : y = z
  · subst z
    simp
  · simp [Pi.single_apply, hyz, Ne.symm hyz]

/-- The original intrinsic characterization follows from the ACTUAL same-zW
PD and cap-coordinate construction. No conditional realization is assumed. -/
theorem actualOriginalIntersectionForm_realizes (d : ImmersedDisk K) :
    RealizesIntersection d (actualOriginalAmbientBoundaryFourChain d)
      (actualOriginalIntersectionForm d) := by
  refine ⟨actualOriginalPoincareDuality d, ?_⟩
  intro φ h k c hφ hcap hc
  have hrepresent := actualOriginalAmbientCapClass_represents d ⟨φ, hφ⟩
  have hclass : actualOriginalAmbientCapClass d ⟨φ, hφ⟩ = h := by
    apply (integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).injective
    exact hrepresent.choose_spec.trans hcap.choose_spec.symm
  have hcoordinate (y : ActualDoublePoint d) :
      actualGlobalH2ExceptionalCoordinates d h y =
        -actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) := by
    have hy := actualOriginalAmbientCapClass_coordinates d ⟨φ, hφ⟩ y
    rw [hclass] at hy
    exact hy
  rw [actualOriginalIntersectionForm_apply]
  simp_rw [hcoordinate, neg_mul]
  rw [Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∑ y : ActualDoublePoint d,
        actualGlobalH2ExceptionalCoordinates d k y *
          actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact mul_comm _ _
    _ = φ c :=
      (actualOriginalCocycleEvaluation_exceptional_expansion d φ hφ.2 c k hc).symm

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm

end
end ExceptionalOutputGroup4ExactBody02

section ExceptionalOutputGroup4ExactBody03

/-!
The original inertia and signature of the SAME actual intrinsic Q.

The real pairing is the original realPairing definition, evaluated using the
actual original exceptional basis and the cap-derived Q. The two indices
are the original suprema over actual real submodules, not replacement
matrix-index definitions. Their bounds and witnesses include the empty
actual index. The ambient numerical rank Euler identity is consumed from
the already qualified actual integral-homology supplier.

UNEXECUTED. Actual positive-cap, PD and Q SOURCE predecessors are required.
No new final PD, definiteness, dimension, Euler or orientation assumption is
introduced. This numerical rank-Euler/signature calculation is separate
from normal Euler, characteristic Euler, Thom--Euler and the full contract.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing_nonpos,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRealPairing_neg_of_ne_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalPositiveIndex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalNegativeIndex,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalSignature,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia.actualOriginalRankEuler_add_signature
  ] do
    if env.contains name then
      throwError "Actual original intersection inertia already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia

variable {K : Representative}

/-- The original real extension of the actual Q, with all actual coordinates. -/
theorem actualOriginalRealPairing (d : ImmersedDisk K)
    (a b : ActualDoublePoint d → ℝ) :
    realPairing d (actualOriginalIntersectionForm d) a b =
      -(∑ y : ActualDoublePoint d, a y * b y) := by
  classical
  unfold realPairing
  simp_rw [actualOriginalIntersectionForm_exceptional]
  calc
    _ = ∑ y : ActualDoublePoint d, -(a y * b y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy
        simp [Ne.symm hzy]
      · simp
    _ = -(∑ y : ActualDoublePoint d, a y * b y) := by
      rw [Finset.sum_neg_distrib]

theorem actualOriginalRealPairing_nonpos (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℝ) :
    realPairing d (actualOriginalIntersectionForm d) a a ≤ 0 := by
  rw [actualOriginalRealPairing]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun y _ => mul_self_nonneg (a y)))

/-- Strict negativity is only claimed for a genuinely nonzero actual vector. -/
theorem actualOriginalRealPairing_neg_of_ne_zero (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℝ) (ha : a ≠ 0) :
    realPairing d (actualOriginalIntersectionForm d) a a < 0 := by
  rw [actualOriginalRealPairing]
  have hn : (∑ y : ActualDoublePoint d, a y * a y) ≠ 0 := by
    intro hz
    apply ha
    exact (dotProduct_self_eq_zero).mp hz
  have hp : 0 < ∑ y : ActualDoublePoint d, a y * a y :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun y _ => mul_self_nonneg (a y))) (Ne.symm hn)
  exact neg_lt_zero.mpr hp

/-- The original supremum has no positive-dimensional positive submodule. -/
theorem actualOriginalPositiveIndex (d : ImmersedDisk K) :
    positiveIndex d (actualOriginalIntersectionForm d) = 0 := by
  apply Nat.le_zero.mp
  unfold positiveIndex
  apply csSup_le'
  rintro n ⟨V, hn, hpositive⟩
  have hV : V = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    by_contra hnx
    have hxV : (⟨x, hx⟩ : V) ≠ 0 := by
      intro h
      exact hnx (congrArg Subtype.val h)
    exact (not_lt_of_ge (actualOriginalRealPairing_nonpos d x))
      (hpositive ⟨x, hx⟩ hxV)
  rw [← hn, hV]
  simp

/-- Every actual submodule has rank at most the original image count; the
whole actual coordinate space realizes that count, also when it is zero. -/
theorem actualOriginalNegativeIndex (d : ImmersedDisk K) :
    negativeIndex d (actualOriginalIntersectionForm d) = totalDoublePointCount d := by
  let S : Set ℕ := {n | ∃ V : Submodule ℝ (ActualDoublePoint d → ℝ),
    Module.finrank ℝ V = n ∧ ∀ x : V, x ≠ 0 →
      realPairing d (actualOriginalIntersectionForm d) x.val x.val < 0}
  have hdim : Module.finrank ℝ (ActualDoublePoint d → ℝ) = totalDoublePointCount d := by
    rw [Module.finrank_fintype_fun_eq_card, actualDoublePoint_card]
  have hbound : totalDoublePointCount d ∈ upperBounds S := by
    rintro n ⟨V, hn, _⟩
    have h := Submodule.finrank_le V
    rwa [hn, hdim] at h
  have hwhole : totalDoublePointCount d ∈ S := by
    refine ⟨⊤, ?_, ?_⟩
    · rw [finrank_top]
      exact hdim
    · intro x hx
      apply actualOriginalRealPairing_neg_of_ne_zero d x.val
      intro h
      exact hx (Subtype.ext h)
  change sSup S = totalDoublePointCount d
  exact le_antisymm (csSup_le' hbound) (le_csSup ⟨_, hbound⟩ hwhole)

theorem actualOriginalSignature (d : ImmersedDisk K) :
    signature d (actualOriginalIntersectionForm d) = -(totalDoublePointCount d : ℤ) := by
  unfold signature
  rw [actualOriginalPositiveIndex, actualOriginalNegativeIndex]
  simp

/-- Reuse the already qualified alternating integral-homology rank identity.
This is precisely the original numerical Euler/signature clause. -/
theorem actualOriginalRankEuler_add_signature (d : ImmersedDisk K) :
    eulerCharacteristic d + signature d (actualOriginalIntersectionForm d) = 0 := by
  rw [actualOriginalAmbientEulerCharacteristic, actualOriginalSignature]
  exact add_neg_cancel _

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia

end
end ExceptionalOutputGroup4ExactBody03

section ExceptionalOutputGroup4ExactBody04

/-!
The self-intersection of the SAME already constructed original source surface.

The existing actual source fundamental chain and boundary-capped absolute s
are consumed jointly with their already verified -2/0 exceptional coordinates.
The actual intrinsic Q is evaluated on that SAME s. The literal original
positive image count is related to its finite original sites; no new sign,
surface class, cap identity or intersection matrix is assumed.

UNEXECUTED. The actual PD/Q predecessor gates remain required. This file
does not establish a normal/characteristic Euler formula or full Thom--Euler.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped BigOperators Classical
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceClassCoordinates

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection.actualOriginalSurfaceCoefficientSelfIntersection,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection.exists_actualOriginalSourceSurfaceClass_with_intersection
  ] do
    if env.contains name then
      throwError "Actual original source-surface intersection already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection

variable {K : Representative}

private theorem positive_count_site (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    (positiveDoubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen).ncard =
      if y.val ∈ positiveDoubleImages d.map then 1 else 0 := by
  classical
  have he : positiveDoubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen =
      if y.val ∈ positiveDoubleImages d.map then {y.val} else ∅ := by
    ext x
    by_cases hp : y.val ∈ positiveDoubleImages d.map
    · simp only [if_pos hp, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have h : x ∈ doubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen :=
          ⟨positiveDoubleImages_subset d.map hx.1, hx.2⟩
        rw [(disjointDoublePointSites d y).double_images_inter_ambientOpen] at h
        exact h
      · intro hx
        subst x
        exact ⟨hp, (disjointDoublePointSites d y).center_mem_ambientOpen⟩
    · simp only [if_neg hp, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, hxU⟩
      have h : x ∈ doubleImages d.map ∩ (disjointDoublePointSites d y).ambientOpen :=
        ⟨positiveDoubleImages_subset d.map hx, hxU⟩
      rw [(disjointDoublePointSites d y).double_images_inter_ambientOpen] at h
      exact hp (h ▸ hx)
  rw [he]
  split_ifs <;> simp

private theorem positive_count_integer_sum (d : ImmersedDisk K) :
    (positiveDoublePointCount d : ℤ) =
      ∑ y : ActualDoublePoint d, if y.val ∈ positiveDoubleImages d.map then (1 : ℤ) else 0 := by
  classical
  have h : positiveDoublePointCount d =
      ∑ y : ActualDoublePoint d, if y.val ∈ positiveDoubleImages d.map then (1 : ℕ) else 0 := by
    rw [positiveDoublePointCount_eq_sum_sites]
    exact Finset.sum_congr rfl (fun y _ => positive_count_site d y)
  exact_mod_cast h

/-- The original -2/0 coefficient vector is evaluated by the SAME intrinsic Q. -/
theorem actualOriginalSurfaceCoefficientSelfIntersection (d : ImmersedDisk K) :
    actualOriginalIntersectionForm d
      (exceptionalCombination d
        (fun y => if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0))
      (exceptionalCombination d
        (fun y => if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0)) =
      -4 * (positiveDoublePointCount d : ℤ) := by
  classical
  rw [actualOriginalIntersectionForm_combination]
  have hs :
      (∑ y : ActualDoublePoint d,
        (if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0) *
        (if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0)) =
      4 * (positiveDoublePointCount d : ℤ) := by
    rw [positive_count_integer_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> norm_num
  rw [hs]
  ring

/-- Reuse the actual existing boundary-capped s and the SAME original zS.
No new surface class is selected independently of that joint construction. -/
theorem exists_actualOriginalSourceSurfaceClass_with_intersection (d : ImmersedDisk K) :
    ∃ s : integralSingularHomology 2 (GlobalBlowup d),
      SourceFundamentalCycle d (originalSourceAnnulusTwoChain d) ∧
      RepresentsSurfaceClass d (originalSourceAnnulusTwoChain d) s ∧
      s = exceptionalCombination d
        (fun y => if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0) ∧
      actualOriginalIntersectionForm d s s = -4 * (positiveDoublePointCount d : ℤ) := by
  obtain ⟨s, hz, hs, hcoords⟩ := exists_actualOriginalSourceSurfaceClass_coordinates d
  refine ⟨s, hz, hs, hcoords, ?_⟩
  rw [hcoords]
  exact actualOriginalSurfaceCoefficientSelfIntersection d

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection

end
end ExceptionalOutputGroup4ExactBody04

section ExceptionalOutputGroup4ExactBody05

/-!
Exact assembly of the original ExceptionalPairing.Output from actual suppliers.

The SAME zW, SAME zS, intrinsic cap-derived Q and existing boundary-capped s
are chosen together. Every conjunct is the original literal predicate. The
already qualified homology, sphere orientation and source-class suppliers
are consumed without body duplication or reproof.

UNEXECUTED: this is a source candidate, not a completion receipt. The actual
positive-cap, PD, Q, inertia and surface-intersection predecessors must all
pass before this candidate can run. ExceptionalPairing.Output is distinct
from the separate normal/ambient characteristic Euler, Thom--Euler, analytic
joint Raw, and full 03.06 or integrated 6--10 obligations.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientIntegralTopology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientHomologyConsequences
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection

run_cmd do
  if (← Lean.getEnv).contains
      `KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingOutput.actualOriginalExceptionalPairingOutput then
    throwError "The original ExceptionalPairing.Output already has an actual owner"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingOutput

/-- The exact original Output, with actual common witnesses and no final input. -/
theorem actualOriginalExceptionalPairingOutput : Output := by
  refine ⟨actualOriginalBasicIntegralHomologyGoal, actualOriginalSphereComplexOrientation, ?_⟩
  intro K d
  obtain ⟨s, hsource, hsurface, hcoordinates, hintersection⟩ :=
    exists_actualOriginalSourceSurfaceClass_with_intersection d
  exact ⟨actualOriginalAmbientBoundaryFourChain d, originalSourceAnnulusTwoChain d,
    actualOriginalIntersectionForm d, s,
    actualOriginalAmbientBoundaryFourChain_fundamental d, hsource,
    actualOriginalIntersectionForm_realizes d,
    actualExceptionalCombination_bijective d, hsurface,
    actualOriginalIntersectionForm_exceptional d, hcoordinates, hintersection,
    actualOriginalRemainingHomologySizes d,
    actualOriginalPositiveIndex d, actualOriginalNegativeIndex d,
    actualOriginalSignature d, actualOriginalAmbientEulerCharacteristic d,
    actualOriginalRankEuler_add_signature d⟩

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalExceptionalPairingOutput

end
end ExceptionalOutputGroup4ExactBody05


/- BEGIN ORIGINAL BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness -/

/-!
The original normal-Euler contract quantifies over every original source
fundamental chain and every surface class represented by it.  The actual
qualified cap bundle supplies the joint plane-localization injection and the
positive clipped-square comparison for every positive radius.  Apply these
existing maps to the literal local cubes in an arbitrary original
SourceFundamentalCycle, then use the same absolute-to-exterior-relative
injection to identify its represented surface class.

No new degree, orientation, decomposition, fundamental-class uniqueness or
surface-coordinate premise is introduced.  The original predicate supplies
its actual boundary and local cubes.  Empty actual sheet index is retained.
The ambient four-chain, arbitrary intersection pairing and analytic normal
Euler comparison remain separate obligations.  UNEXECUTED.
-/

noncomputable section
open Set Function CategoryTheory ContinuousMap
open scoped Topology Manifold Classical BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness.actualSourceFundamental_exterior_class_eq,
    `KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness.actualSourceFundamental_surfaceClass_eq_diskCapSum,
    `KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness.actualSourceFundamental_surfaceClass_coordinates
  ] do
    if env.contains name then
      throwError "Original universal source/surface comparison already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness

open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion
open NativeActualAxisSourceSquare NativeActualSourceExteriorExcision
open NativeActualSourceSheetLocalization NativeActualSourceLocalizationJoint
open NativeActualAxisSourcePlaneNormalization NativeActualSourceSquareDecomposition
open NativeActualAxisCapRelativeComparison NativeActualOriginalSurfaceClassCoordinates
open NativeActualGlobalRelativeExcision NativeActualSphereComplexOrientation
open NativeActualAmbientExceptionalBasis

variable {K : Representative}

private theorem supported_mono {X : Type} [TopologicalSpace X]
    (n : ℕ) {A B : Set X} (hAB : A ⊆ B) {c : Chain n X}
    (hc : SupportedIn n A c) : SupportedIn n B c := by
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f n).hom at hc
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion B)).f n).hom
  rw [← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

private theorem fundamental_boundary_exterior (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z) :
    SupportedIn 1 (properTransformExteriorOpen d : Set (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 z) :=
  supported_mono 1 (actualSourceBoundary_subset_exterior d) hz.1

private theorem fundamental_boundary_local (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    SupportedIn 1 ({p}ᶜ : Set (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 z) := by
  have hpB : p ∉ (𝓡∂ 2).boundary (PuncturedSource d) :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  apply supported_mono 1 (B := ({p}ᶜ : Set (PuncturedSource d))) ?_ hz.1
  intro x hx hxp
  exact hpB (hxp ▸ hx)

private theorem sameRelativeClass {X : Type} [TopologicalSpace X]
    (A : Set X) (c e : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c))
    (he : SupportedIn 1 A ((integralSingularChains X).d 2 1 e)) (h : c = e) :
    originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he := by
  subst e
  rfl

private theorem mappedChain_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (c : Chain 2 X) :
    (integralSingularChainMap g).f 2 ((integralSingularChainMap f).f 2 c) =
      (integralSingularChainMap (g.comp f)).f 2 c := by
  have h := congrArg (fun k : integralSingularChains X ⟶ integralSingularChains Z => k.f 2 c)
    (integralSingularChainMap_comp f g)
  exact h.symm

private theorem fundamental_local_value (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    (a : ActualSourceSheetIndex d) :
    actualSourceExteriorPlaneLocalization 2 d a
      (originalRelativeTwoClass (properTransformExteriorOpen d : Set (PuncturedSource d))
        z (fundamental_boundary_exterior d z hz)) =
      actualSourceExteriorPlaneLocalization 2 d a
        (actualAxisSourceSquareRelativeClass d a.1 a.2) := by
  let p : PuncturedSource d := globalIncidenceSource d a.1 a.2
  have hp : (𝓡∂ 2).IsInteriorPoint p := actualSourceCenter_isInteriorPoint d a
  obtain ⟨r, g, hr, hg, hzg⟩ := hz.2 p hp
  have hzc := fundamental_boundary_local d z hz p hp
  have hgc := originalSourceCubeChain_boundary_supported d p r hr g hg
  have hzgClass := (originalRelativeTwoClass_eq_iff ({p}ᶜ : Set (PuncturedSource d))
    z (cubeChain 2 g) hzc hgc).mpr hzg
  have hplane := congrArg
    (integralRelativeHomologyMap 2 (singularSubspaceInclusion (PuncturedSource d))
      (originalSourceInclusion_punctured_mapsTo d p)) hzgClass
  rw [originalRelativeTwoClass_map, originalRelativeTwoClass_map] at hplane
  let v : integralLocalHomology 2 (siteSheetCenter (disjointDoublePointSites d a.1) a.2) :=
    originalRelativeTwoClass ({siteSheetCenter (disjointDoublePointSites d a.1) a.2}ᶜ : Set E2)
      (cubeChain 2 (originalPlaneCubeSimplex
        (siteSheetCenter (disjointDoublePointSites d a.1) a.2) r))
      (originalPlaneCubeChain_boundary_supported _ r hr)
  have hzv : actualSourceExteriorPlaneLocalization 2 d a
      (originalRelativeTwoClass (properTransformExteriorOpen d : Set (PuncturedSource d))
        z (fundamental_boundary_exterior d z hz)) = v := by
    unfold actualSourceExteriorPlaneLocalization
    rw [originalRelativeTwoClass_map]
    apply hplane.trans
    apply sameRelativeClass
    exact originalSourceCubeChain_inclusion d p r g hg
  have hsq := (originalRelativeTwoClass_eq_iff
    ({siteSheetCenter (disjointDoublePointSites d a.1) a.2}ᶜ : Set E2)
    ((integralSingularChainMap (actualAxisSourcePlaneSquare d a.1 a.2)).f 2
      (square2ChainZ (ULift.up (1 : ℤ))))
    (cubeChain 2 (originalPlaneCubeSimplex
      (siteSheetCenter (disjointDoublePointSites d a.1) a.2) r))
    (originalRelativeTwoChain_map_boundary_supported (actualAxisSourcePlaneSquare d a.1 a.2)
      (actualAxisSourcePlaneSquare_boundary_mapsTo d a.1 a.2)
      (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported)
    (originalPlaneCubeChain_boundary_supported _ r hr)).mpr
      (actualAxisSourceSquarePlane_homologousCube d a.1 a.2 r hr)
  have hqv : actualSourceExteriorPlaneLocalization 2 d a
      (actualAxisSourceSquareRelativeClass d a.1 a.2) = v := by
    unfold actualSourceExteriorPlaneLocalization actualAxisSourceSquareRelativeClass
    rw [originalRelativeTwoClass_map]
    apply Eq.trans (b := originalRelativeTwoClass
      ({siteSheetCenter (disjointDoublePointSites d a.1) a.2}ᶜ : Set E2)
      ((integralSingularChainMap (actualAxisSourcePlaneSquare d a.1 a.2)).f 2
        (square2ChainZ (ULift.up (1 : ℤ))))
      (originalRelativeTwoChain_map_boundary_supported (actualAxisSourcePlaneSquare d a.1 a.2)
        (actualAxisSourcePlaneSquare_boundary_mapsTo d a.1 a.2)
        (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported))
    · apply sameRelativeClass
      exact mappedChain_comp (actualAxisSourceSquare d a.1 a.2)
        (singularSubspaceInclusion (PuncturedSource d)) (square2ChainZ (ULift.up (1 : ℤ)))
    · exact hsq
  exact hzv.trans hqv.symm

/-- Every chain admitted by the original source predicate has the SAME exterior relative class. -/
theorem actualSourceFundamental_exterior_class_eq (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z) :
    originalRelativeTwoClass (properTransformExteriorOpen d : Set (PuncturedSource d))
      z (fundamental_boundary_exterior d z hz) = actualOriginalSourceExteriorClass d := by
  apply actualSourceExteriorPlaneLocalization_joint_injective 2 d
  intro a
  exact (fundamental_local_value d z hz a).trans
    (actualOriginalSourceExteriorClass_localSquare d a).symm

private theorem representsH2_relativeClass {X : Type} [TopologicalSpace X]
    (A : Set X) {c : Chain 2 X} {s : integralSingularHomology 2 X}
    (hc : RepresentsH2 c s)
    (hA : SupportedIn 1 A ((integralSingularChains X).d 2 1 c)) :
    integralAbsoluteToRelative 2 A s = originalRelativeTwoClass A c hA := by
  obtain ⟨hcycle, hclass⟩ := hc
  let k : LinearMap.ker ((integralSingularChains X).sc 2).g.hom := ⟨c, by
    change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c = 0
    rw [ChainComplex.next_nat_succ 1]
    exact hcycle⟩
  have hk := originalAbsoluteTwoCycle_class_represents k
  have hs : s = moduleHomologyClass ((integralSingularChains X).sc 2) k := by
    apply (integralSingularHomologyCycleEquiv 1 X).injective
    exact hclass.trans hk.choose_spec.symm
  rw [hs, originalAbsoluteTwoCycle_relative_class]

/-- The original surface relation for any original fundamental z determines the SAME class. -/
theorem actualSourceFundamental_surfaceClass_eq_diskCapSum (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    {s : integralSingularHomology 2 (GlobalBlowup d)}
    (hs : RepresentsSurfaceClass d z s) : s = actualAxisGlobalDiskCapSum d := by
  obtain ⟨c, hc, hzc⟩ := hs
  have hq : SupportedIn 1 (actualGlobalExteriorImage d)
      ((integralSingularChains (GlobalBlowup d)).d 2 1
        ((integralSingularChainMap (globalProperTransform d)).f 2 z)) :=
    originalRelativeTwoChain_map_boundary_supported (globalProperTransform d)
      (actualSourceExterior_properTransform_mapsTo d) z (fundamental_boundary_exterior d z hz)
  have hcs : SupportedIn 1 (actualGlobalExteriorImage d)
      ((integralSingularChains (GlobalBlowup d)).d 2 1 c) := by
    rw [hc.choose]
    exact (LinearMap.range ((integralSingularChainMap
      (singularSubspaceInclusion (actualGlobalExteriorImage d))).f 1).hom).zero_mem
  have hzcE : HomologousModulo 2 (actualGlobalExteriorImage d)
      ((integralSingularChainMap (globalProperTransform d)).f 2 z) c := by
    obtain ⟨b, hb⟩ := hzc
    exact ⟨b, supported_mono 2 (actualGlobalBoundary_subset_exterior d) hb⟩
  have hclasses := (originalRelativeTwoClass_eq_iff (actualGlobalExteriorImage d)
    ((integralSingularChainMap (globalProperTransform d)).f 2 z) c hq hcs).mpr hzcE
  have hpush := congrArg (actualSourceExteriorToGlobalRelativeMap d)
    (actualSourceFundamental_exterior_class_eq d z hz)
  have hsum := actualOriginalSourceExteriorClass_globalDiskCapSum d
  have hzsum := hpush.trans hsum
  unfold actualSourceExteriorToGlobalRelativeMap at hzsum
  rw [originalRelativeTwoClass_map] at hzsum
  apply (actualGlobalAbsoluteToExteriorRelativeH2Equiv d).injective
  change integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) s =
    integralAbsoluteToRelative 2 (actualGlobalExteriorImage d) (actualAxisGlobalDiskCapSum d)
  exact (representsH2_relativeClass (actualGlobalExteriorImage d) hc hcs).trans
    (hclasses.symm.trans hzsum)

/-- Original positive images have coefficient -2 and negative images 0, for EVERY admitted z,s. -/
theorem actualSourceFundamental_surfaceClass_coordinates (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (hz : SourceFundamentalCycle d z)
    {s : integralSingularHomology 2 (GlobalBlowup d)}
    (hs : RepresentsSurfaceClass d z s) :
    s = exceptionalCombination d
      (fun y => if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0) :=
  (actualSourceFundamental_surfaceClass_eq_diskCapSum d z hz hs).trans
    (actualAxisGlobalDiskCapSum_coordinates d)

end KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness
end

/- BEGIN ORIGINAL BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain -/

/-!
For EVERY original AmbientFundamentalCycle z, construct an actual local
four-chain at each original exceptional sphere. Apply the existing original
excision inverse to this z, then original cycle/cokernel surjectivity. The
existing relative-class criterion constructs an actual global five-chain.

The SAME local chain is selected before all sphere points and all cocycles.
It is compared with this z modulo the actual exceptional complement and,
consequently, modulo the complement of every point on that sphere. The
original boundary carrier and the sign z - localImage - d b are retained.
No global relative H4 injectivity, global fundamental-class equality, local
normalization hypothesis, new chain representative premise, or cap identity
is assumed. The local class comparison and ensuing arbitrary-z cap/Q result
are separate subsequent constructions. SOURCE/strict/adoption are pending.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalAmbientFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.exists_actualArbitraryExceptionalLocalFourChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourChain_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourChain_global_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourChain_global_point_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain.actualArbitraryExceptionalLocalFourChain
  ] do
    if env.contains name then
      throwError "Actual arbitrary fundamental exceptional chain already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain

variable {K : Representative}
private theorem support_mono {X : Type} [TopologicalSpace X] (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B c := by
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion A)).f n).hom at hc
  change c ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion B)).f n).hom
  rw [← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc


/-- Every original z has boundary in the actual exceptional complement, because
its already supplied intrinsic-boundary carrier lies there. -/
theorem actualArbitraryExceptionalAmbientFourChain_boundary_supported
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z)
    (y : ActualDoublePoint d) :
    SupportedIn 3 (ActualExceptionalComplement d y)
      ((integralSingularChains (GlobalBlowup d)).d 4 3
        z) :=
  support_mono 3 (actualOriginalBoundary_subset_exceptionalComplement d y) _
    hz.1

/-- The actual degree-four inverse of the SAME local-inclusion excision map. -/
def actualArbitraryExceptionalLocalFourClass
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    integralRelativeHomology 4 (actualPuncturedLocal d y) :=
  (actualExceptionalPairExcisionEquiv 4 d y).symm
    (originalRelativeFourClass (ActualExceptionalComplement d y)
      z
      (actualArbitraryExceptionalAmbientFourChain_boundary_supported d z hz y))

/-- Actual cycle and original quotient surjectivity produce a literal local
four-chain with the required punctured-local boundary and SAME class. -/
theorem exists_actualArbitraryExceptionalLocalFourChain
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    ∃ (c : Chain 4 (globalLocalOpen d y))
      (hc : SupportedIn 3 (actualPuncturedLocal d y)
        ((integralSingularChains (globalLocalOpen d y)).d 4 3 c)),
      originalRelativeFourClass (actualPuncturedLocal d y) c hc =
        actualArbitraryExceptionalLocalFourClass d z hz y := by
  let A := actualPuncturedLocal d y
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective
    ((integralRelativeChains A).sc 4) (actualArbitraryExceptionalLocalFourClass d z hz y)
  obtain ⟨z, hz⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) 4 c.val
  have hcycle : (integralRelativeChains A).d 4 3 c.val = 0 := by
    have h := c.property
    change (integralRelativeChains A).d 4 ((ComplexShape.down ℕ).next 4) c.val = 0 at h
    rwa [ChainComplex.next_nat_succ 3] at h
  have hcomm := congrArg (fun k : (integralSingularChains (globalLocalOpen d y)).X 4 ⟶
      (integralRelativeChains A).X 3 => k z) ((integralRelativeChainSequence A).g.comm 4 3)
  change (integralRelativeChains A).d 4 3 ((integralRelativeChainSequence A).g.f 4 z) =
    (integralRelativeChainSequence A).g.f 3
      ((integralSingularChains (globalLocalOpen d y)).d 4 3 z) at hcomm
  have hb : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 z) := by
    apply (originalRelativeProjection_eq_zero_iff 3 A _).mp
    exact hcomm.symm.trans ((congrArg ((integralRelativeChains A).d 4 3) hz).trans hcycle)
  refine ⟨z, hb, ?_⟩
  have he : originalRelativeFourCycle A z hb = c := Subtype.ext hz
  exact (congrArg (moduleHomologyClass ((integralRelativeChains A).sc 4)) he).trans hc

/-- One actual local chain is chosen BEFORE every cocycle or fiber parameter. -/
def actualArbitraryExceptionalLocalFourChain
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    Chain 4 (globalLocalOpen d y) :=
  Classical.choose (exists_actualArbitraryExceptionalLocalFourChain d z hz y)

theorem actualArbitraryExceptionalLocalFourChain_boundary_supported
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z)
    (y : ActualDoublePoint d) :
    SupportedIn 3 (actualPuncturedLocal d y)
      ((integralSingularChains (globalLocalOpen d y)).d 4 3
        (actualArbitraryExceptionalLocalFourChain d z hz y)) :=
  Classical.choose (Classical.choose_spec (exists_actualArbitraryExceptionalLocalFourChain d z hz y))

theorem actualArbitraryExceptionalLocalFourChain_class
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z)
    (y : ActualDoublePoint d) :
    originalRelativeFourClass (actualPuncturedLocal d y)
      (actualArbitraryExceptionalLocalFourChain d z hz y)
      (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y) =
        actualArbitraryExceptionalLocalFourClass d z hz y :=
  Classical.choose_spec (Classical.choose_spec (exists_actualArbitraryExceptionalLocalFourChain d z hz y))

/-- The actual inverse class and the same inclusion give an actual global
five-chain with the original z - localImage - d b sign and unchanged C_y carrier. -/
theorem actualArbitraryExceptionalLocalFourChain_global_comparison
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z)
    (y : ActualDoublePoint d) :
    HomologousModulo 4 (ActualExceptionalComplement d y)
      z
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
        (actualArbitraryExceptionalLocalFourChain d z hz y)) := by
  apply (originalRelativeFourClass_eq_iff (ActualExceptionalComplement d y) _ _
    (actualArbitraryExceptionalAmbientFourChain_boundary_supported d z hz y)
    (originalRelativeFourChain_map_boundary_supported (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y) (actualArbitraryExceptionalLocalFourChain d z hz y)
      (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y))).mp
  have h : integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y)
      (originalRelativeFourClass (actualPuncturedLocal d y)
        (actualArbitraryExceptionalLocalFourChain d z hz y)
        (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y)) =
      originalRelativeFourClass (ActualExceptionalComplement d y)
        z
        (actualArbitraryExceptionalAmbientFourChain_boundary_supported d z hz y) := by
    rw [← actualExceptionalPairExcisionEquiv_toLinearMap]
    change actualExceptionalPairExcisionEquiv 4 d y
      (originalRelativeFourClass (actualPuncturedLocal d y)
        (actualArbitraryExceptionalLocalFourChain d z hz y)
        (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y)) = _
    rw [actualArbitraryExceptionalLocalFourChain_class, actualArbitraryExceptionalLocalFourClass,
      LinearEquiv.apply_symm_apply]
  exact h.symm.trans (originalRelativeFourClass_map (actualLocalInclusionMap d y)
    (actualPuncturedLocalInclusion_mapsTo d y) (actualArbitraryExceptionalLocalFourChain d z hz y)
    (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y))

/-- The SAME chain comparison retains the original local orientation at
EVERY point of the exceptional sphere; its carrier is only enlarged here. -/
theorem actualArbitraryExceptionalLocalFourChain_global_point_comparison
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z)
    (y : ActualDoublePoint d) (s : BlowupSphere) :
    HomologousModulo 4 ({globalExceptionalMap d y s}ᶜ : Set (GlobalBlowup d))
      z
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
        (actualArbitraryExceptionalLocalFourChain d z hz y)) := by
  obtain ⟨b, hb⟩ := actualArbitraryExceptionalLocalFourChain_global_comparison d z hz y
  refine ⟨b, support_mono 4 ?_ _ hb⟩
  intro q hq he
  have he' : q = globalExceptionalMap d y s := he
  exact hq (he'.symm ▸ (show globalExceptionalMap d y s ∈
    range (globalExceptionalMap d y) from ⟨s, rfl⟩))

end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain
end

/- BEGIN ORIGINAL BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison -/

/-!
The SAME original exceptional cocycle caps EVERY original ambient fundamental
four-cycle to the original positive exceptional class. The local chain is the
actual inverse-excision representative already selected from this z. At the
original north point its relative class agrees with the fixed representative,
because BOTH original fundamental cycles have the constructed actual local
class. The original two-set cap descent constructs a three-chain, and actual
sphere localization and the actual local-sphere homotopy equivalence identify
the absolute local cap. The actual global excision five-chain then gives the
literal original global cap class, with all signs unchanged.

No global relative H4 injectivity or equality of arbitrary ambient fundamental
classes is assumed or asserted. The final cocycle conditions are supplied by
the existing actual all-fibers-one construction in a separate joint result.
SOURCE/strict/external verification/adoption are separate statuses.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold CategoryTheory CategoryTheory.Limits ContinuousMap
open scoped Topology Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFundamentalCycle
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualLocalBlowupHomotopy
open KnotHolonomy.ContractRevision20261027.NativeActualPuncturedLocalTopology
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairLocalization
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPairExcision
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalRelativeCocycles
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCapChainTransport
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalLocalCapChain
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalCubeSmallBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualTwoSetCapDescent
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalPositiveCap
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation
open KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalLocalChain
open KnotHolonomy.ContractRevision20261027.NativeActualArbitraryAmbientLocalClass
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalFourChain_north_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapTwoChain,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapTwoChain_cycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCap_comparison,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapKernelCycle,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapH2Class,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapH2Class_eq_fixed,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalLocalCapH2Class_eq_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison.actualArbitraryExceptionalGlobalCap_represents_exceptional
  ] do
    if env.contains name then
      throwError "Actual arbitrary ambient exceptional cap already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison

variable {K : Representative}

private theorem support_mono {X : Type} [TopologicalSpace X] (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B c := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

private theorem supported_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (c : Chain n X) (hc : SupportedIn n A c) :
    SupportedIn n B ((integralSingularChainMap f).f n c) := by
  rw [SupportedIn, ← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_map n f hf hc

private theorem inclusion_puncture (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : globalLocalOpen d y) :
    MapsTo (actualLocalInclusionMap d y) ({p}ᶜ : Set (globalLocalOpen d y))
      ({actualLocalInclusionMap d y p}ᶜ : Set (GlobalBlowup d)) :=
  fun _ hx => (globalLocalSiteInclusion_isOpenEmbedding d y).injective.ne hx

private theorem inclusion_local_injective (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : globalLocalOpen d y) :
    Injective (integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (inclusion_puncture d y p)) := by
  let E := actualExceptionalNeighborhoodHomeomorph d y
  let M := integralLocalHomologyHomeomorphIso 4 E p
  have hp : actualLocalInclusionMap d y p ∈ ActualExceptionalNeighborhood d y := ⟨p, rfl⟩
  let N := integralLocalHomologyNeighborhoodIso 4 (actualLocalInclusionMap d y p)
    (ActualExceptionalNeighborhood d y) (actualExceptionalNeighborhood_isOpen d y) hp
  have hm : integralRelativeHomologyMap 4 (actualLocalInclusionMap d y)
      (inclusion_puncture d y p) = N.hom.hom.comp M.hom.hom := by
    change integralRelativeHomologyMap 4 _ _ =
      (integralRelativeHomologyMap 4 (singularSubspaceInclusion
        (ActualExceptionalNeighborhood d y)) _).comp
        (integralRelativeHomologyMap 4 (toContinuousMap E) (fun _ hx => E.injective.ne hx))
    rw [← integralRelativeHomologyMap_comp]
    rfl
  rw [hm]
  exact N.toLinearEquiv.injective.comp M.toLinearEquiv.injective

private theorem boundary_to_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    OriginalBoundary d ⊆ ({q}ᶜ : Set (GlobalBlowup d)) := by
  intro x hx he
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq (he ▸ hx)

private theorem same_four_class {X : Type} [TopologicalSpace X]
    (A : Set X) (c e : Chain 4 X)
    (hc : SupportedIn 3 A ((integralSingularChains X).d 4 3 c))
    (he : SupportedIn 3 A ((integralSingularChains X).d 4 3 e)) (h : c = e) :
    originalRelativeFourClass A c hc = originalRelativeFourClass A e he := by
  subst e
  rfl

private theorem ambient_point_class (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (q : GlobalBlowup d) (hq : (𝓡∂ 4).IsInteriorPoint q)
    (hb : SupportedIn 3 ({q}ᶜ : Set (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3 z)) :
    originalRelativeFourClass ({q}ᶜ : Set (GlobalBlowup d)) z hb =
      actualOriginalAmbientLocalFourClass d q hq := by
  have h := actualAmbientFundamental_local_class_eq d z hz q hq
  rw [originalRelativeFourClass_map] at h
  apply Eq.trans ?_ h
  apply same_four_class
  symm
  rw [integralSingularChainMap_id]
  rfl

/-- Actual local H4 equality at the original north point, for EVERY original
ambient fundamental chain. No equality in global relative H4 is used. -/
theorem actualArbitraryExceptionalLocalFourChain_north_comparison
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    HomologousModulo 4
      ({globalExceptionalLocal d y (northSphere 0)}ᶜ : Set (globalLocalOpen d y))
      (actualArbitraryExceptionalLocalFourChain d z hz y)
      (actualExceptionalLocalFourChain d y) := by
  let p := globalExceptionalLocal d y (northSphere 0)
  let I := actualLocalInclusionMap d y
  let q := I p
  let A : Set (globalLocalOpen d y) := {p}ᶜ
  let B : Set (GlobalBlowup d) := {q}ᶜ
  let c := actualArbitraryExceptionalLocalFourChain d z hz y
  let e := actualExceptionalLocalFourChain d y
  let w := actualOriginalAmbientBoundaryFourChain d
  have hA : actualPuncturedLocal d y ⊆ A := by
    rw [show A = actualPuncturedLocal d y ∪ actualExceptionalLocalSpherePuncture d y false
      from (actualExceptionalLocalPuncture_union d y false).symm]
    exact subset_union_left
  have hc : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 c) :=
    support_mono 3 hA _ (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y)
  have he : SupportedIn 3 A ((integralSingularChains (globalLocalOpen d y)).d 4 3 e) :=
    support_mono 3 hA _ (actualExceptionalLocalFourChain_boundary_supported d y)
  have hq : (𝓡∂ 4).IsInteriorPoint q := globalLocalSite_interior d y p
  have hB := boundary_to_point d q hq
  have hzB : SupportedIn 3 B ((integralSingularChains (GlobalBlowup d)).d 4 3 z) :=
    support_mono 3 hB _ hz.1
  have hwB : SupportedIn 3 B ((integralSingularChains (GlobalBlowup d)).d 4 3 w) :=
    support_mono 3 hB _ (actualOriginalAmbientBoundaryFourChain_boundary_supported d)
  let hI := inclusion_puncture d y p
  have hIc := originalRelativeFourChain_map_boundary_supported I hI c hc
  have hIe := originalRelativeFourChain_map_boundary_supported I hI e he
  have hZc : originalRelativeFourClass B z hzB =
      integralRelativeHomologyMap 4 I hI (originalRelativeFourClass A c hc) := by
    have h := (originalRelativeFourClass_eq_iff B z
      ((integralSingularChainMap I).f 4 c) hzB hIc).mpr
        (actualArbitraryExceptionalLocalFourChain_global_point_comparison d z hz y (northSphere 0))
    exact h.trans (originalRelativeFourClass_map I hI c hc).symm
  have hWe : originalRelativeFourClass B w hwB =
      integralRelativeHomologyMap 4 I hI (originalRelativeFourClass A e he) := by
    have h := (originalRelativeFourClass_eq_iff B w
      ((integralSingularChainMap I).f 4 e) hwB hIe).mpr
        (actualExceptionalLocalFourChain_global_point_comparison d y (northSphere 0))
    exact h.trans (originalRelativeFourClass_map I hI e he).symm
  apply (originalRelativeFourClass_eq_iff A c e hc he).mp
  apply inclusion_local_injective d y p
  rw [← hZc, ← hWe]
  exact (ambient_point_class d z hz q hq hzB).trans
    (ambient_point_class d w (actualOriginalAmbientBoundaryFourChain_fundamental d)
      q hq hwB).symm

private theorem local_phi_relative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    RelativeCocycleTwo (actualPuncturedLocal d y)
      (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom) := by
  constructor
  · intro c hc
    exact hφ.1 _ (supported_map 2 (actualLocalInclusionMap d y)
      (actualPuncturedLocalInclusion_mapsTo d y) c hc)
  · intro b
    have h := congrArg (fun k : (integralSingularChains (globalLocalOpen d y)).X 3 ⟶
        (integralSingularChains (GlobalBlowup d)).X 2 => k b)
      ((integralSingularChainMap (actualLocalInclusionMap d y)).comm 3 2)
    change (integralSingularChains (GlobalBlowup d)).d 3 2
      ((integralSingularChainMap (actualLocalInclusionMap d y)).f 3 b) =
        (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
          ((integralSingularChains (globalLocalOpen d y)).d 3 2 b) at h
    change φ ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2
      ((integralSingularChains (globalLocalOpen d y)).d 3 2 b)) = 0
    rw [← h]
    exact hφ.2 _

/-- Literal original cap of the SAME phi and the actual c_z chosen above. -/
def actualArbitraryExceptionalLocalCapTwoChain
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d)) : Chain 2 (globalLocalOpen d y) :=
  capTwoFour (globalLocalOpen d y)
    (φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom)
    (actualArbitraryExceptionalLocalFourChain d z hz y)

theorem actualArbitraryExceptionalLocalCapTwoChain_cycle
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    (integralSingularChains (globalLocalOpen d y)).d 2 1
      (actualArbitraryExceptionalLocalCapTwoChain d z hz y φ) = 0 :=
  originalCapTwoFour_cycle_of_relative (actualPuncturedLocal d y)
    (actualArbitraryExceptionalLocalFourChain d z hz y)
    (actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y)
    _ (local_phi_relative d y φ hφ)

/-- The existing original two-set descent constructs the actual cap comparison
three-chain. Both four-chain boundaries already lie in the SAME first carrier. -/
theorem actualArbitraryExceptionalLocalCap_comparison
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    HomologousModulo 2 (actualExceptionalLocalSpherePuncture d y false)
      (actualArbitraryExceptionalLocalCapTwoChain d z hz y φ)
      (actualExceptionalLocalCapTwoChain d y φ) := by
  let A := actualPuncturedLocal d y
  let B := actualExceptionalLocalSpherePuncture d y false
  let c := actualArbitraryExceptionalLocalFourChain d z hz y
  let e := actualExceptionalLocalFourChain d y
  let ψ := φ.comp ((integralSingularChainMap (actualLocalInclusionMap d y)).f 2).hom
  have hc : (integralSingularChains (globalLocalOpen d y)).d 4 3 c ∈
      integralSingularSmallChains 3 (twoSetCover A B) := by
    rw [integralSingularTwoSetSmallChains_eq]
    have h := actualArbitraryExceptionalLocalFourChain_boundary_supported d z hz y
    rw [SupportedIn, ← integralSingularChainsIn_eq_range] at h
    exact (show integralSingularChainsIn 3 A ≤
      integralSingularChainsIn 3 A ⊔ integralSingularChainsIn 3 B from le_sup_left) h
  have he : (integralSingularChains (globalLocalOpen d y)).d 4 3 e ∈
      integralSingularSmallChains 3 (twoSetCover A B) := by
    rw [integralSingularTwoSetSmallChains_eq]
    have h := actualExceptionalLocalFourChain_boundary_supported d y
    rw [SupportedIn, ← integralSingularChainsIn_eq_range] at h
    exact (show integralSingularChainsIn 3 A ≤
      integralSingularChainsIn 3 A ⊔ integralSingularChainsIn 3 B from le_sup_left) h
  obtain ⟨b, hb⟩ := actualArbitraryExceptionalLocalFourChain_north_comparison d z hz y
  have herror : SupportedIn 4 (A ∪ B)
      (c - e - (integralSingularChains (globalLocalOpen d y)).d 5 4 b) := by
    rw [show A ∪ B = ({globalExceptionalLocal d y (northSphere 0)}ᶜ :
      Set (globalLocalOpen d y)) from actualExceptionalLocalPuncture_union d y false]
    exact hb
  obtain ⟨N, _, hN⟩ := exists_originalTwoSetCapDescentWitness A B
    (actualPuncturedLocal_isOpen d y) (actualExceptionalLocalSpherePuncture_isOpen d y false)
    ψ (local_phi_relative d y φ hφ) c e b hc he herror
  refine ⟨originalCapTwoFive ψ
    (b + integralSingularSubdivisionIterateHomotopy 4 N
      (c - e - (integralSingularChains (globalLocalOpen d y)).d 5 4 b)), ?_⟩
  exact hN

private theorem homologous_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (c e : Chain 2 X) (h : HomologousModulo 2 A c e) :
    HomologousModulo 2 B ((integralSingularChainMap f).f 2 c)
      ((integralSingularChainMap f).f 2 e) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨(integralSingularChainMap f).f 3 b, ?_⟩
  have ht := supported_map 2 f hf _ hb
  have hd := congrArg (fun k : (integralSingularChains X).X 3 ⟶
      (integralSingularChains Y).X 2 => k b) ((integralSingularChainMap f).comm 3 2)
  change (integralSingularChains Y).d 3 2 ((integralSingularChainMap f).f 3 b) =
    (integralSingularChainMap f).f 2 ((integralSingularChains X).d 3 2 b) at hd
  simpa only [map_sub, ← hd] using ht

private theorem sc_two_boundary {X : Type} [TopologicalSpace X]
    (c : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    (integralSingularChains X).d 2 1 c.val = 0 := by
  have h := c.property
  change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c.val = 0 at h
  rwa [ChainComplex.next_nat_succ 1] at h

def actualArbitraryExceptionalLocalCapKernelCycle
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    LinearMap.ker ((integralSingularChains (globalLocalOpen d y)).sc 2).g.hom :=
  ⟨actualArbitraryExceptionalLocalCapTwoChain d z hz y φ, by
    change (integralSingularChains (globalLocalOpen d y)).d 2
      ((ComplexShape.down ℕ).next 2) _ = 0
    rw [ChainComplex.next_nat_succ 1]
    exact actualArbitraryExceptionalLocalCapTwoChain_cycle d z hz y φ hφ⟩

def actualArbitraryExceptionalLocalCapH2Class
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    integralSingularHomology 2 (globalLocalOpen d y) :=
  moduleHomologyClass ((integralSingularChains (globalLocalOpen d y)).sc 2)
    (actualArbitraryExceptionalLocalCapKernelCycle d z hz y φ hφ)

/-- Actual sphere localization turns the point-relative cap comparison into
absolute local H2 equality, with the SAME phi and its two actual caps. -/
theorem actualArbitraryExceptionalLocalCapH2Class_eq_fixed
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ) :
    actualArbitraryExceptionalLocalCapH2Class d z hz y φ hφ =
      actualExceptionalLocalCapH2Class d y φ hφ := by
  let A : Set BlowupSphere := {northSphere 0}ᶜ
  let F : (integralSingularChains (globalLocalOpen d y)).sc 2 ⟶
      (integralSingularChains BlowupSphere).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (integralSingularChainMap (actualLocalSphereMap d y))
  let c := moduleCycleMap F (actualArbitraryExceptionalLocalCapKernelCycle d z hz y φ hφ)
  let e := moduleCycleMap F (actualExceptionalLocalCapKernelCycle d y φ hφ)
  have hmapc : integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualArbitraryExceptionalLocalCapH2Class d z hz y φ hφ) =
        moduleHomologyClass ((integralSingularChains BlowupSphere).sc 2) c :=
    moduleHomologyClass_map F (actualArbitraryExceptionalLocalCapKernelCycle d z hz y φ hφ)
  have hmape : integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualExceptionalLocalCapH2Class d y φ hφ) =
        moduleHomologyClass ((integralSingularChains BlowupSphere).sc 2) e :=
    moduleHomologyClass_map F (actualExceptionalLocalCapKernelCycle d y φ hφ)
  have hc : SupportedIn 1 A ((integralSingularChains BlowupSphere).d 2 1 c.val) := by
    rw [sc_two_boundary c]
    exact Submodule.zero_mem _
  have he : SupportedIn 1 A ((integralSingularChains BlowupSphere).d 2 1 e.val) := by
    rw [sc_two_boundary e]
    exact Submodule.zero_mem _
  have hrel : HomologousModulo 2 A c.val e.val :=
    homologous_map (actualLocalSphereMap d y)
      (show MapsTo (actualLocalSphereMap d y) (actualExceptionalLocalSpherePuncture d y false)
        ({northSphere 0}ᶜ : Set BlowupSphere) from fun _ hx => hx) _ _
      (actualArbitraryExceptionalLocalCap_comparison d z hz y φ hφ)
  have hclass := (originalRelativeTwoClass_eq_iff A c.val e.val hc he).mpr hrel
  apply (actualGlobalLocalHomologySphereEquiv 2 d y).injective
  change integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualArbitraryExceptionalLocalCapH2Class d z hz y φ hφ) =
    integralSingularHomologyMap 2 (actualLocalSphereMap d y)
      (actualExceptionalLocalCapH2Class d y φ hφ)
  apply (spherePointGlobalToLocalZ (northSphere 0)).injective
  change integralAbsoluteToRelative 2 A
      (integralSingularHomologyMap 2 (actualLocalSphereMap d y)
        (actualArbitraryExceptionalLocalCapH2Class d z hz y φ hφ)) =
    integralAbsoluteToRelative 2 A
      (integralSingularHomologyMap 2 (actualLocalSphereMap d y)
        (actualExceptionalLocalCapH2Class d y φ hφ))
  rw [hmapc, hmape, originalAbsoluteTwoCycle_relative_class,
    originalAbsoluteTwoCycle_relative_class]
  exact hclass

theorem actualArbitraryExceptionalLocalCapH2Class_eq_exceptional
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (hfiber : ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
      (hR : rho < (disjointDoublePointSites d y).radius),
      φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) :
    actualArbitraryExceptionalLocalCapH2Class d z hz y φ hφ =
      actualLocalExceptionalClass d y :=
  (actualArbitraryExceptionalLocalCapH2Class_eq_fixed d z hz y φ hφ).trans
    (actualExceptionalLocalCapH2Class_eq_exceptional d y φ hφ hfiber)

/-- The original global cap represents the original positive exceptional class
for EVERY original ambient fundamental cycle. Its comparison five-chain is
actually supplied by inverse excision, rather than retained as a hypothesis. -/
theorem actualArbitraryExceptionalGlobalCap_represents_exceptional
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (φ : Cochain 2 (GlobalBlowup d))
    (hC : RelativeCocycleTwo (ActualExceptionalComplement d y) φ)
    (hB : RelativeCocycleTwo (OriginalBoundary d) φ)
    (hfiber : ∀ (south : Bool) (a : ℂ) (rho : ℝ) (hrho : 0 < rho)
      (hR : rho < (disjointDoublePointSites d y).radius),
      φ (actualExceptionalFiberDiskChain d y south a rho hrho hR) = 1) :
    RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) (exceptionalClass d y) := by
  obtain ⟨b, hb⟩ := actualArbitraryExceptionalLocalFourChain_global_comparison d z hz y
  have hcap : (integralSingularChains (GlobalBlowup d)).d 3 2 (originalCapTwoFive φ b) =
      capTwoFour (GlobalBlowup d) φ z -
        (integralSingularChainMap (actualLocalInclusionMap d y)).f 2
          (actualArbitraryExceptionalLocalCapTwoChain d z hz y φ) := by
    have h := originalCapTwoFour_relative_chain_difference (ActualExceptionalComplement d y)
      φ hC z ((integralSingularChainMap (actualLocalInclusionMap d y)).f 4
        (actualArbitraryExceptionalLocalFourChain d z hz y)) b hb
    exact h.trans (congrArg (fun c : Chain 2 (GlobalBlowup d) =>
      capTwoFour (GlobalBlowup d) φ z - c)
      (originalCapTwoFour_natural (actualLocalInclusionMap d y) φ
        (actualArbitraryExceptionalLocalFourChain d z hz y)).symm)
  let G : LinearMap.ker ((integralSingularChains (GlobalBlowup d)).sc 2).g.hom :=
    ⟨capTwoFour (GlobalBlowup d) φ z, by
      change (integralSingularChains (GlobalBlowup d)).d 2 ((ComplexShape.down ℕ).next 2) _ = 0
      rw [ChainComplex.next_nat_succ 1]
      exact originalCapTwoFour_cycle_of_relative (OriginalBoundary d) z hz.1 φ hB⟩
  let F : (integralSingularChains (globalLocalOpen d y)).sc 2 ⟶
      (integralSingularChains (GlobalBlowup d)).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (integralSingularChainMap (actualLocalInclusionMap d y))
  let L := moduleCycleMap F (actualArbitraryExceptionalLocalCapKernelCycle d z hz y φ hC)
  have hL : moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L =
      exceptionalClass d y := by
    have h := moduleHomologyClass_map F (actualArbitraryExceptionalLocalCapKernelCycle d z hz y φ hC)
    change integralSingularHomologyMap 2 (actualLocalInclusionMap d y)
      (actualArbitraryExceptionalLocalCapH2Class d z hz y φ hC) =
      moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L at h
    rw [actualArbitraryExceptionalLocalCapH2Class_eq_exceptional d z hz y φ hC hfiber,
      actualLocalExceptionalClass_global_image] at h
    exact h.symm
  have hGL : moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) G =
      moduleHomologyClass ((integralSingularChains (GlobalBlowup d)).sc 2) L := by
    have h := moduleHomologyClass_eq_iff ((integralSingularChains (GlobalBlowup d)).sc 2) G L
    change (_ = _ ↔ ∃ a : (integralSingularChains (GlobalBlowup d)).X ((ComplexShape.down ℕ).prev 2),
      (integralSingularChains (GlobalBlowup d)).d ((ComplexShape.down ℕ).prev 2) 2 a =
        G.val - L.val) at h
    have h3 := h.trans (congrArg (fun i =>
      ∃ a : (integralSingularChains (GlobalBlowup d)).X i,
        (integralSingularChains (GlobalBlowup d)).d i 2 a = G.val - L.val)
      (ChainComplex.prev ℕ 2)).to_iff
    exact h3.mpr ⟨originalCapTwoFive φ b, hcap⟩
  have hr := originalAbsoluteTwoCycle_class_represents G
  rw [hGL, hL] at hr
  exact hr

end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison
end

/- BEGIN ORIGINAL BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm -/

/-!
The original intersection form, for EVERY original ambient fundamental z4
and EVERY Q satisfying the original RealizesIntersection predicate.

For each original exceptional component choose the already constructed SAME
supported cocycle, with its actual all-fiber normalization and actual values
on every representing cycle.  The arbitrary-z4 cap comparison supplies its
positive exceptional cap class.  Thus the original intrinsic characterization
itself forces the negative coordinate pairing for the original Q.

No global fundamental-chain uniqueness, cap matrix, alternate Q, fixed z4,
orientation change, or conditional normal Euler conclusion is substituted.
The original arbitrary Q hypothesis is exactly the original contract's
RealizesIntersection hypothesis; the missing cap input is actually supplied.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation
open KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm.actualArbitraryIntersectionForm_exceptional_row,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm.actualArbitraryIntersectionForm_apply,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm.actualArbitraryIntersectionForm_exceptional,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm.actualArbitraryIntersectionForm_unique
  ] do
    if env.contains name then
      throwError "Original arbitrary intersection comparison already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm

variable {K : Representative}

private theorem exists_actual_two_representative (d : ImmersedDisk K)
    (k : integralSingularHomology 2 (GlobalBlowup d)) :
    ∃ c : Chain 2 (GlobalBlowup d), RepresentsH2 c k := by
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective
    ((integralSingularChains (GlobalBlowup d)).sc 2) k
  refine ⟨c.val, ?_⟩
  have hr := originalAbsoluteTwoCycle_class_represents c
  rw [hc] at hr
  exact hr

/-- The same actual cocycle supplies the positive cap and negative evaluation
simultaneously, for every original z4,Q and every original second argument. -/
theorem actualArbitraryIntersectionForm_exceptional_row
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) (y : ActualDoublePoint d)
    (k : integralSingularHomology 2 (GlobalBlowup d)) :
    Q (exceptionalClass d y) k = -actualGlobalH2ExceptionalCoordinates d k y := by
  obtain ⟨φ, hC, hB, hvalues, _, hfiber⟩ :=
    exists_actualExceptionalSupportedCocycle_allFibers_one d y
  have hcap := actualArbitraryExceptionalGlobalCap_represents_exceptional
    d z hz y φ hC hB hfiber
  obtain ⟨c, hc⟩ := exists_actual_two_representative d k
  exact (hQ.2 φ (exceptionalClass d y) k c hB hcap hc).trans
    (hvalues c k hc)

/-- The original bilinear form is forced on the ENTIRE original H2, not only
on selected cycles. The empty actual double-point index is retained. -/
theorem actualArbitraryIntersectionForm_apply
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q)
    (h k : integralSingularHomology 2 (GlobalBlowup d)) :
    Q h k = -(∑ y : ActualDoublePoint d,
      actualGlobalH2ExceptionalCoordinates d h y * actualGlobalH2ExceptionalCoordinates d k y) := by
  classical
  have hh : exceptionalCombination d (actualGlobalH2ExceptionalCoordinates d h) = h := by
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    exact actualGlobalH2ExceptionalCoordinates_combination d (actualGlobalH2ExceptionalCoordinates d h)
  calc
    Q h k = ∑ y : ActualDoublePoint d,
        actualGlobalH2ExceptionalCoordinates d h y * Q (exceptionalClass d y) k := by
      conv_lhs => rw [← hh]
      change Q (∑ y : ActualDoublePoint d,
        actualGlobalH2ExceptionalCoordinates d h y • exceptionalClass d y) k = _
      rw [map_sum]
      simp only [LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, Int.zsmul_eq_mul]
    _ = _ := by
      simp_rw [actualArbitraryIntersectionForm_exceptional_row d z hz Q hQ]
      simp only [mul_neg, Finset.sum_neg_distrib]

/-- Actual original exceptional classes keep the original negative diagonal
for every original Q and every original fundamental chain realizing it. -/
theorem actualArbitraryIntersectionForm_exceptional
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) (y t : ActualDoublePoint d) :
    Q (exceptionalClass d y) (exceptionalClass d t) = if y = t then -1 else 0 := by
  classical
  rw [actualArbitraryIntersectionForm_exceptional_row d z hz Q hQ,
    actualGlobalH2ExceptionalCoordinates_exceptional]
  by_cases h : y = t
  · subst t
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- The SAME original cap characterization gives independence of all
admitted choices of original z4 and Q, without assuming global H4 uniqueness. -/
theorem actualArbitraryIntersectionForm_unique
    (d : ImmersedDisk K) (z z' : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (hz' : AmbientFundamentalCycle d z')
    (Q Q' : IntersectionForm d) (hQ : RealizesIntersection d z Q)
    (hQ' : RealizesIntersection d z' Q') : Q = Q' := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro k
  rw [actualArbitraryIntersectionForm_apply d z hz Q hQ,
    actualArbitraryIntersectionForm_apply d z' hz' Q' hQ']

end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm
end

/- BEGIN ORIGINAL BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality -/

/-!
Full ORIGINAL degree-two Poincare duality and original intersection-form
realization for EVERY original AmbientFundamentalCycle d z.

The new actual arbitrary-z cap comparison supplies the SAME supported
exceptional cocycles with their positive cap and negative evaluation.  For
an arbitrary original relative cocycle, subtract its actual exceptional
combination and use the existing relative primitive construction on that
same difference.  The original AW coboundary formula applies to the actual
boundary-supported z.  This proves cap coordinates, surjectivity and both
kernel implications, then the literal original RealizesIntersection clause.

Only the original d,z,hz are inputs. No global H4 injectivity, global class
uniqueness, cap matrix, alternate orientation or desired PD premise is used.
This is a new universal proof using the existing fixed-chain proof's
algebraic construction. It is NOT an analytic/characteristic Euler result,
full Thom--Euler, strict qualification, external restoration or adoption.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction
open KnotHolonomy.ContractRevision20261027.NativeActualExceptionalFiberNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualArbitraryExceptionalCapComparison
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalPoincareDuality
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality.actualArbitraryAmbientCapClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality.actualArbitraryAmbientCapClass_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality.actualArbitraryAmbientCapClass_coordinates,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality.actualArbitraryPoincareDuality,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality.actualArbitraryRealizesIntersection
  ] do
    if env.contains name then
      throwError "Original arbitrary fundamental-chain PD already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality

universe u
variable {X : Type u} [TopologicalSpace X]
variable {K : Representative}

private def originalCapCochainAdditive :
    Cochain 2 X →+ (Chain 4 X →ₗ[ℤ] Chain 2 X) where
  toFun := capTwoFour X
  map_zero' := by
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [originalCapTwoFour_simplex, LinearMap.zero_apply, zero_zsmul]
  map_add' := by
    intro φ χ
    apply (integralSingularChainBasis 4 X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [originalCapTwoFour_simplex, LinearMap.add_apply, add_zsmul]

/-- Pin the actual integer-module dictionaries before converting the SAME
additive map. This is the existing literal cochain-interface construction. -/
private def actualIntegerLinearMap {V W : Type*}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa only [Int.cast_id, RingHom.id_apply] using (map_intCast_smul f ℤ ℤ n v)

private def originalCapCochainLinear :
    Cochain 2 X →ₗ[ℤ] (Chain 4 X →ₗ[ℤ] Chain 2 X) :=
  actualIntegerLinearMap originalCapCochainAdditive

private abbrev ambientCocycles (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :=
  actualOriginalRelativeTwoCocycles (OriginalBoundary d)

private def ambientCapCyclesAdditive (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :
    ambientCocycles d z hz →+ integralSingularCycles 1 (GlobalBlowup d) where
  toFun φ := ⟨capTwoFour (GlobalBlowup d) φ.val z,
    originalCapTwoFour_cycle_of_relative (OriginalBoundary d)
      z
      hz.1 φ.val φ.property⟩
  map_zero' := by
    apply Subtype.ext
    exact LinearMap.congr_fun originalCapCochainLinear.map_zero
      z
  map_add' := by
    intro φ χ
    apply Subtype.ext
    exact LinearMap.congr_fun (originalCapCochainLinear.map_add φ.val χ.val)
      z

private def ambientCapCycles (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :
    ambientCocycles d z hz →ₗ[ℤ] integralSingularCycles 1 (GlobalBlowup d) where
  toFun := ambientCapCyclesAdditive d z hz
  map_add' := (ambientCapCyclesAdditive d z hz).map_add
  map_smul' := by
    intro n φ
    simpa only [Int.cast_id, RingHom.id_apply] using (map_intCast_smul (ambientCapCyclesAdditive d z hz) ℤ ℤ n φ)

/-- The literal cap of the given original fundamental chain and given cochain. -/
def actualArbitraryAmbientCapClass (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :
    actualOriginalRelativeTwoCocycles (OriginalBoundary d) →ₗ[ℤ]
      integralSingularHomology 2 (GlobalBlowup d) :=
  (actualOriginalTwoCycleClass (GlobalBlowup d)).comp (ambientCapCycles d z hz)

theorem actualArbitraryAmbientCapClass_represents (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (φ : actualOriginalRelativeTwoCocycles (OriginalBoundary d)) :
    RepresentsH2
      (capTwoFour (GlobalBlowup d) φ.val z)
      (actualArbitraryAmbientCapClass d z hz φ) :=
  actualOriginalTwoCycleClass_represents (ambientCapCycles d z hz φ)

private theorem capClass_iff (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (φ : ambientCocycles d z hz)
    (h : integralSingularHomology 2 (GlobalBlowup d)) :
    actualArbitraryAmbientCapClass d z hz φ = h ↔
      RepresentsH2
        (capTwoFour (GlobalBlowup d) φ.val z) h :=
  (actualOriginalRepresentsH2_iff_class _ (ambientCapCycles d z hz φ).property h).symm

/-- Select only from the actual SAME-data positive cap endpoint. The displayed
evaluation and cap value are its proved outputs, not premises of this file. -/
private theorem positiveCocycle_exists (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    ∃ φ : ambientCocycles d z hz,
      (∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ.val c = -actualGlobalH2ExceptionalCoordinates d h y) ∧
      actualArbitraryAmbientCapClass d z hz φ = exceptionalClass d y := by
  obtain ⟨φ, hC, hB, hvalues, _, hfiber⟩ :=
    exists_actualExceptionalSupportedCocycle_allFibers_one d y
  refine ⟨⟨φ, hB⟩, hvalues, ?_⟩
  exact (capClass_iff d z hz ⟨φ, hB⟩ (exceptionalClass d y)).mpr
    (actualArbitraryExceptionalGlobalCap_represents_exceptional d z hz y φ hC hB hfiber)

private def positiveCocycle (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    ambientCocycles d z hz :=
  Classical.choose (positiveCocycle_exists d z hz y)

private theorem positiveCocycle_values (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d)
    (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d))
    (hc : RepresentsH2 c h) :
    (positiveCocycle d z hz y).val c = -actualGlobalH2ExceptionalCoordinates d h y :=
  (Classical.choose_spec (positiveCocycle_exists d z hz y)).1 c h hc

private theorem positiveCocycle_cap (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (y : ActualDoublePoint d) :
    actualArbitraryAmbientCapClass d z hz (positiveCocycle d z hz y) = exceptionalClass d y :=
  (Classical.choose_spec (positiveCocycle_exists d z hz y)).2

private def cocycleCombination (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) (a : ActualDoublePoint d → ℤ) :
    ambientCocycles d z hz :=
  ∑ y : ActualDoublePoint d, a y • positiveCocycle d z hz y

private def cochainAt (A : Set X) (c : Chain 2 X) :
    actualOriginalRelativeTwoCocycles A →ₗ[ℤ] ℤ where
  toFun φ := φ.val c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cocycleCombination_values (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (a : ActualDoublePoint d → ℤ) (c : Chain 2 (GlobalBlowup d))
    (h : integralSingularHomology 2 (GlobalBlowup d)) (hc : RepresentsH2 c h) :
    (cocycleCombination d z hz a).val c =
      -(∑ y : ActualDoublePoint d, a y * actualGlobalH2ExceptionalCoordinates d h y) := by
  calc
    _ = ∑ y : ActualDoublePoint d, a y • (positiveCocycle d z hz y).val c := by
      change cochainAt (OriginalBoundary d) c
        (∑ y : ActualDoublePoint d, a y • positiveCocycle d z hz y) = _
      simp only [map_sum, map_zsmul]
      rfl
    _ = ∑ y : ActualDoublePoint d, a y • (-actualGlobalH2ExceptionalCoordinates d h y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [positiveCocycle_values d z hz y c h hc]
    _ = _ := by
      simp only [Int.zsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]

private theorem cocycleCombination_cap (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (a : ActualDoublePoint d → ℤ) :
    actualArbitraryAmbientCapClass d z hz (cocycleCombination d z hz a) = exceptionalCombination d a := by
  change actualArbitraryAmbientCapClass d z hz
      (∑ y : ActualDoublePoint d, a y • positiveCocycle d z hz y) =
    ∑ y : ActualDoublePoint d, a y • exceptionalClass d y
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_zsmul, positiveCocycle_cap]

/-- Every given relative cocycle has the original cap coordinates determined
by its actual values on the original exceptional classes. The missing
cohomological comparison is filled by an ACTUAL relative primitive. -/
theorem actualArbitraryAmbientCapClass_coordinates (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z)
    (φ : actualOriginalRelativeTwoCocycles (OriginalBoundary d))
    (y : ActualDoublePoint d) :
    actualGlobalH2ExceptionalCoordinates d (actualArbitraryAmbientCapClass d z hz φ) y =
      -actualOriginalCocycleEvaluation φ.val φ.property.2 (exceptionalClass d y) := by
  let α := actualOriginalCocycleEvaluation φ.val φ.property.2
  let a : ActualDoublePoint d → ℤ := fun z => -α (exceptionalClass d z)
  let χ := cocycleCombination d z hz a
  let δ : ambientCocycles d z hz := φ - χ
  have hzero : ∀ c : Chain 2 (GlobalBlowup d),
      (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 → δ.val c = 0 := by
    intro c hc
    let h := actualOriginalTwoCycleClass (GlobalBlowup d) ⟨c, hc⟩
    have hr : RepresentsH2 c h := actualOriginalTwoCycleClass_represents ⟨c, hc⟩
    have hφc := actualOriginalCocycleEvaluation_exceptional_expansion
      d φ.val φ.property.2 c h hr
    have hχc : χ.val c = φ.val c := by
      change (cocycleCombination d z hz a).val c = φ.val c
      rw [cocycleCombination_values d z hz a c h hr, hφc]
      simp only [a, neg_mul, Finset.sum_neg_distrib, neg_neg]
      apply Finset.sum_congr rfl
      intro z _
      exact mul_comm _ _
    change φ.val c - χ.val c = 0
    exact sub_eq_zero.mpr hχc.symm
  obtain ⟨ψ, hψ, hδ⟩ := actualOriginalRelativeCocyclePrimitive d δ.val δ.property hzero
  have hcapδ : actualArbitraryAmbientCapClass d z hz δ = 0 := by
    apply (capClass_iff d z hz δ 0).mpr
    exact originalCapTwoFour_represents_zero_of_coboundary (OriginalBoundary d)
      z
      hz.1 δ.val ψ hψ hδ
  have hclasses : actualArbitraryAmbientCapClass d z hz φ = actualArbitraryAmbientCapClass d z hz χ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hcapδ
  rw [hclasses]
  change actualGlobalH2ExceptionalCoordinates d
    (actualArbitraryAmbientCapClass d z hz (cocycleCombination d z hz a)) y = _
  rw [cocycleCombination_cap, actualGlobalH2ExceptionalCoordinates_combination]

/-- The entire original PD predicate for EVERY original fundamental chain. Surjectivity and the
reverse kernel implication use the actual family and actual primitive above;
the qualified original cycle/coboundary implications are imported unchanged. -/
theorem actualArbitraryPoincareDuality (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :
    PoincareDualityCondition d z := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    exact originalAmbientFundamental_cap_cycle d z
      hz φ hφ
  · intro h
    let φ := cocycleCombination d z hz (actualGlobalH2ExceptionalCoordinates d h)
    refine ⟨φ.val, φ.property, ?_⟩
    apply (capClass_iff d z hz φ h).mp
    change actualArbitraryAmbientCapClass d z hz
      (cocycleCombination d z hz (actualGlobalH2ExceptionalCoordinates d h)) = h
    rw [cocycleCombination_cap]
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    rw [actualGlobalH2ExceptionalCoordinates_combination]
  · intro φ hφ
    constructor
    · intro hcap
      let Φ : ambientCocycles d z hz := ⟨φ, hφ⟩
      have hcap0 : actualArbitraryAmbientCapClass d z hz Φ = 0 :=
        (capClass_iff d z hz Φ 0).mpr hcap
      have heval : ∀ y : ActualDoublePoint d,
          actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) = 0 := by
        intro y
        have hy := actualArbitraryAmbientCapClass_coordinates d z hz Φ y
        rw [hcap0, map_zero] at hy
        change (0 : ℤ) = -actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) at hy
        exact neg_eq_zero.mp hy.symm
      apply actualOriginalRelativeCocyclePrimitive d φ hφ
      intro c hc
      let h := actualOriginalTwoCycleClass (GlobalBlowup d) ⟨c, hc⟩
      have hr : RepresentsH2 c h := actualOriginalTwoCycleClass_represents ⟨c, hc⟩
      have hexp := actualOriginalCocycleEvaluation_exceptional_expansion d φ hφ.2 c h hr
      simpa only [heval, mul_zero, Finset.sum_const_zero] using hexp
    · intro hprimitive
      exact originalAmbientFundamental_coboundary_cap_zero d
        z
        hz φ hprimitive


/-- The literal original intrinsic pairing characterization for EVERY original z. -/
theorem actualArbitraryRealizesIntersection (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (hz : AmbientFundamentalCycle d z) :
    RealizesIntersection d z
      (actualOriginalIntersectionForm d) := by
  refine ⟨actualArbitraryPoincareDuality d z hz, ?_⟩
  intro φ h k c hφ hcap hc
  have hrepresent := actualArbitraryAmbientCapClass_represents d z hz ⟨φ, hφ⟩
  have hclass : actualArbitraryAmbientCapClass d z hz ⟨φ, hφ⟩ = h := by
    apply (integralSingularHomologyCycleEquiv 1 (GlobalBlowup d)).injective
    exact hrepresent.choose_spec.trans hcap.choose_spec.symm
  have hcoordinate (y : ActualDoublePoint d) :
      actualGlobalH2ExceptionalCoordinates d h y =
        -actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) := by
    have hy := actualArbitraryAmbientCapClass_coordinates d z hz ⟨φ, hφ⟩ y
    rw [hclass] at hy
    exact hy
  rw [actualOriginalIntersectionForm_apply]
  simp_rw [hcoordinate, neg_mul]
  rw [Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∑ y : ActualDoublePoint d,
        actualGlobalH2ExceptionalCoordinates d k y *
          actualOriginalCocycleEvaluation φ hφ.2 (exceptionalClass d y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact mul_comm _ _
    _ = φ c :=
      (actualOriginalCocycleEvaluation_exceptional_expansion d φ hφ.2 c k hc).symm


end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincareDuality
end

/- BEGIN ORIGINAL BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences -/

/-!
Original numerical pairing consequences for every original ambient fundamental
chain, source fundamental chain, admitted intersection form and represented
source class.  The actual arbitrary-chain cap comparison forces the original
form; the existing source localization forces the original source class.
The existing proved inertia and counting arguments are then transported by
those actual equalities, without replacing any original quantified witness.

This is a numerical rank Euler/signature and self-intersection result.  It is
not the analytic normal Euler integral, ambient characteristic Euler, or full
Thom--Euler theorem.  This candidate has not yet passed a native gate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis
open KnotHolonomy.ContractRevision20261027.NativeActualArbitraryIntersectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalIntersectionInertia
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalSurfaceIntersection
open KnotHolonomy.ContractRevision20261027.NativeActualSourceFundamentalSurfaceUniqueness

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences.actualArbitraryIntersectionForm_eq_original,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences.actualArbitraryRealPairing,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences.actualArbitraryIntersectionInertia,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences.actualArbitraryRankEuler_add_signature,
    `KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences.actualArbitrarySourceSelfIntersection
  ] do
    if env.contains name then
      throwError "Original universal pairing consequence already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences

variable {K : Representative}

/-- The actual cap proof forces the SAME intrinsic original form, for every
original z4 and Q, without a global fundamental-class uniqueness premise. -/
theorem actualArbitraryIntersectionForm_eq_original
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) : Q = actualOriginalIntersectionForm d := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro k
  rw [actualArbitraryIntersectionForm_apply d z hz Q hQ,
    actualOriginalIntersectionForm_apply]

/-- Entire original real coefficient space, including the empty index set. -/
theorem actualArbitraryRealPairing
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) (a b : ActualDoublePoint d → ℝ) :
    realPairing d Q a b = -(∑ y : ActualDoublePoint d, a y * b y) := by
  rw [actualArbitraryIntersectionForm_eq_original d z hz Q hQ]
  exact actualOriginalRealPairing d a b

/-- Original supremum indices and signature, transported by actual equality
of forms; no replacement matrix-index definition is introduced. -/
theorem actualArbitraryIntersectionInertia
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) :
    positiveIndex d Q = 0 ∧ negativeIndex d Q = totalDoublePointCount d ∧
      signature d Q = -(totalDoublePointCount d : ℤ) := by
  rw [actualArbitraryIntersectionForm_eq_original d z hz Q hQ]
  exact ⟨actualOriginalPositiveIndex d, actualOriginalNegativeIndex d,
    actualOriginalSignature d⟩

/-- Original numerical alternating-homology-rank Euler identity for every
original Q.  No characteristic or analytic Euler conclusion is inferred. -/
theorem actualArbitraryRankEuler_add_signature
    (d : ImmersedDisk K) (z : Chain 4 (GlobalBlowup d))
    (hz : AmbientFundamentalCycle d z) (Q : IntersectionForm d)
    (hQ : RealizesIntersection d z Q) :
    eulerCharacteristic d + signature d Q = 0 := by
  rw [actualArbitraryIntersectionForm_eq_original d z hz Q hQ]
  exact actualOriginalRankEuler_add_signature d

/-- The original normal-Euler contract's full algebraic quantifier range:
every original z4,z2,Q,s has this SAME signed self-intersection. -/
theorem actualArbitrarySourceSelfIntersection
    (d : ImmersedDisk K) (z4 : Chain 4 (GlobalBlowup d))
    (hz4 : AmbientFundamentalCycle d z4)
    (z2 : Chain 2 (PuncturedSource d)) (hz2 : SourceFundamentalCycle d z2)
    (Q : IntersectionForm d) (hQ : RealizesIntersection d z4 Q)
    (s : integralSingularHomology 2 (GlobalBlowup d))
    (hs : RepresentsSurfaceClass d z2 s) :
    Q s s = -4 * (positiveDoublePointCount d : ℤ) := by
  rw [actualArbitraryIntersectionForm_eq_original d z4 hz4 Q hQ,
    actualSourceFundamental_surfaceClass_coordinates d z2 hz2 hs]
  exact actualOriginalSurfaceCoefficientSelfIntersection d

end KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPairingConsequences
end
