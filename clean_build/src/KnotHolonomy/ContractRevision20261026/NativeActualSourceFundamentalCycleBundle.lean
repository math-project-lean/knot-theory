import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import KnotHolonomy.ContractRevision20261026.NativeActualSourceCapAndLocalChainBundle
import Mathlib.Topology.Order.ProjIcc

/-!
The same original annulus prism as an actual original SourceFundamentalCycle.

This new owner contains eleven exact non-import bodies whose individual
SOURCE checks succeeded. The original qualified SourceCapAndLocalChainBundle
remains external: no existing qualified owner or body is copied here.
BODY_PROVENANCE.json records every source/receipt/log/artifact pin, exact body
slice, import decision and file-end scope closure.

The final body supplies the same original prism at every original intrinsic
interior point, with literal p+r*cube coordinates and original integer and
permutation signs, without a fundamental-class or local-degree input.

This assembled module has not yet received its own whole SOURCE, all-owned
axiom audit, same-source strict check, external restoration or adoption.
Creation-time comments in the exact bodies retain their historical status;
later original receipts record the actual individual SOURCE successes.
Ambient fundamental cycles, full PD/Q, the independent sphere complex-chart
and square-boundary-winding bridge, Thom/normal/ambient Euler, signature,
final intersection, full03.06 and full6-10 remain separate obligations.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeProjection_eq_zero_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeTwoCycle,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeTwoClass,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeTwoClass_eq_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeTwoChain_map_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives.originalRelativeTwoClass_map,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareBoundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalUnitSquareEmbedding,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareShrinkingBlend,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareShrinkingBlend_ne_point,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareBoundary_unit_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareBoundary_localSquare_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalSquareBoundaryShrinkingHomotopy,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking.originalPositiveSquareShrinking_localHomologyMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization.originalSquareChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization.originalSquareBoundaryTwoClass,
    `KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization.originalPositiveSquareShrinking_chainComparison,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion.originalSubspaceInterior_localMap_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion.originalSourceInclusion_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion.originalSourceInclusion_localH2_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_parametrization,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotationBoundaryHomotopy,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_relativeMap_eq_id,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_prismHomologousBoundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.originalSourceAnnulusRotation_prismHomologousAtInterior,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation.exists_originalRotatedSquareInteriorPreimage,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.originalPositiveLoop_interior_fibre,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.originalRotatedAnnulusSquare,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.originalRotatedAnnulusSquare_parametrization,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.originalRotatedAnnulusSquare_interior_fibre,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.originalRotatedAnnulusSquare_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare.exists_originalPuncturedSquareAtEveryInterior,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart.originalSquarePlaneChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart.originalUnitSquareEmbedding_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart.originalGlobalChartPairMap_eq_localIso,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart.originalSquarePlaneChart_localH2_hom,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveClockScale,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveClockScale_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveClockScale_det,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveClockScale_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveClockScale_localH2_identity,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveAffineClock,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveAffineClock_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveAffineClock_self,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveAffineClock_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale.originalPositiveAffineClock_localH2_translation,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalCubeChain_two_map,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalPlaneCubeChain_translate,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalPlaneSquareMap_boundary_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalPlaneCubeChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalSourceCubeChain_inclusion,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalSourceCubeChain_boundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.exists_originalSourceLocalSquareWithRelativeCycle,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport.originalSourceAnnulusTwoChain_localBoundary_supported,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalRotatedAnnulusPlaneSquare,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalRotatedAnnulusPlaneSquare_eq_timeAngle,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalRotatedAnnulusPlaneSquare_punctured_mapsTo,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalSourcePlaneLocalTranslation_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalPositiveAffineClock_localIso_normalized,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.exists_originalRotatedAnnulusPositiveSquareChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport.originalRotatedAnnulusPlaneSquare_localH2_normalized,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceFundamentalCycle.originalRotatedAnnulusSquare_plane_homologousCube,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceFundamentalCycle.originalRotatedAnnulusSquare_source_homologousCube,
    `KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceFundamentalCycle.actualOriginalSourceAnnulusFundamentalCycle
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section SourceFundamentalExactBody01

/-!
Concrete representatives in the ORIGINAL relative integral H2, with an exact
equivalence to the original ExceptionalPairing.HomologousModulo predicate.
The forward implication lifts the original quotient three-chain to an actual
singular three-chain; no representative-lifting or bounding-chain certificate
is an input. Naturality uses the same original map on those same chains.

This supplies the chain/class conversion required by the actual local-square
normalization. It is not itself a fundamental-cycle or local-degree theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

universe u

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original cokernel projection detects the original subspace-chain
image, without replacing its actual carrier or integer coefficients. -/
theorem originalRelativeProjection_eq_zero_iff (n : ℕ) (A : Set X)
    (c : Chain n X) :
    (integralRelativeChainSequence A).g.f n c = 0 ↔ SupportedIn n A c :=
  chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) n c

/-- The projected SAME chain is a cycle in the original quotient complex. -/
def originalRelativeTwoCycle (A : Set X) (c : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c)) :
    LinearMap.ker ((integralRelativeChains A).sc 2).g.hom := by
  refine ⟨(integralRelativeChainSequence A).g.f 2 c, ?_⟩
  change (integralRelativeChains A).d 2 ((ComplexShape.down ℕ).next 2)
    ((integralRelativeChainSequence A).g.f 2 c) = 0
  rw [ChainComplex.next_nat_succ 1]
  have h := congrArg (fun k : (integralSingularChains X).X 2 ⟶
      (integralRelativeChains A).X 1 => k c)
    ((integralRelativeChainSequence A).g.comm 2 1)
  change (integralRelativeChains A).d 2 1
      ((integralRelativeChainSequence A).g.f 2 c) =
    (integralRelativeChainSequence A).g.f 1 ((integralSingularChains X).d 2 1 c) at h
  exact h.trans ((originalRelativeProjection_eq_zero_iff 1 A _).mpr hc)

/-- The original categorical relative H2 class of the SAME original chain. -/
def originalRelativeTwoClass (A : Set X) (c : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c)) :
    integralRelativeHomology 2 A :=
  moduleHomologyClass ((integralRelativeChains A).sc 2)
    (originalRelativeTwoCycle A c hc)

/-- Equality of the SAME original relative classes is equivalent to the
original predicate with an ACTUAL singular three-chain in the ambient space. -/
theorem originalRelativeTwoClass_eq_iff (A : Set X) (c e : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c))
    (he : SupportedIn 1 A ((integralSingularChains X).d 2 1 e)) :
    originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he ↔
      HomologousModulo 2 A c e := by
  have h := moduleHomologyClass_eq_iff ((integralRelativeChains A).sc 2)
    (originalRelativeTwoCycle A c hc) (originalRelativeTwoCycle A e he)
  change (originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he ↔
    ∃ b : (integralRelativeChains A).X ((ComplexShape.down ℕ).prev 2),
      (integralRelativeChains A).d ((ComplexShape.down ℕ).prev 2) 2 b =
        (integralRelativeChainSequence A).g.f 2 c -
          (integralRelativeChainSequence A).g.f 2 e) at h
  have h3 := h.trans (congrArg (fun i =>
    ∃ b : (integralRelativeChains A).X i,
      (integralRelativeChains A).d i 2 b =
        (integralRelativeChainSequence A).g.f 2 c -
          (integralRelativeChainSequence A).g.f 2 e)
    (ChainComplex.prev ℕ 2)).to_iff
  rw [h3]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := chainCokernelπ_surjective
      (integralSingularChainMap (singularSubspaceInclusion A)) 3 b
    refine ⟨a, (originalRelativeProjection_eq_zero_iff 2 A _).mp ?_⟩
    have hcomm := congrArg (fun k : (integralSingularChains X).X 3 ⟶
        (integralRelativeChains A).X 2 => k a)
      ((integralRelativeChainSequence A).g.comm 3 2)
    change (integralRelativeChains A).d 3 2
        ((integralRelativeChainSequence A).g.f 3 a) =
      (integralRelativeChainSequence A).g.f 2 ((integralSingularChains X).d 3 2 a) at hcomm
    change (integralRelativeChainSequence A).g.f 3 a = b at ha
    rw [ha] at hcomm
    have hbound : (integralRelativeChainSequence A).g.f 2 c -
        (integralRelativeChainSequence A).g.f 2 e =
      (integralRelativeChainSequence A).g.f 2 ((integralSingularChains X).d 3 2 a) :=
      hb.symm.trans hcomm
    change (integralRelativeChainSequence A).g.f 2
      (c - e - (integralSingularChains X).d 3 2 a) = 0
    calc
      _ = (integralRelativeChainSequence A).g.f 2 c -
          (integralRelativeChainSequence A).g.f 2 e -
          (integralRelativeChainSequence A).g.f 2 ((integralSingularChains X).d 3 2 a) := by
        rw [map_sub, map_sub]
      _ = 0 := sub_eq_zero.mpr hbound
  · rintro ⟨a, ha⟩
    refine ⟨(integralRelativeChainSequence A).g.f 3 a, ?_⟩
    have hz := (originalRelativeProjection_eq_zero_iff 2 A _).mpr ha
    rw [map_sub, map_sub, sub_eq_zero] at hz
    have hcomm := congrArg (fun k : (integralSingularChains X).X 3 ⟶
        (integralRelativeChains A).X 2 => k a)
      ((integralRelativeChainSequence A).g.comm 3 2)
    change (integralRelativeChains A).d 3 2
        ((integralRelativeChainSequence A).g.f 3 a) =
      (integralRelativeChainSequence A).g.f 2 ((integralSingularChains X).d 3 2 a) at hcomm
    exact hcomm.trans hz.symm

/-- The actual image chain has boundary in the actual image subspace. -/
theorem originalRelativeTwoChain_map_boundary_supported (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (c : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c)) :
    SupportedIn 1 B ((integralSingularChains Y).d 2 1
      ((integralSingularChainMap f).f 2 c)) := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨(integralSingularChainMap (singularPairRestriction f hf)).f 1 a, ?_⟩
  have hp := congrArg (fun k : integralSingularChains A ⟶ integralSingularChains Y => k.f 1 a)
    (integralSingularChainMap_pair_square f hf)
  change (integralSingularChainMap f).f 1
      ((integralSingularChainMap (singularSubspaceInclusion A)).f 1 a) =
    (integralSingularChainMap (singularSubspaceInclusion B)).f 1
      ((integralSingularChainMap (singularPairRestriction f hf)).f 1 a) at hp
  have hcomm := congrArg (fun k : (integralSingularChains X).X 2 ⟶
      (integralSingularChains Y).X 1 => k c) ((integralSingularChainMap f).comm 2 1)
  change (integralSingularChains Y).d 2 1 ((integralSingularChainMap f).f 2 c) =
    (integralSingularChainMap f).f 1 ((integralSingularChains X).d 2 1 c) at hcomm
  exact hp.symm.trans ((congrArg ((integralSingularChainMap f).f 1) ha).trans hcomm.symm)

/-- Original relative homology maps act on the SAME original representative
chain, with the actual support proof supplied above. -/
theorem originalRelativeTwoClass_map (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (c : Chain 2 X)
    (hc : SupportedIn 1 A ((integralSingularChains X).d 2 1 c)) :
    integralRelativeHomologyMap 2 f hf (originalRelativeTwoClass A c hc) =
      originalRelativeTwoClass B ((integralSingularChainMap f).f 2 c)
        (originalRelativeTwoChain_map_boundary_supported f hf c hc) := by
  change ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 2).map
      (integralRelativeChainMap f hf))
    (moduleHomologyClass ((integralRelativeChains A).sc 2) (originalRelativeTwoCycle A c hc)) = _
  rw [moduleHomologyClass_map]
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc 2))
  apply Subtype.ext
  change (integralRelativeChainMap f hf).f 2 ((integralRelativeChainSequence A).g.f 2 c) =
    (integralRelativeChainSequence B).g.f 2 ((integralSingularChainMap f).f 2 c)
  exact (congrArg (fun k : integralSingularChains X ⟶ integralRelativeChains B => k.f 2 c)
    (integralRelativeSequenceMap f hf).comm₂₃).symm

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
end
end SourceFundamentalExactBody01

section SourceFundamentalExactBody02

/-!
An actual homotopy on the four original square edges compares the original
unit-square inclusion with every positively scaled literal square centered at
an original interior point.  Throughout the homotopy these same edges avoid
that same point.  The already proved original relative-map homotopy theorem
therefore identifies their maps into the original integral local H2 of E2.

No winding number, fundamental class, local-normalization certificate, or
orientation hypothesis is supplied.  The annulus prism's every-interior-point
local-square comparison still requires the subsequent actual chart/excision
and angular-cut transport steps.

This candidate imports the new exact-body source bundle and must not execute
until that bundle has its own successful SOURCE receipt or strict authority.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare

namespace KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking

/-- The same four original unit-square edges, with their original clocks. -/
def originalSquareBoundary : Set SquareZ :=
  {q | (q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1 ∨ (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1}

def originalUnitSquareEmbedding : C(SquareZ, E2) where
  toFun q := WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd

/-- Literal straight interpolation of the two actual plane maps. -/
def originalSquareShrinkingBlend (p : SquareZ) (r : ℝ) (s : unitInterval)
    (q : SquareZ) : E2 :=
  (1 - (s : ℝ)) • originalUnitSquareEmbedding q +
    (s : ℝ) • originalPlaneSquareMap (originalUnitSquareEmbedding p) r q

private theorem positive_interval_blend {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : unitInterval) : 0 < (1 - (s : ℝ)) * a + (s : ℝ) * b := by
  by_cases hs : (s : ℝ) = 0
  · simpa only [hs, sub_zero, one_mul, zero_mul, add_zero] using ha
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr s.property.2) ha.le)
      (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) hb)

/-- Every one of the four original edges avoids the same original interior
point for EVERY homotopy time and EVERY strictly positive target radius. -/
theorem originalSquareShrinkingBlend_ne_point (p : SquareZ)
    (hp : squareInteriorZ p) (r : ℝ) (hr : 0 < r) (s : unitInterval)
    (q : SquareZ) (hq : q ∈ originalSquareBoundary) :
    originalSquareShrinkingBlend p r s q ≠ originalUnitSquareEmbedding p := by
  intro h
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  change (1 - (s : ℝ)) * (q.1 : ℝ) +
      (s : ℝ) * ((p.1 : ℝ) + r * (2 * (q.1 : ℝ) - 1)) = (p.1 : ℝ) at h0
  change (1 - (s : ℝ)) * (q.2 : ℝ) +
      (s : ℝ) * ((p.2 : ℝ) + r * (2 * (q.2 : ℝ) - 1)) = (p.2 : ℝ) at h1
  rcases hq with hq | hq | hq | hq
  · rw [hq] at h0
    have hpos := positive_interval_blend hp.1.1 hr s
    nlinarith
  · rw [hq] at h0
    have hpos := positive_interval_blend (sub_pos.mpr hp.1.2) hr s
    nlinarith
  · rw [hq] at h1
    have hpos := positive_interval_blend hp.2.1 hr s
    nlinarith
  · rw [hq] at h1
    have hpos := positive_interval_blend (sub_pos.mpr hp.2.2) hr s
    nlinarith

theorem originalSquareBoundary_unit_mapsTo (p : SquareZ) (hp : squareInteriorZ p) :
    MapsTo originalUnitSquareEmbedding originalSquareBoundary
      ({originalUnitSquareEmbedding p}ᶜ : Set E2) := by
  intro q hq
  simpa [originalSquareShrinkingBlend] using
    originalSquareShrinkingBlend_ne_point p hp 1 (by norm_num) 0 q hq

theorem originalSquareBoundary_localSquare_mapsTo (p : SquareZ)
    (hp : squareInteriorZ p) (r : ℝ) (hr : 0 < r) :
    MapsTo (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)
      originalSquareBoundary ({originalUnitSquareEmbedding p}ᶜ : Set E2) := by
  intro q hq
  simpa [originalSquareShrinkingBlend] using
    originalSquareShrinkingBlend_ne_point p hp r hr 1 q hq

/-- An actual punctured-target homotopy of the ORIGINAL boundary restrictions. -/
def originalSquareBoundaryShrinkingHomotopy (p : SquareZ)
    (hp : squareInteriorZ p) (r : ℝ) (hr : 0 < r) :
    (singularPairRestriction originalUnitSquareEmbedding
      (originalSquareBoundary_unit_mapsTo p hp)).Homotopy
      (singularPairRestriction (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)
        (originalSquareBoundary_localSquare_mapsTo p hp r hr)) where
  toFun z := ⟨originalSquareShrinkingBlend p r z.1 z.2.val,
    originalSquareShrinkingBlend_ne_point p hp r hr z.1 z.2.val z.2.property⟩
  continuous_toFun := by
    have hs : Continuous (fun z : unitInterval × originalSquareBoundary => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun z : unitInterval × originalSquareBoundary => (z.2 : SquareZ)) :=
      continuous_subtype_val.comp continuous_snd
    have hU := originalUnitSquareEmbedding.continuous.comp hq
    have hL := (originalPlaneSquareMap (originalUnitSquareEmbedding p) r).continuous.comp hq
    exact (((continuous_const.sub hs).smul hU).add (hs.smul hL)).subtype_mk _
  map_zero_left q := by
    apply Subtype.ext
    simp [originalSquareShrinkingBlend, singularPairRestriction]
  map_one_left q := by
    apply Subtype.ext
    simp [originalSquareShrinkingBlend, singularPairRestriction]

/-- The original relative H2 maps agree for ALL original relative classes.
The proof supplies the actual edge homotopy and the proved E2 H2 vanishing;
neither their existence nor a local degree is an additional hypothesis. -/
theorem originalPositiveSquareShrinking_localHomologyMap (p : SquareZ)
    (hp : squareInteriorZ p) (r : ℝ) (hr : 0 < r) :
    integralRelativeHomologyMap 2 originalUnitSquareEmbedding
        (originalSquareBoundary_unit_mapsTo p hp) =
      integralRelativeHomologyMap 2
        (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)
        (originalSquareBoundary_localSquare_mapsTo p hp r hr) := by
  letI : Subsingleton (integralSingularHomology 2 E2) :=
    integralSingularHomology_subsingleton_of_contractible 2 (by decide) E2
  exact integralRelativeHomologyMap_eq_of_restriction_homotopic 1
    originalUnitSquareEmbedding
    (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)
    originalSquareBoundary ({originalUnitSquareEmbedding p}ᶜ : Set E2)
    (originalSquareBoundary_unit_mapsTo p hp)
    (originalSquareBoundary_localSquare_mapsTo p hp r hr)
    ⟨originalSquareBoundaryShrinkingHomotopy p hp r hr⟩

end KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
end
end SourceFundamentalExactBody02

section SourceFundamentalExactBody03

/-!
Actual chain normalization of the original B-minus-A square at EVERY original
interior square point. The actual four-edge boundary is supplied, the two maps
are compared by the constructed punctured-boundary homotopy, and equality in
the original relative group is converted to an actual singular three-chain.

The output is the literal original HomologousModulo and original cubeChain,
with the original permutation signs and every positive radius. Transport of
this SAME result through the actual annulus charts, including its angular cut,
remains separate. No full SourceFundamentalCycle statement is claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory AlgebraicTopology ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

namespace KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization

private theorem originalSquareA_face_zero_boundary :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexAZ) ≫
      (nativeRelativeProjectionZ originalSquareBoundary).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareA.comp (faceMap (0 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareA (faceMap 0 t) ∈ originalSquareBoundary
  rw [triangleSquareA_face_zero]
  exact Or.inr (Or.inr (Or.inr rfl))

private theorem originalSquareA_face_two_boundary :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexAZ) ≫
      (nativeRelativeProjectionZ originalSquareBoundary).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareA.comp (faceMap (2 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareA (faceMap 2 t) ∈ originalSquareBoundary
  rw [triangleSquareA_face_two]
  exact Or.inl rfl

private theorem originalSquareB_face_zero_boundary :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexBZ) ≫
      (nativeRelativeProjectionZ originalSquareBoundary).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareB.comp (faceMap (0 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareB (faceMap 0 t) ∈ originalSquareBoundary
  rw [triangleSquareB_face_zero]
  exact Or.inr (Or.inl rfl)

private theorem originalSquareB_face_two_boundary :
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexBZ) ≫
      (nativeRelativeProjectionZ originalSquareBoundary).f 1 = 0 := by
  change (singularSet SquareZ).ιChainComplex
    (singularSimplex (triangleSquareB.comp (faceMap (2 : Fin 3)))) ≫ _ = 0
  apply singularSimplex_relative_zeroZ
  intro t
  change triangleSquareB (faceMap 2 t) ∈ originalSquareBoundary
  rw [triangleSquareB_face_two]
  exact Or.inr (Or.inr (Or.inl rfl))

/-- The original SAME B-minus-A chain has its actual boundary in the four
original edges: common diagonal cancellation uses the original signs. -/
theorem originalSquareChain_boundary_supported :
    SupportedIn 1 originalSquareBoundary ((integralSingularChains SquareZ).d 2 1
      (square2ChainZ (ULift.up (1 : ℤ)))) := by
  apply (originalRelativeProjection_eq_zero_iff 1 originalSquareBoundary _).mp
  have h : (square2ChainZ ≫ (chainComplexZ SquareZ).d 2 1) ≫
      (nativeRelativeProjectionZ originalSquareBoundary).f 1 = 0 := by
    rw [square2ChainZ_boundary_literal]
    simp only [Preadditive.sub_comp, Preadditive.add_comp,
      originalSquareA_face_zero_boundary, originalSquareA_face_two_boundary,
      originalSquareB_face_zero_boundary, originalSquareB_face_two_boundary,
      squareSimplexB_face_oneZ, zero_sub, add_zero, sub_self]
  exact congrArg (fun k : integerCoefficient ⟶
    (integralRelativeChains originalSquareBoundary).X 1 => k (ULift.up (1 : ℤ))) h

/-- Its class belongs to the original relative H2 of this SAME square pair. -/
def originalSquareBoundaryTwoClass : integralRelativeHomology 2 originalSquareBoundary :=
  originalRelativeTwoClass originalSquareBoundary (square2ChainZ (ULift.up (1 : ℤ)))
    originalSquareChain_boundary_supported

/-- Actual original singular three-chain comparison with the positively
triangulated literal cube, for every original interior square point and every
strictly positive radius. No local homology generator or degree is assumed. -/
theorem originalPositiveSquareShrinking_chainComparison (p : SquareZ)
    (hp : squareInteriorZ p) (r : ℝ) (hr : 0 < r) :
    HomologousModulo 2 ({originalUnitSquareEmbedding p}ᶜ : Set E2)
      ((integralSingularChainMap originalUnitSquareEmbedding).f 2
        (square2ChainZ (ULift.up (1 : ℤ))))
      (cubeChain 2 (originalPlaneCubeSimplex (originalUnitSquareEmbedding p) r)) := by
  have h := LinearMap.congr_fun
    (originalPositiveSquareShrinking_localHomologyMap p hp r hr)
    originalSquareBoundaryTwoClass
  rw [originalSquareBoundaryTwoClass, originalRelativeTwoClass_map,
    originalRelativeTwoClass_map] at h
  have hmod := (originalRelativeTwoClass_eq_iff
    ({originalUnitSquareEmbedding p}ᶜ : Set E2)
    ((integralSingularChainMap originalUnitSquareEmbedding).f 2
      (square2ChainZ (ULift.up (1 : ℤ))))
    ((integralSingularChainMap
      (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)).f 2
        (square2ChainZ (ULift.up (1 : ℤ))))
    (originalRelativeTwoChain_map_boundary_supported originalUnitSquareEmbedding
      (originalSquareBoundary_unit_mapsTo p hp)
      (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported)
    (originalRelativeTwoChain_map_boundary_supported
      (originalPlaneSquareMap (originalUnitSquareEmbedding p) r)
      (originalSquareBoundary_localSquare_mapsTo p hp r hr)
      (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported)).mp h
  rw [originalSquareChain_mapsTo_cubeChain] at hmod
  exact hmod

end KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
end
end SourceFundamentalExactBody03

section SourceFundamentalExactBody04

/-!
Reflection of original local H2 equality by the literal source inclusion into
its original E2. The intrinsic interior hypothesis supplies an actual ambient
open neighborhood contained in the source. Both original neighborhood maps
are proved excision isomorphisms, and their actual subtype identification
gives injectivity of the SAME original inclusion map.

This is the concrete excision bridge needed to return a plane-chain comparison
to the original source pair. No local homology or injectivity certificate is
assumed, and no full fundamental-cycle or Thom/Euler claim is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

universe u

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion

/-- Actual neighborhood excision proves injectivity for the same inclusion
of any original subspace at one of its ambient interior points. -/
theorem originalSubspaceInterior_localMap_injective {X : Type u}
    [TopologicalSpace X] [T1Space X] (n : ℕ) (S : Set X)
    (p : S) (hp : (p : X) ∈ interior S) :
    Injective (integralRelativeHomologyMap n (singularSubspaceInclusion S)
      (neighborhoodPointComplement_mapsTo (p : X) S p.property)) := by
  let V : Set S := {x | (x : X) ∈ interior S}
  have hV : IsOpen V := isOpen_interior.preimage continuous_subtype_val
  let pV : V := ⟨p, hp⟩
  let e : V ≃ₜ interior S :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun y => ⟨⟨y.val, interior_subset y.property⟩, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let Js := integralLocalHomologyNeighborhoodIso n p V hV hp
  let Je := integralLocalHomologyHomeomorphIso n e pV
  let Jx := integralLocalHomologyNeighborhoodIso n (p : X) (interior S) isOpen_interior hp
  let F := integralRelativeHomologyMap n (singularSubspaceInclusion S)
    (neighborhoodPointComplement_mapsTo (p : X) S p.property)
  have hcomp : F.comp Js.hom.hom = Jx.hom.hom.comp Je.hom.hom := by
    change (integralRelativeHomologyMap n (singularSubspaceInclusion S)
        (neighborhoodPointComplement_mapsTo (p : X) S p.property)).comp
      (integralRelativeHomologyMap n (singularSubspaceInclusion V)
        (neighborhoodPointComplement_mapsTo p V hp)) =
      (integralRelativeHomologyMap n (singularSubspaceInclusion (interior S))
        (neighborhoodPointComplement_mapsTo (p : X) (interior S) hp)).comp
      (integralRelativeHomologyMap n (⟨e, e.continuous⟩ : C(V, interior S))
        (show MapsTo e ({pV}ᶜ : Set V) ({e pV}ᶜ : Set (interior S))
          from fun _ hy => e.injective.ne hy))
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  change Injective F
  intro a b hab
  obtain ⟨a', ha⟩ := Js.toLinearEquiv.surjective a
  obtain ⟨b', hb⟩ := Js.toLinearEquiv.surjective b
  have h : Jx.hom.hom (Je.hom.hom a') = Jx.hom.hom (Je.hom.hom b') := by
    have hA := LinearMap.congr_fun hcomp a'
    have hB := LinearMap.congr_fun hcomp b'
    change F (Js.hom.hom a') = Jx.hom.hom (Je.hom.hom a') at hA
    change F (Js.hom.hom b') = Jx.hom.hom (Je.hom.hom b') at hB
    exact hA.symm.trans ((congrArg F ha).trans (hab.trans ((congrArg F hb).symm.trans hB)))
  have hab' : a' = b' := Je.toLinearEquiv.injective (Jx.toLinearEquiv.injective h)
  exact ha.symm.trans ((congrArg Js.toLinearEquiv hab').trans hb)

variable {K : Representative}

/-- The literal original source inclusion gives the SAME map of punctured
pairs at the SAME original point. -/
theorem originalSourceInclusion_punctured_mapsTo (d : ImmersedDisk K)
    (p : PuncturedSource d) :
    MapsTo (singularSubspaceInclusion (PuncturedSource d))
      ({p}ᶜ : Set (PuncturedSource d)) ({(p : E2)}ᶜ : Set E2) :=
  neighborhoodPointComplement_mapsTo (p : E2) (PuncturedSource d) p.property

/-- At EVERY original intrinsic interior point, equality after the SAME
literal E2 inclusion reflects equality in the ORIGINAL source local H2. -/
theorem originalSourceInclusion_localH2_injective (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    Injective (integralRelativeHomologyMap 2
      (singularSubspaceInclusion (PuncturedSource d))
      (originalSourceInclusion_punctured_mapsTo d p)) :=
  originalSubspaceInterior_localMap_injective 2 (PuncturedSource d) p
    ((puncturedSource_isInteriorPoint_iff d p).mp hp)

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion
end
end SourceFundamentalExactBody04

section SourceFundamentalExactBody05

/-!
Actual rotations of the SAME original annulus, transported by its proved
original homeomorphism. A chosen actual Circle path supplies a homotopy of
the SAME intrinsic boundary restrictions. Reusing the proved original source
H2=0 identifies the original prism with its actual rotated image modulo that
same boundary, hence modulo every original interior point.

Every original interior point is centered at positive angular clock 1/2 in
one such rotated original square. This removes the angular-cut exception
without changing the original prism or restricting the original quantifier.
The local square comparison through the positive differential chart is still
a separate obligation; no SourceFundamentalCycle conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion ExceptionalPairing
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation
open KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation

variable {K : Representative}

/-- Literal multiplication of the actual annular circle coordinate; the
actual radial time is unchanged. -/
def originalSourceAnnulusRotation (d : ImmersedDisk K) (a : Circle) :
    C(PuncturedSource d, PuncturedSource d) where
  toFun x := (actualSourceAnnulusHomeomorph d).symm
    (a * (actualSourceAnnulusHomeomorph d x).1,
      (actualSourceAnnulusHomeomorph d x).2)
  continuous_toFun := (actualSourceAnnulusHomeomorph d).symm.continuous.comp
    ((continuous_const.mul (actualSourceAnnulusHomeomorph d).continuous.fst).prodMk
      (actualSourceAnnulusHomeomorph d).continuous.snd)

theorem originalSourceAnnulusRotation_parametrization (d : ImmersedDisk K)
    (a c : Circle) (t : ClosedAnnulusTime) :
    originalSourceAnnulusRotation d a (actualSourceAnnulusParametrization d (c, t)) =
      actualSourceAnnulusParametrization d (a * c, t) := by
  change (actualSourceAnnulusHomeomorph d).symm
    (a * (actualSourceAnnulusHomeomorph d ((actualSourceAnnulusHomeomorph d).symm (c, t))).1,
      (actualSourceAnnulusHomeomorph d ((actualSourceAnnulusHomeomorph d).symm (c, t))).2) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem originalSourceAnnulusRotation_one (d : ImmersedDisk K) (x : PuncturedSource d) :
    originalSourceAnnulusRotation d 1 x = x := by
  change (actualSourceAnnulusHomeomorph d).symm
    (1 * (actualSourceAnnulusHomeomorph d x).1,
      (actualSourceAnnulusHomeomorph d x).2) = x
  rw [one_mul, Prod.mk.eta, Homeomorph.symm_apply_apply]

/-- Each actual rotation preserves the ORIGINAL intrinsic boundary. -/
theorem originalSourceAnnulusRotation_boundary_mapsTo (d : ImmersedDisk K) (a : Circle) :
    MapsTo (originalSourceAnnulusRotation d a)
      ((𝓡∂ 2).boundary (PuncturedSource d)) ((𝓡∂ 2).boundary (PuncturedSource d)) := by
  intro x hx
  obtain ⟨⟨c, t⟩, rfl⟩ := actualSourceAnnulusParametrization_surjective d x
  rw [originalSourceAnnulusRotation_parametrization]
  exact (originalAnnulusParametrization_boundary_iff d (a * c) t).mpr
    ((originalAnnulusParametrization_boundary_iff d c t).mp hx)

private theorem originalSourceAnnulusRotation_jointContinuous (d : ImmersedDisk K) :
    Continuous (fun z : Circle × PuncturedSource d => originalSourceAnnulusRotation d z.1 z.2) := by
  change Continuous (fun z : Circle × PuncturedSource d =>
    (actualSourceAnnulusHomeomorph d).symm
      (z.1 * (actualSourceAnnulusHomeomorph d z.2).1,
        (actualSourceAnnulusHomeomorph d z.2).2))
  exact (actualSourceAnnulusHomeomorph d).symm.continuous.comp
    ((continuous_fst.mul ((actualSourceAnnulusHomeomorph d).continuous.comp continuous_snd).fst).prodMk
      ((actualSourceAnnulusHomeomorph d).continuous.comp continuous_snd).snd)

/-- An actual homotopy of the original boundary restrictions, built from
an actual path on Circle. The entire original radial boundary is preserved. -/
def originalSourceAnnulusRotationBoundaryHomotopy (d : ImmersedDisk K) (a : Circle) :
    (singularPairRestriction (ContinuousMap.id (PuncturedSource d))
      (show MapsTo (ContinuousMap.id (PuncturedSource d))
        ((𝓡∂ 2).boundary (PuncturedSource d)) ((𝓡∂ 2).boundary (PuncturedSource d))
        from fun _ h => h)).Homotopy
      (singularPairRestriction (originalSourceAnnulusRotation d a)
        (originalSourceAnnulusRotation_boundary_mapsTo d a)) where
  toFun z := ⟨originalSourceAnnulusRotation d
      (PathConnectedSpace.somePath (1 : Circle) a z.1) z.2.val,
    originalSourceAnnulusRotation_boundary_mapsTo d _ z.2.property⟩
  continuous_toFun := ((originalSourceAnnulusRotation_jointContinuous d).comp
    (((PathConnectedSpace.somePath (1 : Circle) a).continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left q := by
    apply Subtype.ext
    change originalSourceAnnulusRotation d
      (PathConnectedSpace.somePath (1 : Circle) a 0) q.val = q.val
    rw [Path.source, originalSourceAnnulusRotation_one]
  map_one_left q := by
    apply Subtype.ext
    change originalSourceAnnulusRotation d
      (PathConnectedSpace.somePath (1 : Circle) a 1) q.val =
      originalSourceAnnulusRotation d a q.val
    rw [Path.target]

/-- Reuse of the proved original H2=0 makes the actual rotation act as
identity on the original annulus relative group. No class is prescribed. -/
theorem originalSourceAnnulusRotation_relativeMap_eq_id (d : ImmersedDisk K) (a : Circle) :
    integralRelativeHomologyMap 2 (originalSourceAnnulusRotation d a)
      (originalSourceAnnulusRotation_boundary_mapsTo d a) = LinearMap.id := by
  letI : Subsingleton (integralSingularHomology 2 (PuncturedSource d)) :=
    originalSourceHigherHomology_subsingleton d 2 (by omega)
  have h := integralRelativeHomologyMap_eq_of_restriction_homotopic 1
    (ContinuousMap.id (PuncturedSource d)) (originalSourceAnnulusRotation d a)
    ((𝓡∂ 2).boundary (PuncturedSource d)) ((𝓡∂ 2).boundary (PuncturedSource d))
    (fun _ hx => hx) (originalSourceAnnulusRotation_boundary_mapsTo d a)
    ⟨originalSourceAnnulusRotationBoundaryHomotopy d a⟩
  rw [integralRelativeHomologyMap_id] at h
  exact h.symm

/-- The SAME displayed original prism and its actual rotated chain have
an actual three-chain comparison modulo the SAME original boundary. -/
theorem originalSourceAnnulusRotation_prismHomologousBoundary (d : ImmersedDisk K)
    (a : Circle) :
    HomologousModulo 2 ((𝓡∂ 2).boundary (PuncturedSource d))
      (originalSourceAnnulusTwoChain d)
      ((integralSingularChainMap (originalSourceAnnulusRotation d a)).f 2
        (originalSourceAnnulusTwoChain d)) := by
  have h := LinearMap.congr_fun (originalSourceAnnulusRotation_relativeMap_eq_id d a)
    (originalRelativeTwoClass ((𝓡∂ 2).boundary (PuncturedSource d))
      (originalSourceAnnulusTwoChain d) (originalSourceAnnulusTwoChain_boundary_supported d))
  rw [originalRelativeTwoClass_map] at h
  exact (originalRelativeTwoClass_eq_iff _ _ _
    (originalSourceAnnulusTwoChain_boundary_supported d)
    (originalRelativeTwoChain_map_boundary_supported (originalSourceAnnulusRotation d a)
      (originalSourceAnnulusRotation_boundary_mapsTo d a) (originalSourceAnnulusTwoChain d)
      (originalSourceAnnulusTwoChain_boundary_supported d))).mp h.symm

/-- Every original intrinsic interior point can be used as the SAME
puncture, since the actual rotation comparison is supported in its boundary. -/
theorem originalSourceAnnulusRotation_prismHomologousAtInterior (d : ImmersedDisk K)
    (a : Circle) (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    HomologousModulo 2 ({p}ᶜ : Set (PuncturedSource d))
      (originalSourceAnnulusTwoChain d)
      ((integralSingularChainMap (originalSourceAnnulusRotation d a)).f 2
        (originalSourceAnnulusTwoChain d)) := by
  obtain ⟨b, hb⟩ := originalSourceAnnulusRotation_prismHomologousBoundary d a
  refine ⟨b, ?_⟩
  have hpB : p ∉ (𝓡∂ 2).boundary (PuncturedSource d) :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  have hsub : (𝓡∂ 2).boundary (PuncturedSource d) ⊆ ({p}ᶜ : Set (PuncturedSource d)) := by
    intro x hx hxp
    exact hpB (hxp ▸ hx)
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ((𝓡∂ 2).boundary (PuncturedSource d)))).f 2).hom at hb
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({p}ᶜ : Set (PuncturedSource d)))).f 2).hom
  rw [← integralSingularChainsIn_eq_range] at hb ⊢
  exact integralSingularChainsIn_mono 2 hsub hb

/-- No angular-cut exception: EVERY original interior point is at the
strict interior clock 1/2 in one ACTUAL rotated original square. -/
theorem exists_originalRotatedSquareInteriorPreimage (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ (a : Circle) (q : SquareZ), squareInteriorZ q ∧
      originalSourceAnnulusRotation d a (originalSourceAnnulusSquare d q) = p := by
  obtain ⟨⟨c, t⟩, h⟩ := actualSourceAnnulusParametrization_surjective d p
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    (originalAnnulusParametrization_isInterior_iff d c t).mp (h.symm ▸ hp)
  let m : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let a : Circle := c * (positiveLoop m)⁻¹
  refine ⟨a, (t, m), ⟨ht, by constructor <;> norm_num [m]⟩, ?_⟩
  change originalSourceAnnulusRotation d a
    (actualSourceAnnulusParametrization d (positiveLoop m, t)) = p
  rw [originalSourceAnnulusRotation_parametrization]
  have ha : a * positiveLoop m = c := by simp [a]
  rw [ha]
  exact h

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation
end
end SourceFundamentalExactBody05

section SourceFundamentalExactBody06

/-!
The SAME original annulus square, after an actual circle rotation, is an
actual map of punctured pairs at each original strictly interior square
point. Its original positive loop has exactly one preimage there among ALL
closed clock values, so no extra deleted seam or fibre is introduced.

Together with the actual rotation construction, every original source
interior point is the image of such an interior square point. This is a
pair-map supplier, not the remaining local fundamental-chain comparison.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Manifold ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare

variable {K : Representative}

/-- Every original strictly interior positive angular clock has exactly
one preimage among the ENTIRE original closed clock interval. -/
theorem originalPositiveLoop_interior_fibre (s t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) (h : positiveLoop s = positiveLoop t) : s = t := by
  change Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have he : (s : ℝ) = (t : ℝ) + (m : ℝ) := by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    calc
      (2 * Real.pi) * (s : ℝ) = (2 * Real.pi) * (t : ℝ) + (m : ℝ) * (2 * Real.pi) := hm
      _ = (2 * Real.pi) * ((t : ℝ) + (m : ℝ)) := by ring
  have hlo : (-1 : ℝ) < (m : ℝ) := by linarith [s.property.1, ht.2]
  have hhi : (m : ℝ) < (1 : ℝ) := by linarith [s.property.2, ht.1]
  have hloZ : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hhiZ : m < (1 : ℤ) := by exact_mod_cast hhi
  have hm0 : m = 0 := by omega
  apply Subtype.ext
  simpa only [hm0, Int.cast_zero, add_zero] using he

/-- The actual original square, followed by the actual source rotation. -/
def originalRotatedAnnulusSquare (d : ImmersedDisk K) (a : Circle) :
    C(SquareZ, PuncturedSource d) :=
  (originalSourceAnnulusRotation d a).comp (originalSourceAnnulusSquare d)

theorem originalRotatedAnnulusSquare_parametrization (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) :
    originalRotatedAnnulusSquare d a q =
      actualSourceAnnulusParametrization d (a * positiveLoop q.2, q.1) := by
  change originalSourceAnnulusRotation d a
    (actualSourceAnnulusParametrization d (positiveLoop q.2, q.1)) = _
  exact originalSourceAnnulusRotation_parametrization d a (positiveLoop q.2) q.1

/-- The SAME source point has no other preimage anywhere in the CLOSED
original square when its selected preimage is strictly interior. -/
theorem originalRotatedAnnulusSquare_interior_fibre (d : ImmersedDisk K)
    (a : Circle) (p q : SquareZ) (hp : squareInteriorZ p)
    (h : originalRotatedAnnulusSquare d a q = originalRotatedAnnulusSquare d a p) : q = p := by
  rw [originalRotatedAnnulusSquare_parametrization,
    originalRotatedAnnulusSquare_parametrization] at h
  have hpair := actualSourceAnnulusParametrization_injective d h
  exact Prod.ext (congrArg Prod.snd hpair)
    (originalPositiveLoop_interior_fibre q.2 p.2 hp.2
      (mul_left_cancel (congrArg Prod.fst hpair)))

/-- The original maps of these SAME punctured pairs, with no additional
removed fibre, cut, or local-injectivity hypothesis. -/
theorem originalRotatedAnnulusSquare_punctured_mapsTo (d : ImmersedDisk K)
    (a : Circle) (p : SquareZ) (hp : squareInteriorZ p) :
    MapsTo (originalRotatedAnnulusSquare d a) ({p}ᶜ : Set SquareZ)
      ({originalRotatedAnnulusSquare d a p}ᶜ : Set (PuncturedSource d)) := by
  intro q hq h
  exact hq (originalRotatedAnnulusSquare_interior_fibre d a p q hp h)

/-- The previous actual rotation construction supplies this punctured
square at EVERY original intrinsic interior point. -/
theorem exists_originalPuncturedSquareAtEveryInterior (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ (a : Circle) (q : SquareZ), squareInteriorZ q ∧
      originalRotatedAnnulusSquare d a q = p ∧
      MapsTo (originalRotatedAnnulusSquare d a) ({q}ᶜ : Set SquareZ)
        ({p}ᶜ : Set (PuncturedSource d)) := by
  obtain ⟨a, q, hq, h⟩ := exists_originalRotatedSquareInteriorPreimage d p hp
  change originalRotatedAnnulusSquare d a q = p at h
  refine ⟨a, q, hq, h, ?_⟩
  rw [← h]
  exact originalRotatedAnnulusSquare_punctured_mapsTo d a q hq

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare
end
end SourceFundamentalExactBody06

section SourceFundamentalExactBody07

/-!
The literal ordered unit-square inclusion is an ACTUAL open local chart on
its original strict interior. Its inverse is the displayed coordinate clamp;
the clamp agrees with the same coordinates throughout the original target.
Original neighborhood excision proves that the SAME global punctured pair map
is precisely the actual chart-induced local homology isomorphism.

This is a domain-chart supplier for transporting the actual square chain.
No arbitrary coordinate chart or local-homology identification is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking

universe u

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart

/-- Actual original unit-square coordinates on its strict interior. -/
def originalSquarePlaneChart : OpenPartialHomeomorph SquareZ E2 where
  toFun := originalUnitSquareEmbedding
  invFun v := (projIcc 0 1 (by norm_num) (v 0), projIcc 0 1 (by norm_num) (v 1))
  source := {q | squareInteriorZ q}
  target := {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 1 ∈ Ioo (0 : ℝ) 1}
  map_source' q hq := hq
  map_target' v hv := by
    change (↑(projIcc 0 1 (by norm_num) (v 0)) : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (↑(projIcc 0 1 (by norm_num) (v 1)) : ℝ) ∈ Ioo (0 : ℝ) 1
    rw [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ⟨hv.1.1.le, hv.1.2.le⟩,
      projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ⟨hv.2.1.le, hv.2.2.le⟩]
    exact hv
  left_inv' q _ := by
    change (projIcc 0 1 (by norm_num) (q.1 : ℝ),
      projIcc 0 1 (by norm_num) (q.2 : ℝ)) = q
    rw [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) q.1.property, projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) q.2.property]
  right_inv' v hv := by
    change WithLp.toLp 2
      ![(↑(projIcc 0 1 (by norm_num) (v 0)) : ℝ),
        (↑(projIcc 0 1 (by norm_num) (v 1)) : ℝ)] = v
    rw [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ⟨hv.1.1.le, hv.1.2.le⟩,
      projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ⟨hv.2.1.le, hv.2.2.le⟩]
    ext i
    fin_cases i <;> rfl
  open_source :=
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  open_target :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  continuousOn_toFun := originalUnitSquareEmbedding.continuous.continuousOn
  continuousOn_invFun :=
    (((continuous_projIcc (h := (by norm_num : (0 : ℝ) ≤ 1))).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).prodMk
      ((continuous_projIcc (h := (by norm_num : (0 : ℝ) ≤ 1))).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))).continuousOn

/-- The literal unit-square coordinates are injective on the ENTIRE closed
square, so they give the original map of punctured pairs at each point. -/
theorem originalUnitSquareEmbedding_punctured_mapsTo (p : SquareZ) :
    MapsTo originalUnitSquareEmbedding ({p}ᶜ : Set SquareZ)
      ({originalUnitSquareEmbedding p}ᶜ : Set E2) := by
  intro q hq h
  apply hq
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun v : E2 => v 0) h
  · apply Subtype.ext
    exact congrArg (fun v : E2 => v 1) h

/-- If the actual chart is globally continuous and already an actual
punctured-pair map, the SAME induced map equals its original local chart map.
The proof uses the actual source-neighborhood excision isomorphism. -/
theorem originalGlobalChartPairMap_eq_localIso {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (n : ℕ) (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (he : Continuous (e : X → Y))
    (hf : MapsTo e ({x}ᶜ : Set X) ({e x}ᶜ : Set Y)) :
    integralRelativeHomologyMap n (⟨e, he⟩ : C(X, Y)) hf =
      (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom := by
  let J := integralLocalHomologyNeighborhoodIso n x e.source e.open_source hx
  have hI := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
    n e x e.source e.open_source hx Subset.rfl
  have hF : (integralRelativeHomologyMap n (⟨e, he⟩ : C(X, Y)) hf).comp J.hom.hom =
      integralRelativeHomologyMap n
        (⟨fun z : e.source => e z, e.continuousOn.domRestrict⟩ : C(e.source, Y))
        (show MapsTo (fun z : e.source => e z)
          ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ({e x}ᶜ : Set Y) from
          fun z hz h => hz (Subtype.ext (e.injOn z.property hx h))) := by
    change (integralRelativeHomologyMap n _ _).comp
      (integralRelativeHomologyMap n _ _) = _
    rw [← integralRelativeHomologyMap_comp]
    rfl
  apply LinearMap.ext
  intro z
  obtain ⟨w, hw⟩ := J.toLinearEquiv.surjective z
  have h := LinearMap.congr_fun (hF.trans hI.symm) w
  change integralRelativeHomologyMap n (⟨e, he⟩ : C(X, Y)) hf (J.hom.hom w) =
    (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom (J.hom.hom w) at h
  exact (congrArg (integralRelativeHomologyMap n (⟨e, he⟩ : C(X, Y)) hf) hw).symm.trans
    (h.trans (congrArg
      (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom hw))

/-- The actual ordered unit-square local chart and the literal punctured
inclusion induce precisely the SAME original integral local H2 map. -/
theorem originalSquarePlaneChart_localH2_hom (p : SquareZ) (hp : squareInteriorZ p) :
    (integralLocalHomologyOpenPartialHomeomorphIso 2 originalSquarePlaneChart p hp).hom.hom =
      integralRelativeHomologyMap 2 originalUnitSquareEmbedding
        (originalUnitSquareEmbedding_punctured_mapsTo p) :=
  (originalGlobalChartPairMap_eq_localIso 2 originalSquarePlaneChart p hp
    originalUnitSquareEmbedding.continuous (originalUnitSquareEmbedding_punctured_mapsTo p)).symm

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart
end
end SourceFundamentalExactBody07

section SourceFundamentalExactBody08

/-!
The original positiveLoop clock is 2*pi times the ordered angle coordinate.
This file supplies that SAME literal positive linear scaling in the original
E2, its actual determinant 2*pi, and its original local H2 action by reuse of
the previously proved linear determinant/sign theorem. The affine clock is
the SAME scaling after literal translation of the chosen square point.

No degree or orientation certificate is assumed. This does not complete the
remaining prism-to-local-square comparison by itself.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function ContinuousMap
open scoped Topology
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale

private def clockScaleEntry (i : Fin 2) : ℝ := if i = 0 then 1 else 2 * Real.pi

private theorem clockScaleEntry_pos (i : Fin 2) : 0 < clockScaleEntry i := by
  fin_cases i
  · norm_num [clockScaleEntry]
  · simpa [clockScaleEntry] using Real.two_pi_pos

/-- The literal original clock conversion (time, clock) -> (time, 2*pi*clock). -/
def originalPositiveClockScale : E2 ≃L[ℝ] E2 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.piCongrRight (fun i : Fin 2 =>
      (LinearEquiv.smulOfNeZero ℝ ℝ (clockScaleEntry i)
        (clockScaleEntry_pos i).ne').toContinuousLinearEquiv))).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

theorem originalPositiveClockScale_apply (v : E2) (i : Fin 2) :
    originalPositiveClockScale v i =
      (if i = 0 then 1 else 2 * Real.pi) * v i := rfl

/-- The actual determinant has the positive sign of the original clock. -/
theorem originalPositiveClockScale_det :
    LinearMap.det originalPositiveClockScale.toLinearMap = 2 * Real.pi := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      originalPositiveClockScale.toLinearMap = ![![1, 0], ![0, 2 * Real.pi]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (originalPositiveClockScale ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) i = _
    rw [originalPositiveClockScale_apply]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  rw [hm, Matrix.det_fin_two]
  simp

theorem originalPositiveClockScale_punctured_mapsTo :
    MapsTo originalPositiveClockScale ({0}ᶜ : Set E2) ({0}ᶜ : Set E2) :=
  fun _ hx h => hx (originalPositiveClockScale.injective
    (h.trans (map_zero originalPositiveClockScale).symm))

/-- Reuse of the original linear determinant/sign theorem gives the
SAME integral local H2 identity, with no new local-degree assumption. -/
theorem originalPositiveClockScale_localH2_identity :
    integralRelativeHomologyMap 2 (toContinuousMap originalPositiveClockScale)
      originalPositiveClockScale_punctured_mapsTo = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign originalPositiveClockScale
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [hdim, originalPositiveClockScale_det, sign_pos Real.two_pi_pos] at h
  simpa using h

/-- The actual affine clock is the same positive scaling after translating
the SAME original square point to zero. -/
def originalPositiveAffineClock (q : E2) : E2 ≃ₜ E2 :=
  (Homeomorph.subRight q).trans originalPositiveClockScale.toHomeomorph

theorem originalPositiveAffineClock_apply (q v : E2) :
    originalPositiveAffineClock q v = originalPositiveClockScale (v - q) := rfl

theorem originalPositiveAffineClock_self (q : E2) :
    originalPositiveAffineClock q q = 0 := by
  rw [originalPositiveAffineClock_apply, sub_self, map_zero]

theorem originalPositiveAffineClock_punctured_mapsTo (q : E2) :
    MapsTo (originalPositiveAffineClock q) ({q}ᶜ : Set E2) ({0}ᶜ : Set E2) := by
  intro v hv h
  apply hv
  apply (originalPositiveAffineClock q).injective
  exact h.trans (originalPositiveAffineClock_self q).symm

/-- Its actual original relative H2 map is EXACTLY literal translation
to zero; the actual positive angular clock contributes no sign reversal. -/
theorem originalPositiveAffineClock_localH2_translation (q : E2) :
    integralRelativeHomologyMap 2 (toContinuousMap (originalPositiveAffineClock q))
      (originalPositiveAffineClock_punctured_mapsTo q) =
      originalSourcePlaneLocalTranslation q := by
  have h := integralRelativeHomologyMap_comp 2
    (toContinuousMap (Homeomorph.subRight q)) (toContinuousMap originalPositiveClockScale)
    (show MapsTo (Homeomorph.subRight q) ({q}ᶜ : Set E2) ({0}ᶜ : Set E2)
      from fun _ hx => sub_ne_zero.mpr hx)
    originalPositiveClockScale_punctured_mapsTo
  rw [originalPositiveClockScale_localH2_identity, LinearMap.id_comp] at h
  exact h

end KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale
end
end SourceFundamentalExactBody08

section SourceFundamentalExactBody09

/-!
Exact original signed two-cube chains under actual continuous maps, literal
translation, and the literal original source inclusion. Their actual boundaries
avoid their SAME centers. Source support is reflected using the already proved
original subspace-carrier theorem, not an assumed relative-cycle certificate.

The existing actual small squares at EVERY source interior point are reused
unchanged and are now shown to be original relative cycles at that SAME point.
The comparison of these cycles with the SAME global prism remains separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function ContinuousMap Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport

/-- The SAME original identity-minus-swap signs survive the actual chain map. -/
theorem originalCubeChain_two_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), X)) :
    (integralSingularChainMap f).f 2 (cubeChain 2 g) =
      cubeChain 2 (fun π => f.comp (g π)) := by
  have hs (π : Equiv.Perm (Fin 2)) :
      integralSingularSimplexMap 2 f ((integralSingularSimplexEquiv 2 X).symm (g π)) =
        (integralSingularSimplexEquiv 2 Y).symm (f.comp (g π)) := by
    apply (integralSingularSimplexEquiv 2 Y).injective
    simp only [integralSingularSimplexMap_apply, Equiv.apply_symm_apply]
  rw [originalCubeChain_two, map_sub, integralSimplexChain_map, integralSimplexChain_map,
    originalCubeChain_two, hs, hs]

/-- Literal translation carries the SAME signed cube at p to the SAME
radius and original permutation-sign cube at zero. -/
theorem originalPlaneCubeChain_translate (p : E2) (r : ℝ) :
    (integralSingularChainMap (toContinuousMap (Homeomorph.subRight p))).f 2
      (cubeChain 2 (originalPlaneCubeSimplex p r)) =
      cubeChain 2 (originalPlaneCubeSimplex 0 r) := by
  rw [originalCubeChain_two_map]
  apply congrArg (cubeChain 2)
  funext π
  apply ContinuousMap.ext
  intro t
  change p + r • cubeSimplexValue 2 π t - p = (0 : E2) + r • cubeSimplexValue 2 π t
  abel

/-- Each of the FOUR original square edges misses the SAME center for
every original plane center and every strictly positive radius. -/
theorem originalPlaneSquareMap_boundary_mapsTo (p : E2) (r : ℝ) (hr : 0 < r) :
    MapsTo (originalPlaneSquareMap p r) originalSquareBoundary ({p}ᶜ : Set E2) := by
  intro q hq h
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  change p 0 + r * (2 * (q.1 : ℝ) - 1) = p 0 at h0
  change p 1 + r * (2 * (q.2 : ℝ) - 1) = p 1 at h1
  rcases hq with hq | hq | hq | hq
  · rw [hq] at h0; nlinarith
  · rw [hq] at h0; nlinarith
  · rw [hq] at h1; nlinarith
  · rw [hq] at h1; nlinarith

/-- The SAME literal signed plane cube is an actual relative cycle at
its SAME center, with its actual boundary support proved. -/
theorem originalPlaneCubeChain_boundary_supported (p : E2) (r : ℝ) (hr : 0 < r) :
    SupportedIn 1 ({p}ᶜ : Set E2) ((integralSingularChains E2).d 2 1
      (cubeChain 2 (originalPlaneCubeSimplex p r))) := by
  have h := originalRelativeTwoChain_map_boundary_supported (originalPlaneSquareMap p r)
    (originalPlaneSquareMap_boundary_mapsTo p r hr)
    (square2ChainZ (ULift.up (1 : ℤ))) originalSquareChain_boundary_supported
  rw [originalSquareChain_mapsTo_cubeChain] at h
  exact h

variable {K : Representative}

/-- The literal original source inclusion carries the SAME g, with the
ORIGINAL coordinate condition, to the SAME signed plane cube. -/
theorem originalSourceCubeChain_inclusion (d : ImmersedDisk K)
    (p : PuncturedSource d) (r : ℝ)
    (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d))
    (hg : ∀ π t, (g π t : E2) = (p : E2) + r • cubeSimplexValue 2 π t) :
    (integralSingularChainMap (singularSubspaceInclusion (PuncturedSource d))).f 2
      (cubeChain 2 g) = cubeChain 2 (originalPlaneCubeSimplex (p : E2) r) := by
  rw [originalCubeChain_two_map]
  apply congrArg (cubeChain 2)
  funext π
  apply ContinuousMap.ext
  intro t
  exact hg π t

/-- Original subspace-carrier reflection proves that the SAME literal
source cube has its actual boundary away from the SAME source point. -/
theorem originalSourceCubeChain_boundary_supported (d : ImmersedDisk K)
    (p : PuncturedSource d) (r : ℝ) (hr : 0 < r)
    (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d))
    (hg : ∀ π t, (g π t : E2) = (p : E2) + r • cubeSimplexValue 2 π t) :
    SupportedIn 1 ({p}ᶜ : Set (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 (cubeChain 2 g)) := by
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({p}ᶜ : Set (PuncturedSource d)))).f 1).hom
  rw [← integralSingularChainsIn_eq_range,
    ← subspaceIntersection_point_complement (p : E2) (PuncturedSource d) p.property,
    integralSingularChainsIn_subspace_iff, integralSingularChainMap_boundary,
    originalSourceCubeChain_inclusion d p r g hg, integralSingularChainsIn_eq_range]
  exact originalPlaneCubeChain_boundary_supported (p : E2) r hr

/-- Reuse the already constructed actual small square at EVERY original
interior point and supply its original relative-cycle condition. -/
theorem exists_originalSourceLocalSquareWithRelativeCycle (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ (r : ℝ)
      (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d)),
      0 < r ∧
      (∀ π t, (g π t : E2) = (p : E2) + r • cubeSimplexValue 2 π t) ∧
      SupportedIn 1 ({p}ᶜ : Set (PuncturedSource d))
        ((integralSingularChains (PuncturedSource d)).d 2 1 (cubeChain 2 g)) := by
  obtain ⟨r, g, hr, hg⟩ := exists_originalSourcePositiveLocalSquare d p hp
  exact ⟨r, g, hr, hg, originalSourceCubeChain_boundary_supported d p r hr g hg⟩

/-- The SAME global prism is also an actual relative cycle at EVERY
original intrinsic interior puncture, since its actual boundary is intrinsic. -/
theorem originalSourceAnnulusTwoChain_localBoundary_supported (d : ImmersedDisk K)
    (p : PuncturedSource d) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    SupportedIn 1 ({p}ᶜ : Set (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 (originalSourceAnnulusTwoChain d)) := by
  have h := originalSourceAnnulusTwoChain_boundary_supported d
  have hpB : p ∉ (𝓡∂ 2).boundary (PuncturedSource d) :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  have hsub : (𝓡∂ 2).boundary (PuncturedSource d) ⊆ ({p}ᶜ : Set (PuncturedSource d)) := by
    intro x hx hxp
    exact hpB (hxp ▸ hx)
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ((𝓡∂ 2).boundary (PuncturedSource d)))).f 1).hom at h
  change _ ∈ LinearMap.range ((integralSingularChainMap
    (singularSubspaceInclusion ({p}ᶜ : Set (PuncturedSource d)))).f 1).hom
  rw [← integralSingularChainsIn_eq_range] at h ⊢
  exact integralSingularChainsIn_mono 1 hsub h

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
end
end SourceFundamentalExactBody09

section SourceFundamentalExactBody10

/-!
The SAME actual rotated annulus square is compared with the literal ordered
unit-square inclusion on ORIGINAL integral local H2. The supplied chart is
the actual unit-square chart, the literal positive affine clock, and the
already constructed positive annulus chart in succession. Every clock and
point is retained; the positiveLoop factor is exactly 2*pi.

The final relative-map identity supplies the actual positive chart transport,
with no orientation, derivative, or local-degree certificate as an input.
The remaining chain-class assembly into the original SourceFundamentalCycle
is still separate from this map comparison.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusOrientation
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart
open KnotHolonomy.ContractRevision20261026.NativeActualSourcePositiveClockScale

namespace KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport

variable {K : Representative}

/-- The same rotated original square, followed by literal source inclusion. -/
def originalRotatedAnnulusPlaneSquare (d : ImmersedDisk K) (a : Circle) : C(SquareZ, E2) :=
  (singularSubspaceInclusion (PuncturedSource d)).comp (originalRotatedAnnulusSquare d a)

/-- Literal factorization through the SAME time-angle map at the chosen
original square point, with the original positiveLoop 2*pi clock. -/
theorem originalRotatedAnnulusPlaneSquare_eq_timeAngle (d : ImmersedDisk K)
    (a : Circle) (q v : SquareZ) :
    originalRotatedAnnulusPlaneSquare d a v =
      originalAnnulusTimeAngleMap d (a * positiveLoop q.2) (q.1 : ℝ)
        (originalPositiveAffineClock (originalUnitSquareEmbedding q)
          (originalUnitSquareEmbedding v)) := by
  change ((originalRotatedAnnulusSquare d a v : PuncturedSource d) : E2) = _
  rw [originalRotatedAnnulusSquare_parametrization, originalPositiveAffineClock_apply]
  have hclock0 : originalPositiveClockScale
      (originalUnitSquareEmbedding v - originalUnitSquareEmbedding q) 0 =
        (v.1 : ℝ) - (q.1 : ℝ) := by
    simp [originalPositiveClockScale_apply, originalUnitSquareEmbedding, PiLp.sub_apply]
  have hclock1 : originalPositiveClockScale
      (originalUnitSquareEmbedding v - originalUnitSquareEmbedding q) 1 =
        (2 * Real.pi) * ((v.2 : ℝ) - (q.2 : ℝ)) := by
    simp [originalPositiveClockScale_apply, originalUnitSquareEmbedding, PiLp.sub_apply]
    ring
  change actualSourceAnnulusPoint d (a * positiveLoop v.2) (v.1 : ℝ) =
    actualSourceAnnulusPoint d
      ((a * positiveLoop q.2) * Circle.exp
        (originalPositiveClockScale (originalUnitSquareEmbedding v - originalUnitSquareEmbedding q) 1))
      ((q.1 : ℝ) +
        originalPositiveClockScale (originalUnitSquareEmbedding v - originalUnitSquareEmbedding q) 0)
  rw [hclock0, hclock1]
  simp only [positiveLoop_apply]
  have hangle : (a * Circle.exp (2 * Real.pi * (q.2 : ℝ))) *
      Circle.exp ((2 * Real.pi) * ((v.2 : ℝ) - (q.2 : ℝ))) =
      a * Circle.exp (2 * Real.pi * (v.2 : ℝ)) := by
    rw [mul_assoc, ← Circle.exp_add]
    congr 1
    congr 1
    ring
  have htime : (q.1 : ℝ) + ((v.1 : ℝ) - (q.1 : ℝ)) = (v.1 : ℝ) := by ring
  rw [hangle, htime]

/-- The actual unique fibre proves the map of these SAME punctured pairs. -/
theorem originalRotatedAnnulusPlaneSquare_punctured_mapsTo (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) (hq : squareInteriorZ q) :
    MapsTo (originalRotatedAnnulusPlaneSquare d a) ({q}ᶜ : Set SquareZ)
      ({originalRotatedAnnulusPlaneSquare d a q}ᶜ : Set E2) := by
  intro v hv h
  apply hv
  exact originalRotatedAnnulusSquare_interior_fibre d a q v hq (Subtype.ext h)

theorem originalSourcePlaneLocalTranslation_zero :
    originalSourcePlaneLocalTranslation (0 : E2) = LinearMap.id := by
  have hf : toContinuousMap (Homeomorph.subRight (0 : E2)) = ContinuousMap.id E2 := by
    apply ContinuousMap.ext
    intro x
    exact sub_zero x
  unfold originalSourcePlaneLocalTranslation integralRelativeHomologyMap
  rw [integralRelativeChainMap_eq_id _ _ _ hf, HomologicalComplex.homologyMap_id]
  rfl

/-- The actual affine clock chart has precisely the proved original
translation-normalized positive local H2 action. -/
theorem originalPositiveAffineClock_localIso_normalized (q : E2) :
    (originalSourcePlaneLocalTranslation (originalPositiveAffineClock q q)).comp
      (integralLocalHomologyOpenPartialHomeomorphIso 2
        (originalPositiveAffineClock q).toOpenPartialHomeomorph q (Set.mem_univ q)).hom.hom =
      originalSourcePlaneLocalTranslation q := by
  let b := originalPositiveAffineClock q
  have hb : MapsTo b ({q}ᶜ : Set E2) ({b q}ᶜ : Set E2) :=
    fun _ hx => b.injective.ne hx
  have h := originalGlobalChartPairMap_eq_localIso 2 b.toOpenPartialHomeomorph q
    (Set.mem_univ q) b.continuous hb
  change integralRelativeHomologyMap 2 (toContinuousMap b) hb =
    (integralLocalHomologyOpenPartialHomeomorphIso 2 b.toOpenPartialHomeomorph q
      (Set.mem_univ q)).hom.hom at h
  change (originalSourcePlaneLocalTranslation (b q)).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 b.toOpenPartialHomeomorph q
      (Set.mem_univ q)).hom.hom = originalSourcePlaneLocalTranslation q
  rw [← h]
  have hN (y : E2) (hy : y = 0)
      (hby : MapsTo b ({q}ᶜ : Set E2) ({y}ᶜ : Set E2)) :
      (originalSourcePlaneLocalTranslation y).comp
        (integralRelativeHomologyMap 2 (toContinuousMap b) hby) =
          originalSourcePlaneLocalTranslation q := by
    subst y
    rw [originalSourcePlaneLocalTranslation_zero, LinearMap.id_comp]
    exact originalPositiveAffineClock_localH2_translation q
  exact hN (b q) (originalPositiveAffineClock_self q) hb

/-- At EVERY original strictly interior square point there is an ACTUAL
chart for this SAME annulus map, whose ORIGINAL local H2 action is positive.
All three maps in the composition are actual constructed maps. -/
theorem exists_originalRotatedAnnulusPositiveSquareChart (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) (hq : squareInteriorZ q) :
    ∃ (eS : OpenPartialHomeomorph SquareZ E2) (hS : q ∈ eS.source),
      (∀ v, eS v = originalRotatedAnnulusPlaneSquare d a v) ∧
      (originalSourcePlaneLocalTranslation (eS q)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso 2 eS q hS).hom.hom =
        (originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)).comp
          (integralRelativeHomologyMap 2 originalUnitSquareEmbedding
            (originalUnitSquareEmbedding_punctured_mapsTo q)) := by
  obtain ⟨e, h0, he, hs, hi, hpos⟩ :=
    exists_originalAnnulusPositiveLocalHomologyChart d (a * positiveLoop q.2) q.1.property
  let b := originalPositiveAffineClock (originalUnitSquareEmbedding q)
  have hB : originalUnitSquareEmbedding q ∈ b.toOpenPartialHomeomorph.source :=
    Set.mem_univ _
  have hE : b (originalUnitSquareEmbedding q) ∈ e.source := by
    change originalPositiveAffineClock (originalUnitSquareEmbedding q)
      (originalUnitSquareEmbedding q) ∈ e.source
    rw [originalPositiveAffineClock_self]
    exact h0
  let eS := originalSquarePlaneChart.trans (b.toOpenPartialHomeomorph.trans e)
  have hS : q ∈ eS.source := ⟨hq, hB, hE⟩
  have heS (v : SquareZ) : eS v = originalRotatedAnnulusPlaneSquare d a v := by
    change e (b (originalUnitSquareEmbedding v)) = _
    rw [he]
    exact (originalRotatedAnnulusPlaneSquare_eq_timeAngle d a q v).symm
  have hQ : q ∈ originalSquarePlaneChart.source := hq
  have hC1 := integralLocalHomologyOpenPartialHomeomorphIso_trans 2
    originalSquarePlaneChart (b.toOpenPartialHomeomorph.trans e) q hQ ⟨hB, hE⟩
  have hC2 := integralLocalHomologyOpenPartialHomeomorphIso_trans 2
    b.toOpenPartialHomeomorph e (originalUnitSquareEmbedding q) hB hE
  let JS := (integralLocalHomologyOpenPartialHomeomorphIso 2
    originalSquarePlaneChart q hQ).hom.hom
  let JB := (integralLocalHomologyOpenPartialHomeomorphIso 2
    b.toOpenPartialHomeomorph (originalUnitSquareEmbedding q) hB).hom.hom
  let JE := (integralLocalHomologyOpenPartialHomeomorphIso 2 e
    (b (originalUnitSquareEmbedding q)) hE).hom.hom
  have hcomp : (integralLocalHomologyOpenPartialHomeomorphIso 2 eS q hS).hom.hom =
      JE.comp (JB.comp JS) := by
    have h1 := congrArg
      (fun I : integralLocalHomology 2 q ≅ integralLocalHomology 2 (eS q) => I.hom.hom) hC1
    have h2 := congrArg
      (fun I : integralLocalHomology 2 (originalUnitSquareEmbedding q) ≅
        integralLocalHomology 2 (e (b (originalUnitSquareEmbedding q))) => I.hom.hom) hC2
    change (integralLocalHomologyOpenPartialHomeomorphIso 2 eS q hS).hom.hom =
      (integralLocalHomologyOpenPartialHomeomorphIso 2
        (b.toOpenPartialHomeomorph.trans e) (originalUnitSquareEmbedding q) ⟨hB, hE⟩).hom.hom.comp JS at h1
    change (integralLocalHomologyOpenPartialHomeomorphIso 2
      (b.toOpenPartialHomeomorph.trans e) (originalUnitSquareEmbedding q) ⟨hB, hE⟩).hom.hom =
        JE.comp JB at h2
    exact h1.trans ((congrArg (fun L => L.comp JS) h2).trans (LinearMap.comp_assoc JS JB JE))
  have heMove : (originalSourcePlaneLocalTranslation (e (b (originalUnitSquareEmbedding q)))).comp JE =
      originalSourcePlaneLocalTranslation (b (originalUnitSquareEmbedding q)) := by
    have hN (x : E2) (hx : x = 0) (heX : x ∈ e.source) :
        (originalSourcePlaneLocalTranslation (e x)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso 2 e x heX).hom.hom =
            originalSourcePlaneLocalTranslation x := by
      subst x
      exact hpos
    exact hN (b (originalUnitSquareEmbedding q))
      (originalPositiveAffineClock_self (originalUnitSquareEmbedding q)) hE
  have hbMove : (originalSourcePlaneLocalTranslation (b (originalUnitSquareEmbedding q))).comp JB =
      originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q) :=
    originalPositiveAffineClock_localIso_normalized (originalUnitSquareEmbedding q)
  have hsMove : JS = integralRelativeHomologyMap 2 originalUnitSquareEmbedding
      (originalUnitSquareEmbedding_punctured_mapsTo q) :=
    originalSquarePlaneChart_localH2_hom q hq
  refine ⟨eS, hS, heS, ?_⟩
  change (originalSourcePlaneLocalTranslation (e (b (originalUnitSquareEmbedding q)))).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 eS q hS).hom.hom = _
  calc
    _ = (originalSourcePlaneLocalTranslation (e (b (originalUnitSquareEmbedding q)))).comp
        (JE.comp (JB.comp JS)) :=
      congrArg (fun L => (originalSourcePlaneLocalTranslation (e (b (originalUnitSquareEmbedding q)))).comp L) hcomp
    _ = ((originalSourcePlaneLocalTranslation (e (b (originalUnitSquareEmbedding q)))).comp JE).comp
        (JB.comp JS) := (LinearMap.comp_assoc _ _ _).symm
    _ = (originalSourcePlaneLocalTranslation (b (originalUnitSquareEmbedding q))).comp
        (JB.comp JS) := congrArg (fun L => L.comp (JB.comp JS)) heMove
    _ = ((originalSourcePlaneLocalTranslation (b (originalUnitSquareEmbedding q))).comp JB).comp JS :=
      (LinearMap.comp_assoc _ _ _).symm
    _ = (originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)).comp JS :=
      congrArg (fun L => L.comp JS) hbMove
    _ = _ := congrArg
      (fun L => (originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)).comp L) hsMove

/-- The SAME actual punctured annulus square map has the proved positive
translation-normalized action on every original integral local H2 class. -/
theorem originalRotatedAnnulusPlaneSquare_localH2_normalized (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) (hq : squareInteriorZ q) :
    (originalSourcePlaneLocalTranslation (originalRotatedAnnulusPlaneSquare d a q)).comp
        (integralRelativeHomologyMap 2 (originalRotatedAnnulusPlaneSquare d a)
          (originalRotatedAnnulusPlaneSquare_punctured_mapsTo d a q hq)) =
      (originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)).comp
        (integralRelativeHomologyMap 2 originalUnitSquareEmbedding
          (originalUnitSquareEmbedding_punctured_mapsTo q)) := by
  obtain ⟨eS, hS, heS, hnorm⟩ := exists_originalRotatedAnnulusPositiveSquareChart d a q hq
  have hfun : (eS : SquareZ → E2) = originalRotatedAnnulusPlaneSquare d a := funext heS
  have hc : Continuous (eS : SquareZ → E2) := by
    rw [hfun]
    exact (originalRotatedAnnulusPlaneSquare d a).continuous
  have hf : MapsTo eS ({q}ᶜ : Set SquareZ) ({eS q}ᶜ : Set E2) := by
    rw [hfun]
    exact originalRotatedAnnulusPlaneSquare_punctured_mapsTo d a q hq
  have hI := originalGlobalChartPairMap_eq_localIso 2 eS q hS hc hf
  rw [← hI] at hnorm
  have hMaps : (⟨eS, hc⟩ : C(SquareZ, E2)) = originalRotatedAnnulusPlaneSquare d a := by
    apply ContinuousMap.ext
    exact heS
  have hCong (F₁ F₂ : C(SquareZ, E2))
      (h₁ : MapsTo F₁ ({q}ᶜ : Set SquareZ) ({F₁ q}ᶜ : Set E2))
      (h₂ : MapsTo F₂ ({q}ᶜ : Set SquareZ) ({F₂ q}ᶜ : Set E2))
      (hF : F₁ = F₂) :
      (originalSourcePlaneLocalTranslation (F₁ q)).comp (integralRelativeHomologyMap 2 F₁ h₁) =
        (originalSourcePlaneLocalTranslation (F₂ q)).comp (integralRelativeHomologyMap 2 F₂ h₂) := by
    subst F₂
    rfl
  exact (hCong ⟨eS, hc⟩ (originalRotatedAnnulusPlaneSquare d a) hf
    (originalRotatedAnnulusPlaneSquare_punctured_mapsTo d a q hq) hMaps).symm.trans hnorm

end KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport
end
end SourceFundamentalExactBody10

section SourceFundamentalExactBody11

/-!
Candidate actual construction of the ORIGINAL SourceFundamentalCycle for the
SAME displayed annulus prism. At EVERY original intrinsic interior point,
actual annulus rotation moves the cut away, the actual positive local chart
compares the SAME square class with its SAME signed literal local cube, and
actual source-neighborhood excision reflects the comparison back to the SAME
source. Original relative class equality is converted to an actual three-chain.

The candidate has no fundamental-class, local-degree, or comparison hypothesis.
It MUST NOT be treated as established until all dependencies and this exact
file have their actual SOURCE/strict receipts. Even a successful source-cycle
construction does not provide ambient fundamental cycles, full Poincare
duality, Thom/normal/ambient Euler, signature, or the final intersection form.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusTriangulation
open KnotHolonomy.ContractRevision20261026.NativeActualSourceInteriorAnnulus
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalHomology
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareShrinking
open KnotHolonomy.ContractRevision20261026.NativeActualPositiveSquareChainNormalization
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusRotation
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPuncturedSquare
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSquareLocalChart
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceLocalInclusion
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusLocalTransport

namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceFundamentalCycle

variable {K : Representative}

private abbrev squareChain : Chain 2 SquareZ := square2ChainZ (ULift.up (1 : ℤ))

private theorem supportedIn_mono {X : Type} [TopologicalSpace X] (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) {c : Chain n X} (hc : SupportedIn n A c) :
    SupportedIn n B c := by
  unfold SupportedIn at hc ⊢
  rw [← integralSingularChainsIn_eq_range] at hc ⊢
  exact integralSingularChainsIn_mono n hAB hc

private theorem squareBoundary_subset_puncture (q : SquareZ) (hq : squareInteriorZ q) :
    originalSquareBoundary ⊆ ({q}ᶜ : Set SquareZ) := by
  intro v hv hvq
  subst v
  rcases hv with h | h | h | h
  · exact hq.1.1.ne' h
  · exact hq.1.2.ne h
  · exact hq.2.1.ne' h
  · exact hq.2.2.ne h

private theorem squareChain_localBoundary (q : SquareZ) (hq : squareInteriorZ q) :
    SupportedIn 1 ({q}ᶜ : Set SquareZ) ((integralSingularChains SquareZ).d 2 1 squareChain) :=
  supportedIn_mono 1 (squareBoundary_subset_puncture q hq) originalSquareChain_boundary_supported

private theorem planeTranslation_injective (p : E2) :
    Injective (originalSourcePlaneLocalTranslation p) := by
  let e := integralRelativeHomologyHomeomorphIso 2 (Homeomorph.subRight p)
    ({p}ᶜ : Set E2) ({0}ᶜ : Set E2)
    (fun _ hx => sub_ne_zero.mpr hx)
    (fun x hx h => hx (by
      change x + p = p at h
      exact add_right_cancel (h.trans (zero_add p).symm)))
  exact e.toLinearEquiv.injective

/-- Actual positive local normalization in the ORIGINAL plane, for the
SAME rotated annulus square chain and EVERY strictly positive cube radius. -/
theorem originalRotatedAnnulusSquare_plane_homologousCube (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) (hq : squareInteriorZ q) (r : ℝ) (hr : 0 < r) :
    HomologousModulo 2 ({originalRotatedAnnulusPlaneSquare d a q}ᶜ : Set E2)
      ((integralSingularChainMap (originalRotatedAnnulusPlaneSquare d a)).f 2 squareChain)
      (cubeChain 2 (originalPlaneCubeSimplex (originalRotatedAnnulusPlaneSquare d a q) r)) := by
  let F := originalRotatedAnnulusPlaneSquare d a
  have hc := squareChain_localBoundary q hq
  have hcF := originalRelativeTwoChain_map_boundary_supported F
    (originalRotatedAnnulusPlaneSquare_punctured_mapsTo d a q hq) squareChain hc
  have hcU := originalRelativeTwoChain_map_boundary_supported originalUnitSquareEmbedding
    (originalUnitSquareEmbedding_punctured_mapsTo q) squareChain hc
  have hCF := originalPlaneCubeChain_boundary_supported (F q) r hr
  have hCU := originalPlaneCubeChain_boundary_supported (originalUnitSquareEmbedding q) r hr
  apply (originalRelativeTwoClass_eq_iff _ _ _ hcF hCF).mp
  apply planeTranslation_injective (F q)
  have hN := LinearMap.congr_fun
    (originalRotatedAnnulusPlaneSquare_localH2_normalized d a q hq)
    (originalRelativeTwoClass ({q}ᶜ : Set SquareZ) squareChain hc)
  change originalSourcePlaneLocalTranslation (F q)
      (integralRelativeHomologyMap 2 F
        (originalRotatedAnnulusPlaneSquare_punctured_mapsTo d a q hq)
        (originalRelativeTwoClass ({q}ᶜ : Set SquareZ) squareChain hc)) =
    originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)
      (integralRelativeHomologyMap 2 originalUnitSquareEmbedding
        (originalUnitSquareEmbedding_punctured_mapsTo q)
        (originalRelativeTwoClass ({q}ᶜ : Set SquareZ) squareChain hc)) at hN
  rw [originalRelativeTwoClass_map, originalRelativeTwoClass_map] at hN
  have hSquare := (originalRelativeTwoClass_eq_iff
    ({originalUnitSquareEmbedding q}ᶜ : Set E2)
    ((integralSingularChainMap originalUnitSquareEmbedding).f 2 squareChain)
    (cubeChain 2 (originalPlaneCubeSimplex (originalUnitSquareEmbedding q) r)) hcU hCU).mpr
      (originalPositiveSquareShrinking_chainComparison q hq r hr)
  have hCubes : originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)
      (originalRelativeTwoClass ({originalUnitSquareEmbedding q}ᶜ : Set E2)
        (cubeChain 2 (originalPlaneCubeSimplex (originalUnitSquareEmbedding q) r)) hCU) =
    originalSourcePlaneLocalTranslation (F q)
      (originalRelativeTwoClass ({F q}ᶜ : Set E2)
        (cubeChain 2 (originalPlaneCubeSimplex (F q) r)) hCF) := by
    unfold originalSourcePlaneLocalTranslation
    rw [originalRelativeTwoClass_map, originalRelativeTwoClass_map]
    apply (originalRelativeTwoClass_eq_iff _ _ _ _ _).mpr
    rw [originalPlaneCubeChain_translate, originalPlaneCubeChain_translate]
    refine ⟨0, ?_⟩
    simp only [map_zero, sub_self, sub_zero]
    exact (LinearMap.range ((integralSingularChainMap
      (singularSubspaceInclusion ({0}ᶜ : Set E2))).f 2).hom).zero_mem
  exact hN.trans ((congrArg
    (originalSourcePlaneLocalTranslation (originalUnitSquareEmbedding q)) hSquare).trans hCubes)

/-- Actual original source local normalization, reflected from the SAME
plane comparison by actual neighborhood excision. The original g and its
literal source-coordinate condition are retained without change. -/
theorem originalRotatedAnnulusSquare_source_homologousCube (d : ImmersedDisk K)
    (a : Circle) (q : SquareZ) (hq : squareInteriorZ q) (r : ℝ) (hr : 0 < r)
    (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d))
    (hg : ∀ π t, (g π t : E2) = (originalRotatedAnnulusSquare d a q : E2) +
      r • cubeSimplexValue 2 π t) :
    HomologousModulo 2 ({originalRotatedAnnulusSquare d a q}ᶜ : Set (PuncturedSource d))
      ((integralSingularChainMap (originalRotatedAnnulusSquare d a)).f 2 squareChain)
      (cubeChain 2 g) := by
  have hc := squareChain_localBoundary q hq
  have hcS := originalRelativeTwoChain_map_boundary_supported (originalRotatedAnnulusSquare d a)
    (originalRotatedAnnulusSquare_punctured_mapsTo d a q hq) squareChain hc
  have hcC := originalSourceCubeChain_boundary_supported d
    (originalRotatedAnnulusSquare d a q) r hr g hg
  have hpS : (𝓡∂ 2).IsInteriorPoint (originalRotatedAnnulusSquare d a q) := by
    rw [originalRotatedAnnulusSquare_parametrization]
    exact (originalAnnulusParametrization_isInterior_iff d (a * positiveLoop q.2) q.1).mpr hq.1
  apply (originalRelativeTwoClass_eq_iff _ _ _ hcS hcC).mp
  apply originalSourceInclusion_localH2_injective d (originalRotatedAnnulusSquare d a q) hpS
  rw [originalRelativeTwoClass_map, originalRelativeTwoClass_map]
  have hF : (integralSingularChainMap (singularSubspaceInclusion (PuncturedSource d))).f 2
      ((integralSingularChainMap (originalRotatedAnnulusSquare d a)).f 2 squareChain) =
      (integralSingularChainMap (originalRotatedAnnulusPlaneSquare d a)).f 2 squareChain := by
    exact (congrArg (fun k : integralSingularChains SquareZ ⟶ integralSingularChains E2 =>
      k.f 2 squareChain) (integralSingularChainMap_comp (originalRotatedAnnulusSquare d a)
        (singularSubspaceInclusion (PuncturedSource d)))).symm
  apply (originalRelativeTwoClass_eq_iff _ _ _ _ _).mpr
  rw [hF, originalSourceCubeChain_inclusion d (originalRotatedAnnulusSquare d a q) r g hg]
  exact originalRotatedAnnulusSquare_plane_homologousCube d a q hq r hr

private theorem homologousModulo_two_trans {X : Type} [TopologicalSpace X]
    (A : Set X) {c e f : Chain 2 X}
    (hce : HomologousModulo 2 A c e) (hef : HomologousModulo 2 A e f) :
    HomologousModulo 2 A c f := by
  obtain ⟨b, hb⟩ := hce
  obtain ⟨a, ha⟩ := hef
  refine ⟨b + a, ?_⟩
  have heq : c - f - (integralSingularChains X).d 3 2 (b + a) =
      (c - e - (integralSingularChains X).d 3 2 b) +
      (e - f - (integralSingularChains X).d 3 2 a) := by
    rw [map_add]
    abel
  rw [heq]
  exact (LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f 2).hom).add_mem
    hb ha

/-- Reuse the actual original prism-square three-chain filler and take
its SAME actual rotated image. This comparison holds modulo EVERY subspace. -/
private theorem rotated_prism_square_homologous (d : ImmersedDisk K)
    (a : Circle) (A : Set (PuncturedSource d)) :
    HomologousModulo 2 A
      ((integralSingularChainMap (originalSourceAnnulusRotation d a)).f 2
        (originalSourceAnnulusTwoChain d))
      ((integralSingularChainMap (originalRotatedAnnulusSquare d a)).f 2 squareChain) := by
  obtain ⟨b, hb⟩ := exists_originalAnnulusPrismSquareFiller d
  let R := originalSourceAnnulusRotation d a
  have hF : (integralSingularChainMap R).f 2 (originalSourceAnnulusSquareTwoChain d) =
      (integralSingularChainMap (originalRotatedAnnulusSquare d a)).f 2 squareChain := by
    rw [originalSourceAnnulusSquareTwoChain_eq_map]
    exact (congrArg (fun k : integralSingularChains SquareZ ⟶
      integralSingularChains (PuncturedSource d) => k.f 2 squareChain)
        (integralSingularChainMap_comp (originalSourceAnnulusSquare d) R)).symm
  refine ⟨(integralSingularChainMap R).f 3 b, ?_⟩
  have hbound : (integralSingularChains (PuncturedSource d)).d 3 2
      ((integralSingularChainMap R).f 3 b) =
      (integralSingularChainMap R).f 2 (originalSourceAnnulusTwoChain d) -
        (integralSingularChainMap (originalRotatedAnnulusSquare d a)).f 2 squareChain := by
    calc
      _ = (integralSingularChainMap R).f 2
          ((integralSingularChains (PuncturedSource d)).d 3 2 b) :=
        (integralSingularChainMap_boundary 2 R b).symm
      _ = (integralSingularChainMap R).f 2
          (originalSourceAnnulusTwoChain d - originalSourceAnnulusSquareTwoChain d) :=
        congrArg ((integralSingularChainMap R).f 2) hb
      _ = (integralSingularChainMap R).f 2 (originalSourceAnnulusTwoChain d) -
          (integralSingularChainMap R).f 2 (originalSourceAnnulusSquareTwoChain d) := by rw [map_sub]
      _ = _ := congrArg (fun z => (integralSingularChainMap R).f 2
          (originalSourceAnnulusTwoChain d) - z) hF
  rw [hbound, sub_self]
  exact (LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f 2).hom).zero_mem

/-- The SAME displayed original annulus prism is an actual ORIGINAL
SourceFundamentalCycle. Every point, integer coefficient, permutation sign,
literal p+r*v coordinate, and original intrinsic-interior quantifier is kept.
No local normalization, orientation, cap, or fundamental-cycle input is used. -/
theorem actualOriginalSourceAnnulusFundamentalCycle (d : ImmersedDisk K) :
    SourceFundamentalCycle d (originalSourceAnnulusTwoChain d) := by
  constructor
  · exact originalSourceAnnulusTwoChain_boundary_supported d
  · intro p hp
    obtain ⟨a, q, hq, hqp, hpair⟩ := exists_originalPuncturedSquareAtEveryInterior d p hp
    obtain ⟨r, g, hr, hg⟩ := exists_originalSourcePositiveLocalSquare d p hp
    refine ⟨r, g, hr, hg, ?_⟩
    have hrot := originalSourceAnnulusRotation_prismHomologousAtInterior d a p hp
    have hfill := rotated_prism_square_homologous d a ({p}ᶜ : Set (PuncturedSource d))
    have hg' : ∀ π t, (g π t : E2) = (originalRotatedAnnulusSquare d a q : E2) +
        r • cubeSimplexValue 2 π t := by
      intro π t
      rw [hqp]
      exact hg π t
    have hnorm := originalRotatedAnnulusSquare_source_homologousCube d a q hq r hr g hg'
    rw [hqp] at hnorm
    exact homologousModulo_two_trans _ hrot (homologousModulo_two_trans _ hfill hnorm)

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceFundamentalCycle
end
end SourceFundamentalExactBody11

