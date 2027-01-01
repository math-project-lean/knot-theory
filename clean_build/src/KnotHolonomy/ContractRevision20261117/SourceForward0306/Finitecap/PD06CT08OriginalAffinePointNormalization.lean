import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartGermNaturality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ChartNormalizationReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCyclePointedChain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08SignedCyclePointReadback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]

private theorem ct08_pair_map_congr {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (n : ℕ) {f g : C(U,V)} (h : f = g) {A : Set U} {B : Set V}
    (hf : MapsTo f A B) (hg : MapsTo g A B) :
    integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  subst g
  rfl

/-- An injective native continuous pair map whose restriction is the actual
source chart reads the same local map via a true open neighborhood.
The extension value away from the neighborhood plays no role. -/
theorem ct08_continuous_pair_map_local_chart_readback
    (n : ℕ) (f : C(X,Y)) (p : X) (e : OpenPartialHomeomorph X Y)
    (U : Set X) (o : IsOpen U) (pu : p ∈ U) (sub : U ⊆ e.source)
    (equal : EqOn e f U) (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ)) :
    (castLocal n (equal pu)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso n e p (sub pu)).hom.hom =
      integralRelativeHomologyMap n f mf := by
  let J := integralLocalHomologyNeighborhoodIso n p U o pu
  let j := singularSubspaceInclusion U
  let A : Set U := {⟨p,pu⟩}ᶜ
  let g : C(U,Y) := ⟨fun x => e x,(e.continuousOn.mono sub).domRestrict⟩
  have gg : g = f.comp j := ContinuousMap.ext (fun x => equal x.property)
  have me : MapsTo g A ({e p}ᶜ) := fun x hx h => hx (Subtype.ext (e.injOn (sub x.property) (sub pu) h))
  have jf := neighborhoodPointComplement_mapsTo p U pu
  have mg : MapsTo g A ({f p}ᶜ) := gg.symm ▸ (mf.comp jf)
  have c := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U o pu sub
  have h := integralRelativeHomologyMap_comp n j f jf mf
  apply LinearMap.ext
  intro x
  obtain ⟨b,hb⟩ := J.toLinearEquiv.surjective x
  change J.hom.hom b = x at hb
  rw [←hb]
  change castLocal n (equal pu) ((integralLocalHomologyOpenPartialHomeomorphIso n e p (sub pu)).hom.hom
    (J.hom.hom b)) = _
  have y := LinearMap.congr_fun c b
  rw [show (integralLocalHomologyOpenPartialHomeomorphIso n e p (sub pu)).hom.hom (J.hom.hom b) =
      integralRelativeHomologyMap n g me b from y]
  exact (local_targetPoint_cast n A g (equal pu) me mg b).trans
    ((LinearMap.congr_fun (ct08_pair_map_congr n gg mg (mf.comp jf)) b).trans
      (LinearMap.congr_fun h b))

#print axioms ct08_continuous_pair_map_local_chart_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X Y E : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restricting a physical point chart through the actual core chart commutes
with the native integer point-pair map and the same final recentering. -/
theorem ct08_chart_to_zero_trans (n : ℕ)
    (i : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph Y E) (p : X)
    (hi : p ∈ i.source) (he : i p ∈ e.source) (z : integralLocalHomology n p) :
    physicalChartToZero n (i.trans e) p ⟨hi,he⟩ z =
      physicalChartToZero n e (i p) he
        ((integralLocalHomologyOpenPartialHomeomorphIso n i p hi).hom.hom z) := by
  rw [physicalChartToZero_readback,physicalChartToZero_readback]
  rw [integralLocalHomologyOpenPartialHomeomorphIso_trans n i e p hi he] <;> rfl

#print axioms ct08_chart_to_zero_trans
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X Y E : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The source affine map is already centered, so its actual relative pair
map is exactly the normalizing chart map, with no arbitrary shift left. -/
theorem ct08_centered_continuous_pair_map_chart_readback
    (n : ℕ) (g : C(X,E)) (p : X) (zero : g p = 0)
    (e : OpenPartialHomeomorph X E) (U : Set X) (o : IsOpen U) (pu : p ∈ U)
    (sub : U ⊆ e.source) (ag : EqOn e g U)
    (mg : MapsTo g ({p}ᶜ) ({(0:E)}ᶜ)) (v : integralLocalHomology n p) :
    physicalChartToZero n e p (sub pu) v = integralRelativeHomologyMap n g mg v := by
  let e0 := recenteredLocalChart e p
  have eg0 : e p = 0 := (ag pu).trans zero
  have b : U ⊆ e0.source := fun _ h => ⟨sub h,trivial⟩
  have localEq : EqOn e0 g U := by
    intro z hz
    rw [recenteredLocalChart_apply,ag hz,eg0,sub_zero]
  have m' : MapsTo g ({p}ᶜ) ({g p}ᶜ) := zero.symm ▸ mg
  have h := ct08_continuous_pair_map_local_chart_readback n g p e0 U o pu b localEq m'
  let w := (integralLocalHomologyOpenPartialHomeomorphIso n e0 p (b pu)).hom.hom v
  have e00 : e0 p = 0 := recenteredLocalChart_point e p
  change (castLocal n e00) w = _
  calc
    _ = (castLocal n zero) ((castLocal n (localEq pu)) w) :=
      (LinearMap.congr_fun (castLocal_comp n (localEq pu) zero) w).symm
    _ = (castLocal n zero) (integralRelativeHomologyMap n g m' v) :=
      congrArg (castLocal n zero) (LinearMap.congr_fun h v)
    _ = _ := local_targetPoint_cast n ({p}ᶜ) g zero m' mg v

/-- A real chart on Σ composed with the local core chart and normalized
to zero commutes with the exact continuous original source-to-Σ pair map. -/
theorem ct08_normalized_core_chart_naturality
    (n : ℕ) (f : C(X,Y)) (p : X) (c : OpenPartialHomeomorph X Y)
    (U : Set X) (o : IsOpen U) (pu : p ∈ U) (sub : U ⊆ c.source)
    (eq : EqOn c f U) (mf : MapsTo f ({p}ᶜ) ({f p}ᶜ))
    (e : OpenPartialHomeomorph Y E) (he : f p ∈ e.source)
    (v : integralLocalHomology n p) :
    physicalChartToZero n (c.trans e) p ⟨sub pu,show c p ∈ e.source from (eq pu).symm ▸ he⟩ v =
      physicalChartToZero n e (f p) he (integralRelativeHomologyMap n f mf v) := by
  have h := ct08_continuous_pair_map_local_chart_readback n f p c U o pu sub eq mf
  rw [←LinearMap.congr_fun h v]
  let w := (integralLocalHomologyOpenPartialHomeomorphIso n c p (sub pu)).hom.hom v
  rw [ct08_chart_to_zero_trans]
  have pointRead {q : Y} (s : c p = q) (hq : q ∈ e.source) :
      physicalChartToZero n e (c p) (s.symm ▸ hq) w =
        physicalChartToZero n e q hq ((castLocal n s) w) := by
    subst q
    rfl
  exact pointRead (eq pu) he

#print axioms ct08_centered_continuous_pair_map_chart_readback
#print axioms ct08_normalized_core_chart_naturality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

open Set CategoryTheory CategoryTheory.Limits Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open Geometry.GP02 PD06 PD05 PD04 DG01.RationalCap
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "P" => PuncturedSource d.disk
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G

theorem ct08_original_source_to_sigma_complement (p : P) :
    MapsTo (actual_CT08_whole_original_source_to_Sigma x d G) ({p}ᶜ)
      ({actual_CT08_whole_original_source_to_Sigma x d G p}ᶜ) := by
  intro a ha h
  exact ha (ct08_original_core_lift_injective x d G ((retainedInDivisor_open x d G).injective h))

/-- Exact true integral relative map immediately followed by the same
rational scalar extension, on a single physical original interior point.
The output is the actual point restriction of the same closed Σ chain. -/
theorem ct08_signed_cycle_point_is_original_native_relative_map
    (z : Chain 2 P) (orig : SourceFundamentalCycle d.disk z)
    (p : P) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (c : Chain 2 R) (a : Chain 2 physicalIncomingDisk) (b : Chain 2 (outgoingParameterOpen x d))
    (cy : (integralSingularChains Y).d 2 1 (sigmaCT08ClosedChain x d G c a b) = 0)
    (chain_eq : let q := actual_CT08_whole_original_source_to_Sigma x d G p
      let proj := (sigmaCT08IntegralProjection x d G ({q}ᶜ)).f 2
      proj.hom (sigmaCT08ClosedChain x d G c a b) =
        proj.hom ((integralSingularChainMap (actual_CT08_whole_original_source_to_Sigma x d G)).f 2 z)) :
    let f := actual_CT08_whole_original_source_to_Sigma x d G
    let q := f p
    (absoluteRestriction Y 2 {q}).hom (sigmaCT08AbsoluteClass x d G c a b cy) =
      (integerToRationalRelativeH ({q}ᶜ) 2).hom
        (integralRelativeHomologyMap 2 f (ct08_original_source_to_sigma_complement x d G p)
          (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp))) := by
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let q := f p
  let A := ({p}ᶜ : Set P)
  let B := ({q}ᶜ : Set Y)
  let hz := original_source_boundary_avoids_interior d.disk z orig p hp
  let fm := ct08_original_source_to_sigma_complement x d G p
  change (absoluteRestriction Y 2 {q}).hom (rationalAbsoluteOfIntTwoCycle (sigmaCT08IntCycle x d G c a b cy)) =
    (integerToRationalRelativeH B 2).hom (integralRelativeHomologyMap 2 f fm (originalRelativeTwoClass A z hz))
  rw [rationalAbsoluteOfIntTwoCycle_point,originalRelativeTwoClass_map]
  apply congrArg (integerToRationalRelativeH B 2).hom
  unfold originalRelativeTwoClass
  apply congrArg (moduleHomologyClass ((integralRelativeChains B).sc 2))
  apply Subtype.ext
  exact chain_eq

#print axioms ct08_original_source_to_sigma_complement
#print axioms ct08_signed_cycle_point_is_original_native_relative_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
