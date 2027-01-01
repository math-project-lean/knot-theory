import OpenTube036
import CapConeRead036
import AnchorCharts036
import ConeLinear036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

open SourceActualTwoCapGluing001 SourceActualCapAttachment SourceOpenCollarGluing
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02.OriginalWeight809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OutgoingFields809
open SourceActualCapInteriorMembership SourceCapFilledTubeDiffeomorph SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Y₀" => normalized809Family x d n S hn
local notation "gp" => GP031044Record.buildGP01 x d S.completion
local notation "lift0" => PartialDiffeomorph I₄ I₄ Plane (X₀) ∞
local instance : TopologicalSpace (X₀) := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S

open SourceCapFilledSmoothManifold

theorem tube_anchor (p : CapSurface x) (hm : Sum.inr p ∈ actual962FullPiece x d n) :
    let q : actual962FullPiece x d n := ⟨Sum.inr p,hm⟩
    let j := actual962Chart x d n hn q
    ∃ E : PartialDiffeomorph I₄ I₄ Plane ↥(capAttachmentBall x d) ∞,
      ∀ v ∈ actual962NativeDomain x d n hn q, coneModel n v ∈ j.source →
        coneModel n v ∈ E.source ∧ E (coneModel n v) = actual962PiecePoint x d n q (j v) := by
  letI : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
    capFilledChartedSpace x d n hn
  letI : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
    capFilledIsManifold x d n hn
  let q : actual962FullPiece x d n := ⟨Sum.inr p,hm⟩
  let j := actual962Chart x d n hn q
  let J := Repair809.outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn q)
  let T := capFilledTubeDiffeomorph x d n hn p
  let U := capLocalNativeTubeDiffeomorph x d p
  let D := T.symm.trans U
  let E : Diffeomorph I₄ (modelWithCornersEuclideanHalfSpace 4) ↥(capAttachmentBall x d)
      ↥actualBallOpenInterior ∞ := actualBallInteriorDiffeomorph
  let t₀ := actual962PiecePoint x d n q q.val
  obtain ⟨F,hF⟩ := tube_hop J D E (T (capFullChartAnchor x d p)) t₀
  refine ⟨F,?_⟩
  intro v hv hv'
  obtain ⟨a,he,hp⟩ := cap_cone_pair x d n hn p q rfl v hv.1 hv'
  have hv₀ : j v ∈ actual962FullPiece x d n :=
    (actual962_window_subset (capFilledPositiveDeck x d n) hn
      (j.target ∩ (actual962FullPiece x d n : Set _)) hv.2).2
  let t := actual962PiecePoint x d n q (j v)
  have ht : t.val = (capLocalNativeTube x d p a).val :=
    (actual962_piece_point_val x d n q hv₀).trans (congrArg Subtype.val hp)
  have hJ : J (coneModel n v) = (T a).val :=
    he.trans (capFilledTubeDiffeomorph_actual x d n hn p a).symm
  have hg : (D (T a)).val = (E t).val := by
    change (U (T.symm (T a))).val = _
    rw [T.symm_apply_apply]
    apply Subtype.ext
    exact ht.symm
  exact hF _ hv' (T a) hJ t hg

theorem outgoing_anchor (p : CapSurface x) (hm : Sum.inr p ∈ actual962FullPiece x d n) :
    let q : actual962FullPiece x d n := ⟨Sum.inr p,hm⟩
    let C := outgoing809NormalizedChart x d n S hn q
    ∃ e : lift0, ∀ u : Axis2, axisBase u ∈ C.domain → anchored n C.projection u e := by
  let q : actual962FullPiece x d n := ⟨Sum.inr p,hm⟩
  let C := outgoing809NormalizedChart x d n S hn q
  let j := actual962Chart x d n hn q
  let t := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let G := (retained950NativeGauge t).symm
  let L := G.toDiffeomorph.toPartialDiffeomorph
  obtain ⟨R,hR⟩ := tube_anchor x d n hn p hm
  let D := GP031046.outgoingPieceDiffeomorph x d S.completion (gp)
  obtain ⟨H,hH⟩ := open_post D (actual962PiecePoint x d n q q.val)
  let F := (L.trans R).trans H
  have hMain (z : Plane) (hz : z ∈ C.domain) (ha : G (coneModel n z) ∈ j.source) :
      coneModel n z ∈ F.source ∧ C.projection z = F (coneModel n z) := by
    have hG : coneModel n (G z) = G (coneModel n z) :=
      (retained_cone n _).symm.trans (cone_gauge n t z)
    have hm₁ : G z ∈ actual962NativeDomain x d n hn q := hz.1
    have hV := hR (G z) hm₁ (hG.symm ▸ ha)
    rw [hG] at hV
    refine ⟨⟨⟨Set.mem_univ _,hV.1⟩,(hH _).1⟩,?_⟩
    change C.projection z = H (R (G (coneModel n z)))
    rw [hV.2,(hH _).2]
    rfl
  refine ⟨F,?_⟩
  intro u hu
  have hu' : G (axisBase u) ∈ actual962NativeDomain x d n hn q := hu.1
  have hj : G (coneModel n (axisBase u)) ∈ j.source := by
    rw [cone_axis]; exact hu'.1
  have he := (hMain (axisBase u) hu hj).1
  rw [cone_axis] at he
  refine ⟨he,?_⟩
  have hc : Continuous (fun z => G (coneModel n z)) := G.continuous.comp (cone_cont n hn)
  filter_upwards [C.domain_open.mem_nhds hu,hc.continuousAt (j.open_source.mem_nhds hj)] with z hz hv
  exact (hMain z hz hv).2
#print axioms tube_anchor
#print axioms outgoing_anchor
end Knot036.Chart
end
