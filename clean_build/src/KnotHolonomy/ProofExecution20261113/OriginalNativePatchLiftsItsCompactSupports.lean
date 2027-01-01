import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential


namespace KnotHolonomy.ProofExecution20261113.OriginalNativePatchLiftsItsCompactSupports

theorem native_patch_lifts_its_compact_supports :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (N : NativeAtlasData X)
    (_L : NativeAtlasLaws N) (i : N.Chart) (K : Set X),
    IsCompact K → K ⊆ N.projection i '' N.domain i →
      IsCompact (N.domain i ∩ N.projection i ⁻¹' K) := by
  intro X _ _ N L i K hc hs
  have localLift (p : K) : ∃ C : Set N.Model, IsCompact C ∧ C ⊆ N.domain i ∧
      p.val ∈ N.projection i '' interior C := by
    obtain ⟨z, hz, he⟩ := hs p.property
    obtain ⟨C, hC, hzC, hd⟩ := exists_compact_subset (N.domain_open i) hz
    exact ⟨C, hC, hd, z, hzC, he⟩
  choose C hC hd hp using localLift
  let V (p : K) := N.projection i '' interior (C p)
  have ho (p : K) : IsOpen (V p) :=
    N.projection_open i _ isOpen_interior (interior_subset.trans (hd p))
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover V ho
    (fun p h => mem_iUnion.mpr ⟨⟨p,h⟩, hp ⟨p,h⟩⟩)
  let D := ⋃ p ∈ F, C p
  have hD : IsCompact D := F.finite_toSet.isCompact_biUnion (fun p _ => hC p)
  have hDom : D ⊆ N.domain i := iUnion₂_subset fun p _ => hd p
  obtain ⟨U, hDU, hU, hu, hdeck, _⟩ :=
    Knot036.Chart.saturated_enlarge N L i D hD hDom
  have he : N.domain i ∩ N.projection i ⁻¹' K = U ∩ N.projection i ⁻¹' K := by
    refine Subset.antisymm ?_ (fun _ h => ⟨hu h.1, h.2⟩)
    intro y hy
    obtain ⟨p, hpf, z, hz, he⟩ := mem_iUnion₂.mp (hF hy.2)
    have hzU : z ∈ U := hDU (mem_iUnion₂.mpr ⟨p, hpf, interior_subset hz⟩)
    obtain ⟨g, hg⟩ := (N.projection_fibres i z y (hu hzU) hy.1).mp he
    exact ⟨(hdeck g) ▸ (show y ∈ N.deck i g '' U from ⟨z, hzU, hg⟩), hy.2⟩
  rw [he]
  exact hU.of_isClosed_subset
    (((N.projection_continuous i).mono hu).preimage_isClosed_of_isClosed hU.isClosed hc.isClosed)
    inter_subset_left

private theorem checkedExpected :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (N : NativeAtlasData X)
    (_L : NativeAtlasLaws N) (i : N.Chart) (K : Set X),
    IsCompact K → K ⊆ N.projection i '' N.domain i →
      IsCompact (N.domain i ∩ N.projection i ⁻¹' K) := native_patch_lifts_its_compact_supports

end KnotHolonomy.ProofExecution20261113.OriginalNativePatchLiftsItsCompactSupports
