import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact

/-!
SOURCE-FIRST / UNBUILT. Exactly two NEWOWN heads on the SAME original
axis-filled cap carrier and its actual final topology. The existing
whole-carrier map P=Sum.map(capPositiveDeck,id) already fixes the literal
axis and intertwines EVERY full normal disk chart with +deckRoot rotation,
including zero. We do not retag complement-only topology as full topology.

First, final-topology testing proves actual Continuous P from original
cover continuity and the actual full-chart rotation equation. Second,
the literal sum equivalence (capPositiveDeck.toEquiv, Equiv.refl axis)
is promoted to a homeomorphism: compactness/T2 are the already-constructed
same-cap producers, not new assumptions. Inverse continuity is proved
directly by closed compact images, not postulated or inferred from a
discontinuous sum topology. The actual inverse is Sum.map(deck.symm,id).

All original x/d/n>0, both carrier branches, metric/Raw/operators and
SOURCE+1/fullquantifiers are unchanged. No new space, chart, action,
orientation or physical metric is selected. This module does NOT yet
restrict to capInteriorOpen=literal manifold interiorOpen(H4). That
requires a separate genuine interior-preservation lemma. Finite period,
ZMod action, positive-deck/Hc pullback eta convention, finiteGamma sector,
variable flat coefficient frame/PD/fullA8 remain separate OPEN.
Lean/import/guard/probe/PC/network/download/transfer/spawn0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074

open Set Function Topology Metric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapFilledCompact SourceCapFilledHausdorff SourceFiniteFourier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The literal axis-filled positive generator is continuous in the
ORIGINAL final topology, tested on cover inclusion and ALL full charts. -/
theorem capFilledPositiveDeck_continuous (n : ℕ) (hn : 0 < n) :
    Continuous (capFilledPositiveDeck x d n) := by
  apply (continuous_from_capFilled_iff x d n (capFilledPositiveDeck x d n)).mpr
  constructor
  · change Continuous (capCoverInclusion x d n ∘ capPositiveDeck x d n)
    exact (capCoverInclusion_continuous x d n).comp (capPositiveDeck x d n).continuous
  · intro p
    have hrot : Continuous (nativeFullDiskPositiveDeck n (capLocalNativeRadius x d)) :=
      (Complex.orthonormalBasisOneI.repr.continuous.comp
        ((continuous_const : Continuous (fun _ : ball (0 : E2) (capLocalNativeRadius x d) => deckRoot n)).mul
          (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val))).subtype_mk _
    have hchart : capFilledPositiveDeck x d n ∘ capFullChartMap x d n p =
        capFullChartMap x d n p ∘
          (fun a : CapFullChartDomain x d p =>
            (a.1, nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) a.2)) :=
      funext (fun a => capFilledPositiveDeck_chart x d n hn p a.1 a.2)
    rw [hchart]
    exact (capFullChartMap_continuous x d n p).comp
      (continuous_fst.prodMk (hrot.comp continuous_snd))

/-- A genuine homeomorphism on the SAME whole cap, with original P as
toFun and the original complement inverse/fixed axis as invFun. Compact
Hausdorff data are produced internally; no caller continuity/inverse law. -/
def capFilledPositiveDeckHomeomorph (n : ℕ) (hn : 0 < n) :
    CapFilledCarrier x d n ≃ₜ CapFilledCarrier x d n := by
  classical
  letI := capFilled_compactSpace x d n hn
  letI := capFilled_t2Space x d n
  let b : CapFilledCarrier x d n ≃ CapFilledCarrier x d n :=
    Equiv.sumCongr (capPositiveDeck x d n).toEquiv (Equiv.refl (CapSurface x))
  have hb : Continuous (b : CapFilledCarrier x d n → CapFilledCarrier x d n) := by
    change Continuous (capFilledPositiveDeck x d n)
    exact capFilledPositiveDeck_continuous x d n hn
  have hbi : Continuous (b.symm : CapFilledCarrier x d n → CapFilledCarrier x d n) := by
    rw [continuous_def]
    intro V hV
    have hc : IsClosed (b '' Vᶜ) := (hV.isClosed_compl.isCompact.image hb).isClosed
    have hset : b.symm ⁻¹' V = (b '' Vᶜ)ᶜ := by
      ext z
      constructor
      · intro hz
        rintro ⟨a, ha, heq⟩
        have hae : a = b.symm z := by
          simpa only [b.symm_apply_apply] using congrArg b.symm heq
        exact ha (hae.symm ▸ hz)
      · intro hz
        by_contra h
        exact hz ⟨b.symm z, h, b.apply_symm_apply z⟩
    rw [hset]
    exact hc.isOpen_compl
  exact { toEquiv := b, continuous_toFun := hb, continuous_invFun := hbi }

end KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
