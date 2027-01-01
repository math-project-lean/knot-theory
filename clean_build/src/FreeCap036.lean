import P053CapDeckMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false

open Set Function Topology
open scoped Topology

namespace Knot036.Tail

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceOpenCollarGluing SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n]

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "G" => actualOutgoingAuxiliaryAction x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => rightInclusion (outgoingActualNativeOverlap x d n hn)

private theorem no_fixed_open_left (k : ZMod n) (hk : k ≠ 0) (V : Set N)
    (hV : IsOpen V) (hfix : ∀ q ∈ V, (G).act k q = q)
    (a : nativeAuxCapInterior x d n) (ha : L a ∈ V) : False := by
  classical
  have hpre : IsOpen (L ⁻¹' V) :=
    hV.preimage (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous
  have hd := SourceCapPuncturedDensity.capCoverInclusion_dense_in_open
    x d n (nativeAuxCapInterior x d n)
  obtain ⟨c, hcV, hcDense⟩ := mem_closure_iff.mp (hd a) (L ⁻¹' V) hpre ha
  change c.val ∈ range (capCoverInclusion x d n) at hcDense
  obtain ⟨e, he⟩ := hcDense
  have hcore : actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e) =
      L c := by
    rw [he]
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos c.property]
  have hzero : (G).act 0 (L c) = L c := by
    rw [actualOutgoingAuxiliaryAction_left]
    simp
  apply hk
  apply actualOutgoingAuxiliaryAction_original_regular_injective x d n hn e
  change (G).act k (actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e)) =
    (G).act 0 (actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e))
  rw [hcore, hzero]
  exact hfix (L c) hcV

private theorem exists_negative_clock :
    ∃ t : outwardClockDomain x d, t.val < 0 := by
  have hzero : (0 : ℝ) ∈ (outwardClockDomain x d : Set ℝ) :=
    (outgoingNativeZeroClock x d).property
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (outwardClockDomain x d).isOpen 0 hzero
  have hneg : -ε / 2 < 0 := by linarith
  have hmem : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
    linarith
  exact ⟨⟨-ε / 2, hball hmem⟩, hneg⟩

theorem free_cap (k : ZMod n) (hk : k ≠ 0) (V : Set N)
    (hV : IsOpen V) (hfix : ∀ q ∈ V, (G).act k q = q) : V = ∅ := by
  refine Set.Subset.antisymm ?_ (empty_subset V)
  intro q hq
  exfalso
  obtain ⟨r, rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) q
  rcases r with a | t
  · exact no_fixed_open_left x d n hn k hk V hV hfix a hq
  · change R t ∈ V at hq
    let s (b : originalFullBoundary x d n) : OriginalOutgoingNativeTail x d n := (b, t.2)
    let U := (R ∘ s) ⁻¹' V
    have hR := rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)
    have hs : Continuous s := continuous_id.prodMk continuous_const
    have hU : IsOpen U := hV.preimage (hR.continuous.comp hs)
    have htU : t.1 ∈ U := hq
    -- A boundary point fixed at one clock is fixed at every clock.
    have htransfer (b : originalFullBoundary x d n) (hb : b ∈ U)
        (v : outwardClockDomain x d) : (G).act k (R (b, v)) = R (b, v) := by
      have he := hfix (R (s b)) hb
      rw [actualOutgoingAuxiliaryAction_tail] at he
      have htail := hR.injective he
      have hbase : (originalFullBoundaryDeck x d n hn)^[k.val] b = b :=
        (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val (s b)).1.symm.trans
          (congrArg (fun p : OriginalOutgoingNativeTail x d n => p.1) htail)
      rw [actualOutgoingAuxiliaryAction_tail]
      apply congrArg R
      apply Prod.ext
      · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val (b, v)).1.trans hbase
      · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val (b, v)).2
    let C : Set (outwardClockDomain x d) := {v | v.val < 0}
    have hC : IsOpen C := isOpen_Iio.preimage continuous_subtype_val
    let W : Set N := R '' (U ×ˢ C)
    have hW : IsOpen W := hR.isOpenMap _ (hU.prod hC)
    have hWfix : ∀ p ∈ W, (G).act k p = p := by
      rintro p ⟨⟨b, v⟩, h, rfl⟩
      exact htransfer b h.1 v
    obtain ⟨v, hv⟩ := exists_negative_clock x d
    let t' : OriginalOutgoingNativeTail x d n := (t.1, v)
    have ht' : t' ∈ range (outgoingActualNativeTailLeg x d n) := by
      rw [outgoingActualNativeTailLeg_range]
      exact hv
    obtain ⟨p, hp⟩ := ht'
    let a := outgoingOriginalBoundaryToNativeCap x d n hn p
    have ha : L a = R t' :=
      (outgoingActualNative_left_right_iff x d n hn a t').mpr ⟨p, rfl, hp⟩
    apply no_fixed_open_left x d n hn k hk W hW hWfix a
    rw [ha]
    exact ⟨t', ⟨htU, hv⟩, rfl⟩

#print axioms free_cap

end Knot036.Tail
end
