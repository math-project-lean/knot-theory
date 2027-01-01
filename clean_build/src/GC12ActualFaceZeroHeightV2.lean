import OriginalGC12ClippedPairH1106

noncomputable section
set_option autoImplicit false

open Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01 GC07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The original cap face, on the retained signed collar source, is
exactly its zero-height set. -/
theorem actualCapFace_iff_zeroHeight
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (r : ℝ)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (Φ : OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) (actualBoundary x d n hn × ℝ))
    (tar : Φ.target = (univ : Set (actualBoundary x d n hn)) ×ˢ Ioo (-r) r)
    (zero : ∀ b : actualBoundary x d n hn, γ (b.val,0) = b.val)
    (read : ∀ (b : actualBoundary x d n hn) (side : Bool) (t : ℝ), t ∈ Ico 0 r →
      Φ (inclusion (actualBoundary x d n hn) side (γ (b.val,t))) = (b,signedNormal side t))
    (inv : ∀ z ∈ Φ.target, Φ.symm z =
      inclusion (actualBoundary x d n hn) (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|)))
    (q : ActualAuxiliaryDouble x d n hn) (hq : q ∈ Φ.source) :
    q ∈ range (inclusion (actualBoundary x d n hn) true) \
      range (actualInteriorInclusion x d n hn) ↔ (Φ q).2 = 0 := by
  let B := actualBoundary x d n hn
  let U : Set (ActualAuxiliaryDouble x d n hn) := range (actualInteriorInclusion x d n hn)
  have ueq : U = inclusion B true '' Bᶜ := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,fun h => h p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,Classical.not_not.mp hp⟩,rfl⟩
  have hdom := signed_domain_criterion B r γ Φ tar zero read inv q hq
  have hU : q ∈ U ↔ 0 < (Φ q).2 := by
    rw [ueq]
    exact hdom.2
  change q ∈ range (inclusion B true) \ U ↔ (Φ q).2 = 0
  rw [Set.mem_sdiff, hdom.1, hU]
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt h.2) h.1
  · intro h
    exact ⟨h.ge, not_lt.mpr h.le⟩

#print axioms actualCapFace_iff_zeroHeight

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
