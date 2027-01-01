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

/-- Classify the literal clip of a retained native ball, using only the
window and signed-product fields of that same original V5 tuple. -/
theorem actualClippedWindowInteriorBoundaryReadback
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
    (S L : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (hfit : ∀ p, closure (S p) ⊆ L p)
    (hint : ∀ p, p.val ∈ range (actualInteriorInclusion x d n hn) →
      L p ⊆ range (actualInteriorInclusion x d n hn))
    (hbd : ∀ p, p.val ∉ range (actualInteriorInclusion x d n hn) → L p ⊆ Φ.source) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let U := range (actualInteriorInclusion x d n hn)
    ∀ p ∈ a,
      (p.val ∈ U → S p ⊆ U ∧ S p ∩ F = S p) ∧
      (p.val ∉ U → S p ⊆ Φ.source ∧ S p ∩ F = {q | q ∈ S p ∧ 0 ≤ (Φ q).2}) := by
  let B := actualBoundary x d n hn
  let F := range (inclusion B true)
  let U := range (actualInteriorInclusion x d n hn)
  have hUF : U ⊆ F := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  intro F' U' p _hp
  have hpfit : S p ⊆ L p := (subset_closure : S p ⊆ closure (S p)).trans (hfit p)
  constructor
  · intro hp
    have hSU : S p ⊆ U := hpfit.trans (hint p hp)
    exact ⟨hSU, inter_eq_left.mpr (hSU.trans hUF)⟩
  · intro hp
    have hSrc : S p ⊆ Φ.source := hpfit.trans (hbd p hp)
    refine ⟨hSrc,?_⟩
    ext q
    change (q ∈ S p ∧ q ∈ F) ↔ (q ∈ S p ∧ 0 ≤ (Φ q).2)
    constructor
    · rintro ⟨hqS,hqF⟩
      exact ⟨hqS,(signed_domain_criterion B r γ Φ tar zero read inv q (hSrc hqS)).1.mp hqF⟩
    · rintro ⟨hqS,hqt⟩
      exact ⟨hqS,(signed_domain_criterion B r γ Φ tar zero read inv q (hSrc hqS)).1.mpr hqt⟩

#print axioms actualClippedWindowInteriorBoundaryReadback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
