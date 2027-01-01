import OX07OriginalReadback

/-! Literal value conjugation of the original native invariant forms.
All comparisons with real forms are made on the actual native domains or
on the closed parameter simplex; no equality of arbitrary extensions is
required. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Set
open scoped ContDiff Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC22R1
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)

def conjugateForm (k : ℕ) (a : InvariantForm N k) : InvariantForm N k where
  coefficient i z := SC22Deck.conjugateCoefficient k (a.coefficient i z)
  smooth i := (SC22Deck.conjugateCoefficient (E := N.Model) k).contDiff.comp_contDiffOn
    (a.smooth i)
  deck_invariant i g z hz := by
    apply ContinuousAlternatingMap.ext
    intro v
    change starRingEnd ℂ
      (((a.coefficient i (N.deck i g z)).compContinuousLinearMap
        (N.deckDerivative i g z).toContinuousLinearMap) v) =
      starRingEnd ℂ (a.coefficient i z v)
    exact congrArg (fun A : N.Model [⋀^Fin k]→L[ℝ] ℂ => starRingEnd ℂ (A v))
      (a.deck_invariant i g z hz)
  arrow_invariant u z hz := by
    apply ContinuousAlternatingMap.ext
    intro v
    change starRingEnd ℂ
      (((a.coefficient (N.targetChart u) (N.arrow u z)).compContinuousLinearMap
        (N.derivative u z).toContinuousLinearMap) v) =
      starRingEnd ℂ (a.coefficient (N.sourceChart u) z v)
    exact congrArg (fun A : N.Model [⋀^Fin k]→L[ℝ] ℂ => starRingEnd ℂ (A v))
      (a.arrow_invariant u z hz)

theorem conjugateForm_coefficient (k : ℕ) (a : InvariantForm N k)
    (i : N.Chart) (z : N.Model) (v : Fin k → N.Model) :
    (conjugateForm N k a).coefficient i z v = starRingEnd ℂ (a.coefficient i z v) := rfl

theorem isReal_iff_conjugateForm_eqOn (k : ℕ) (a : InvariantForm N k) :
    IsReal N a ↔ ∀ i, EqOn ((conjugateForm N k a).coefficient i)
      (a.coefficient i) (N.domain i) := by
  constructor
  · intro ha i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change starRingEnd ℂ (a.coefficient i z v) = a.coefficient i z v
    apply Complex.ext
    · rfl
    · change -(a.coefficient i z v).im = (a.coefficient i z v).im
      rw [ha i z hz v]
      exact neg_zero
  · intro h i z hz v
    have hi := congrArg (fun A : N.Model [⋀^Fin k]→L[ℝ] ℂ => (A v).im) (h i hz)
    change -(a.coefficient i z v).im = (a.coefficient i z v).im at hi
    linarith

theorem nativeAffineReadback_conjugate (m k : ℕ) (s : (nativeSSet N) _⦋m⦌)
    (a : InvariantForm N k)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : NativeAffineReadback N m k s a alpha) :
    NativeAffineReadback N m k s (conjugateForm N k a)
      (fun z => SC22Deck.conjugateCoefficient k (alpha z)) := by
  intro i U hU f hf hfm hfv z hz hzU
  apply ContinuousAlternatingMap.ext
  intro v
  change starRingEnd ℂ (alpha z v) = _
  rw [ha i U hU f hf hfm hfv z hz hzU]
  rfl

theorem pullbackCoefficient_conjugate (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) :
    EqOn (pullbackCoefficient N I m k s (conjugateForm N k a))
      (fun z => SC22Deck.conjugateCoefficient k (pullbackCoefficient N I m k s a z))
      (IF01.coordinateSimplex m) :=
  nativeAffineReadback_unique N m k s (conjugateForm N k a) _ _
    (I.readback m k s (conjugateForm N k a))
    (nativeAffineReadback_conjugate N m k s a _ (I.readback m k s a))

theorem pullbackCoefficient_isReal (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) (ha : IsReal N a)
    (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m)
    (v : Fin k → IF01.Coordinates m) :
    (pullbackCoefficient N I m k s a z v).im = 0 := by
  obtain ⟨i,U,hU,hzU,f,hf,hfm,hfv⟩ := actual_native_affine_lift N m s z hz
  rw [pullbackCoefficient_readback N I m k s a i U hU f hf hfm hfv z hz hzU]
  exact ha i (f z) (hfm hzU) (fun j => fderiv ℝ f z (v j))

theorem pullbackCoefficient_conjugate_of_isReal (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) (ha : IsReal N a) :
    EqOn (pullbackCoefficient N I m k s (conjugateForm N k a))
      (pullbackCoefficient N I m k s a) (IF01.coordinateSimplex m) := by
  intro z hz
  rw [pullbackCoefficient_conjugate N I m k s a hz]
  apply ContinuousAlternatingMap.ext
  intro v
  change starRingEnd ℂ (pullbackCoefficient N I m k s a z v) = _
  apply Complex.ext
  · rfl
  · change -(pullbackCoefficient N I m k s a z v).im =
      (pullbackCoefficient N I m k s a z v).im
    rw [pullbackCoefficient_isReal N I m k s a ha z hz v]
    exact neg_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
