import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

theorem nativeDeck_hasFDerivAt (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    HasFDerivAt (A.deck i g) (A.deckDerivative i g x).toContinuousLinearMap x := by
  have hh := ((A.deck_smooth i g).differentiableOn (by simp) x hx).hasFDerivWithinAt
  rw [← A.deckDerivative_eq i g x hx] at hh
  exact hh.hasFDerivAt (A.domain_open i |>.mem_nhds hx)

theorem nativeDeckDerivative_add (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    (A.deckDerivative i (g+h) x).toContinuousLinearMap =
      (A.deckDerivative i g (A.deck i h x)).toContinuousLinearMap.comp
        (A.deckDerivative i h x).toContinuousLinearMap := by
  have hg := nativeDeck_hasFDerivAt A i g (A.deck i h x) (A.deck_mem i h x hx)
  have hh := nativeDeck_hasFDerivAt A i h x hx
  have hs := nativeDeck_hasFDerivAt A i (g+h) x hx
  have he : (A.deck i g ∘ A.deck i h) =ᶠ[𝓝 x] A.deck i (g+h) := by
    filter_upwards [A.domain_open i |>.mem_nhds hx] with z hz
    exact (A.deck_add i g h z hz).symm
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [(hg.comp x hh).fderiv,hs.fderiv] at hd
  exact hd.symm

theorem nativeDeckDerivative_add_apply (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (w : A.Model) :
    A.deckDerivative i (g+h) x w =
      A.deckDerivative i g (A.deck i h x) (A.deckDerivative i h x w) :=
  congrArg (fun L : A.Model →L[ℝ] A.Model => L w) (nativeDeckDerivative_add A i g h x hx)

theorem nativeDeckDerivative_add_symm_apply (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (w : A.Model) :
    (A.deckDerivative i (g+h) x).symm w =
      (A.deckDerivative i h x).symm ((A.deckDerivative i g (A.deck i h x)).symm w) := by
  apply (A.deckDerivative i (g+h) x).injective
  rw [(A.deckDerivative i (g+h) x).apply_symm_apply,nativeDeckDerivative_add_apply A i g h x hx]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem nativeDeckDerivative_zero (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (A.deckDerivative i 0 x).toContinuousLinearMap = ContinuousLinearMap.id ℝ A.Model := by
  have he : A.deck i 0 =ᶠ[𝓝 x] (fun z : A.Model => z) := by
    filter_upwards [A.domain_open i |>.mem_nhds hx] with z hz
    exact A.deck_zero i z hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [(nativeDeck_hasFDerivAt A i 0 x hx).fderiv] at hd
  change (A.deckDerivative i 0 x).toContinuousLinearMap = fderiv ℝ id x at hd
  exact hd.trans (hasFDerivAt_id (𝕜 := ℝ) x).fderiv

variable (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ) (R : NativeAlternatingTensorData A V B q)

theorem nativeAlternatingDeck_add (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension q (V i)) :
    R.toNativeLinearTransport.deck i (g+h) x T =
      R.toNativeLinearTransport.deck i g (A.deck i h x) (R.toNativeLinearTransport.deck i h x T) := by
  ext w
  rw [R.deck_apply i (g+h) x hx,R.deck_apply i g (A.deck i h x) (A.deck_mem i h x hx),
    R.deck_apply i h x hx,B.deck_add]
  have hw : (fun j => (A.deckDerivative i (g+h) x).symm (w j)) =
      fun j => (A.deckDerivative i h x).symm ((A.deckDerivative i g (A.deck i h x)).symm (w j)) := by
    funext j
    exact nativeDeckDerivative_add_symm_apply A i g h x hx (w j)
  rw [hw]

theorem nativeAlternatingDeck_zero (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeAlternating A.dimension q (V i)) : R.toNativeLinearTransport.deck i 0 x T = T := by
  have he : A.deckDerivative i 0 x = ContinuousLinearEquiv.refl ℝ A.Model := by
    apply DFunLike.ext
    intro w
    exact congrArg (fun L : A.Model →L[ℝ] A.Model => L w) (nativeDeckDerivative_zero A i x hx)
  ext w
  rw [R.deck_apply i 0 x hx,he,B.deck_zero]
  rfl

#print axioms nativeDeckDerivative_add
#print axioms nativeAlternatingDeck_add
#print axioms nativeAlternatingDeck_zero
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
