import P053RawPacketDerivatives

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
open GG29Construction

universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : AtlasLaws A) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (BL : AdjointLaws A L F B)

theorem cast_ordered_apply {i j : A.Chart} (h : i = j) (q : ℕ)
    (T : NativeOrdered A.dimension q (F i)) (v : Fin q → A.Model) :
    nativeFibreCast (fun i => NativeOrdered A.dimension q (F i)) h T v =
      nativeFibreCast F h (T v) := by
  cases h
  rfl

theorem cast_alternating_apply {i j : A.Chart} (h : i = j) (q : ℕ)
    (T : NativeAlternating A.dimension q (F i)) (v : Fin q → A.Model) :
    nativeFibreCast (fun i => NativeAlternating A.dimension q (F i)) h T v =
      nativeFibreCast F h (T v) := by
  cases h
  rfl

include BL
theorem ordered_identity (q : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeOrdered A.dimension q (F i)) :
    (orderedData A F B q).overlap (L.identity i) x
      (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.identity_source i).symm T) =
      nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.identity_target i).symm T := by
  apply ContinuousMultilinearMap.ext
  intro v
  change B.transition (L.identity i) x
    (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
      (L.identity_source i).symm T (fun j => (A.derivative (L.identity i) x).symm (v j))) = _
  rw [derivative_identity A L i x hx]
  simpa only [cast_ordered_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply] using BL.identity i x hx (T v)

theorem ordered_compose (q : ℕ) (a b : A.Arrow)
    (h : A.targetChart a = A.sourceChart b) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (hb : A.arrow a x ∈ A.arrowDomain b)
    (T : NativeOrdered A.dimension q (F (A.sourceChart a))) :
    (orderedData A F B q).overlap (L.compose a b h) x
      (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.compose_source a b h).symm T) =
      nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.compose_target a b h).symm
        ((orderedData A F B q).overlap b (A.arrow a x)
          (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i)) h
            ((orderedData A F B q).overlap a x T))) := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    cast_ordered_apply, derivative_comp A L a b h x hx hb,
    ContinuousLinearEquiv.symm_trans_apply]
  exact BL.compose a b h x hx hb _

theorem ordered_inverse (q : ℕ) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension q (F (A.sourceChart a))) :
    (orderedData A F B q).overlap (L.inverse a) (A.arrow a x)
      (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.inverse_source a).symm ((orderedData A F B q).overlap a x T)) =
      nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.inverse_target a).symm T := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    cast_ordered_apply, derivative_inverse A L a x hx,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply]
  exact BL.inverse a x hx _

theorem ordered_deckArrow (q : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension q (F i)) :
    (orderedData A F B q).overlap (L.deckArrow i g) x
      (nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.deckArrow_source i g).symm T) =
      nativeFibreCast (fun i => NativeOrdered A.dimension q (F i))
        (L.deckArrow_target i g).symm ((orderedData A F B q).deck i g x T) := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    cast_ordered_apply, derivative_deckArrow A L i g x hx]
  exact BL.deck i g x hx _

omit BL
theorem ordered_deck_zero (q : ℕ) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension q (F i)) :
    (orderedData A F B q).deck i 0 x T = T := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    deckDerivative_zero A i x hx, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, B.deck_zero]

theorem ordered_deck_add (q : ℕ) (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension q (F i)) :
    (orderedData A F B q).deck i (g+h) x T =
      (orderedData A F B q).deck i g (A.deck i h x)
        ((orderedData A F B q).deck i h x T) := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedData, ContinuousLinearEquiv.coe_coe, orderedTransport_apply,
    deckDerivative_add A i g h x hx, ContinuousLinearEquiv.symm_trans_apply, B.deck_add]

include BL
theorem alternating_identity (q : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeAlternating A.dimension q (F i)) :
    (alternatingData A F B q).overlap (L.identity i) x
      (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.identity_source i).symm T) =
      nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.identity_target i).symm T := by
  apply ContinuousAlternatingMap.ext
  intro v
  change B.transition (L.identity i) x
    (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
      (L.identity_source i).symm T (fun j => (A.derivative (L.identity i) x).symm (v j))) = _
  rw [derivative_identity A L i x hx]
  simpa only [cast_alternating_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply] using BL.identity i x hx (T v)

theorem alternating_compose (q : ℕ) (a b : A.Arrow)
    (h : A.targetChart a = A.sourceChart b) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (hb : A.arrow a x ∈ A.arrowDomain b)
    (T : NativeAlternating A.dimension q (F (A.sourceChart a))) :
    (alternatingData A F B q).overlap (L.compose a b h) x
      (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.compose_source a b h).symm T) =
      nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.compose_target a b h).symm
        ((alternatingData A F B q).overlap b (A.arrow a x)
          (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i)) h
            ((alternatingData A F B q).overlap a x T))) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingData, ContinuousLinearEquiv.coe_coe, alternatingTransport_apply,
    cast_alternating_apply, derivative_comp A L a b h x hx hb,
    ContinuousLinearEquiv.symm_trans_apply]
  exact BL.compose a b h x hx hb _

theorem alternating_inverse (q : ℕ) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension q (F (A.sourceChart a))) :
    (alternatingData A F B q).overlap (L.inverse a) (A.arrow a x)
      (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.inverse_source a).symm ((alternatingData A F B q).overlap a x T)) =
      nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.inverse_target a).symm T := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingData, ContinuousLinearEquiv.coe_coe, alternatingTransport_apply,
    cast_alternating_apply, derivative_inverse A L a x hx,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply]
  exact BL.inverse a x hx _

theorem alternating_deckArrow (q : ℕ) (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension q (F i)) :
    (alternatingData A F B q).overlap (L.deckArrow i g) x
      (nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.deckArrow_source i g).symm T) =
      nativeFibreCast (fun i => NativeAlternating A.dimension q (F i))
        (L.deckArrow_target i g).symm ((alternatingData A F B q).deck i g x T) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingData, ContinuousLinearEquiv.coe_coe, alternatingTransport_apply,
    cast_alternating_apply, derivative_deckArrow A L i g x hx]
  exact BL.deck i g x hx _

omit BL
theorem alternating_deck_zero (q : ℕ) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension q (F i)) :
    (alternatingData A F B q).deck i 0 x T = T := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingData, ContinuousLinearEquiv.coe_coe, alternatingTransport_apply,
    deckDerivative_zero A i x hx, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, B.deck_zero]

theorem alternating_deck_add (q : ℕ) (i : A.Chart) (g h : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension q (F i)) :
    (alternatingData A F B q).deck i (g+h) x T =
      (alternatingData A F B q).deck i g (A.deck i h x)
        ((alternatingData A F B q).deck i h x T) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [alternatingData, ContinuousLinearEquiv.coe_coe, alternatingTransport_apply,
    deckDerivative_add A i g h x hx, ContinuousLinearEquiv.symm_trans_apply, B.deck_add]



include BL in
theorem orderedLaws (r : ℕ) : TransportLaws A L
    (fun i => NativeOrdered A.dimension r (F i)) (orderedData A F B r).toNativeLinearTransport where
  identity := ordered_identity A L F B BL r
  inverse := ordered_inverse A L F B BL r
  compose := ordered_compose A L F B BL r
  deckArrow := ordered_deckArrow A L F B BL r
  deck_zero := ordered_deck_zero A F B r
  deck_add := ordered_deck_add A F B r
include BL in
theorem alternatingLaws (r : ℕ) : TransportLaws A L
    (fun i => NativeAlternating A.dimension r (F i)) (alternatingData A F B r).toNativeLinearTransport where
  identity := alternating_identity A L F B BL r
  inverse := alternating_inverse A L F B BL r
  compose := alternating_compose A L F B BL r
  deckArrow := alternating_deckArrow A L F B BL r
  deck_zero := alternating_deck_zero A F B r
  deck_add := alternating_deck_add A F B r
#print axioms orderedLaws
#print axioms alternatingLaws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
