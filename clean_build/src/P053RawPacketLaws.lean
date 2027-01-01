import NativePacketStage
/-! Only the original groupoid, lift and fibre transport equations used by
compact packet gluing. Orientation is absent because gluing does not use it.
Actual retained and auxiliary suppliers are proved in separate modules. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
universe u v
structure AtlasLaws {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) where
  identity : A.Chart → A.Arrow
  identity_source : ∀ i, A.sourceChart (identity i) = i
  identity_target : ∀ i, A.targetChart (identity i) = i
  identity_domain : ∀ i, A.arrowDomain (identity i) = A.domain i
  identity_apply : ∀ i x, x ∈ A.domain i → A.arrow (identity i) x = x
  inverse : A.Arrow → A.Arrow
  inverse_source : ∀ a, A.sourceChart (inverse a) = A.targetChart a
  inverse_target : ∀ a, A.targetChart (inverse a) = A.sourceChart a
  inverse_involutive : ∀ a, inverse (inverse a) = a
  inverse_mem : ∀ a x, x ∈ A.arrowDomain a →
    A.arrow a x ∈ A.arrowDomain (inverse a)
  inverse_apply : ∀ a x, x ∈ A.arrowDomain a →
    A.arrow (inverse a) (A.arrow a x) = x
  compose : ∀ a b, A.targetChart a = A.sourceChart b → A.Arrow
  compose_source : ∀ a b h, A.sourceChart (compose a b h) = A.sourceChart a
  compose_target : ∀ a b h, A.targetChart (compose a b h) = A.targetChart b
  compose_mem : ∀ a b h x, x ∈ A.arrowDomain a →
    A.arrow a x ∈ A.arrowDomain b → x ∈ A.arrowDomain (compose a b h)
  compose_apply : ∀ a b h x, x ∈ A.arrowDomain a →
    A.arrow a x ∈ A.arrowDomain b →
      A.arrow (compose a b h) x = A.arrow b (A.arrow a x)
  deckArrow : ∀ i, ZMod (A.order i) → A.Arrow
  deckArrow_source : ∀ i g, A.sourceChart (deckArrow i g) = i
  deckArrow_target : ∀ i g, A.targetChart (deckArrow i g) = i
  deckArrow_domain : ∀ i g, A.arrowDomain (deckArrow i g) = A.domain i
  deckArrow_apply : ∀ i g x, x ∈ A.domain i →
    A.arrow (deckArrow i g) x = A.deck i g x
  lift_complete : ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j →
    A.projection i x = A.projection j y →
      ∃ a, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y

structure AdjointLaws {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : AtlasLaws A) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) where
  identity : ∀ i x, x ∈ A.domain i → ∀ v : V i,
    B.transition (L.identity i) x (nativeFibreCast V (L.identity_source i).symm v) =
      nativeFibreCast V (L.identity_target i).symm v
  inverse : ∀ a x, x ∈ A.arrowDomain a → ∀ v : V (A.sourceChart a),
    B.transition (L.inverse a) (A.arrow a x)
      (nativeFibreCast V (L.inverse_source a).symm (B.transition a x v)) =
      nativeFibreCast V (L.inverse_target a).symm v
  compose : ∀ a b h x, x ∈ A.arrowDomain a → A.arrow a x ∈ A.arrowDomain b →
    ∀ v : V (A.sourceChart a),
      B.transition (L.compose a b h) x
        (nativeFibreCast V (L.compose_source a b h).symm v) =
      nativeFibreCast V (L.compose_target a b h).symm
        (B.transition b (A.arrow a x) (nativeFibreCast V h (B.transition a x v)))
  deck : ∀ i g x, x ∈ A.domain i → ∀ v : V i,
    B.transition (L.deckArrow i g) x
      (nativeFibreCast V (L.deckArrow_source i g).symm v) =
      nativeFibreCast V (L.deckArrow_target i g).symm (B.deck i g v)

structure TransportLaws {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
    (L : AtlasLaws A) (H : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (R : NativeLinearTransport A H) : Prop where
  identity : ∀ i x, x ∈ A.domain i → ∀ T : H i,
    R.overlap (L.identity i) x (nativeFibreCast H (L.identity_source i).symm T) =
      nativeFibreCast H (L.identity_target i).symm T
  inverse : ∀ a x, x ∈ A.arrowDomain a → ∀ T : H (A.sourceChart a),
    R.overlap (L.inverse a) (A.arrow a x)
      (nativeFibreCast H (L.inverse_source a).symm (R.overlap a x T)) =
      nativeFibreCast H (L.inverse_target a).symm T
  compose : ∀ a b h x, x ∈ A.arrowDomain a → A.arrow a x ∈ A.arrowDomain b →
    ∀ T : H (A.sourceChart a),
    R.overlap (L.compose a b h) x (nativeFibreCast H (L.compose_source a b h).symm T) =
      nativeFibreCast H (L.compose_target a b h).symm
        (R.overlap b (A.arrow a x) (nativeFibreCast H h (R.overlap a x T)))
  deckArrow : ∀ i g x, x ∈ A.domain i → ∀ T : H i,
    R.overlap (L.deckArrow i g) x (nativeFibreCast H (L.deckArrow_source i g).symm T) =
      nativeFibreCast H (L.deckArrow_target i g).symm (R.deck i g x T)
  deck_zero : ∀ i x, x ∈ A.domain i → ∀ T : H i, R.deck i 0 x T = T
  deck_add : ∀ i g h x, x ∈ A.domain i → ∀ T : H i,
    R.deck i (g+h) x T = R.deck i g (A.deck i h x) (R.deck i h x T)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
