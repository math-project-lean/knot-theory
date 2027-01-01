import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Zero-count shared schema spine. SOURCE ONLY / UNBUILT.
The carrier M is an explicit parameter, not a newly defined quotient or a
coarse-axis vector bundle. Geometry constructors must instantiate M with the
literal original carrier and construct the fields below. No domain, density,
Fredholm, elliptic estimate, harmonic representative or core-existence theorem
is an input field. This file does not construct the geometry outputs.
-/
open scoped ContDiff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u v
abbrev NativeE (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev NativeE4 := NativeE 4

/-- Full uniformizers and actual overlap arrows, before metric or colour. -/
structure NativeAtlasData (M : Type u) [TopologicalSpace M] where
  dimension : ℕ
  Chart : Type u
  domain : Chart → Set (NativeE dimension)
  domain_open : ∀ i, IsOpen (domain i)
  projection : Chart → NativeE dimension → M
  projection_continuous : ∀ i, ContinuousOn (projection i) (domain i)
  projection_open : ∀ i (U : Set (NativeE dimension)), IsOpen U → U ⊆ domain i →
    IsOpen (projection i '' U)
  covers : ∀ p : M, ∃ i x, x ∈ domain i ∧ projection i x = p
  order : Chart → ℕ
  order_pos : ∀ i, 0 < order i
  deck : (i : Chart) → ZMod (order i) → NativeE dimension → NativeE dimension
  deck_mem : ∀ i g x, x ∈ domain i → deck i g x ∈ domain i
  deck_zero : ∀ i x, x ∈ domain i → deck i 0 x = x
  deck_add : ∀ i g h x, x ∈ domain i →
    deck i (g + h) x = deck i g (deck i h x)
  deck_projection : ∀ i g x, x ∈ domain i →
    projection i (deck i g x) = projection i x
  projection_fibres : ∀ i x y, x ∈ domain i → y ∈ domain i →
    (projection i x = projection i y ↔ ∃ g, deck i g x = y)
  deck_smooth : ∀ i g, ContDiffOn ℝ ∞ (deck i g) (domain i)
  deckDerivative : (i : Chart) → ZMod (order i) → NativeE dimension →
    NativeE dimension ≃L[ℝ] NativeE dimension
  deckDerivative_eq : ∀ i g x, x ∈ domain i →
    (deckDerivative i g x).toContinuousLinearMap =
      fderivWithin ℝ (deck i g) (domain i) x
  Arrow : Type u
  sourceChart : Arrow → Chart
  targetChart : Arrow → Chart
  arrowDomain : Arrow → Set (NativeE dimension)
  arrowDomain_open : ∀ a, IsOpen (arrowDomain a)
  arrowDomain_subset : ∀ a, arrowDomain a ⊆ domain (sourceChart a)
  arrow : Arrow → NativeE dimension → NativeE dimension
  arrow_mem : ∀ a x, x ∈ arrowDomain a →
    arrow a x ∈ domain (targetChart a)
  arrow_projection : ∀ a x, x ∈ arrowDomain a →
    projection (targetChart a) (arrow a x) = projection (sourceChart a) x
  arrow_smooth : ∀ a, ContDiffOn ℝ ∞ (arrow a) (arrowDomain a)
  derivative : Arrow → NativeE dimension → NativeE dimension ≃L[ℝ] NativeE dimension
  derivative_eq : ∀ a x, x ∈ arrowDomain a →
    (derivative a x).toContinuousLinearMap =
      fderivWithin ℝ (arrow a) (arrowDomain a) x

abbrev NativeAtlasData.Model {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) := NativeE A.dimension

/-- The actual groupoid laws are a separate zero-count schema so that
GG07 constructs them; they are not analytic theorems assumed by I01. -/
structure NativeAtlasLaws {M : Type u} [TopologicalSpace M]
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
  arrow_orientation : ∀ a x, x ∈ A.arrowDomain a →
    0 < LinearMap.det (A.derivative a x).toLinearEquiv.toLinearMap
  deck_orientation : ∀ i g x, x ∈ A.domain i →
    0 < LinearMap.det (A.deckDerivative i g x).toLinearEquiv.toLinearMap

/-- Metric values on the same full uniformizers. Piece readback is a
geometry constructor conclusion, not an alternative metric choice here. -/
structure NativeMetricData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) where
  tensor : A.Chart → A.Model → A.Model →L[ℝ] A.Model →L[ℝ] ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (tensor i) (A.domain i)
  symmetric : ∀ i x, x ∈ A.domain i → ∀ v w,
    tensor i x v w = tensor i x w v
  positive : ∀ i x, x ∈ A.domain i → ∀ v, v ≠ 0 → 0 < tensor i x v v
  deck_covariant : ∀ i g x, x ∈ A.domain i → ∀ v w,
    tensor i (A.deck i g x) (A.deckDerivative i g x v)
      (A.deckDerivative i g x w) = tensor i x v w
  arrow_covariant : ∀ a x, x ∈ A.arrowDomain a → ∀ v w,
    tensor (A.targetChart a) (A.arrow a x) (A.derivative a x v)
      (A.derivative a x w) = tensor (A.sourceChart a) x v w

/-- Chart-indexed ACTUAL coefficient spaces. The family V is a parameter;
no coarse-axis rank-three fibre is manufactured. These are local metric-Lie
values and transitions, not a global section/core or analytic assumption. -/
structure NativeAdjointData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] where
  finiteDimensional : ∀ i, FiniteDimensional ℝ (V i)
  dimension : ∀ i, Module.finrank ℝ (V i) = 3
  bracket : ∀ i, V i →L[ℝ] V i →L[ℝ] V i
  bracket_skew : ∀ i v w, bracket i v w = -bracket i w v
  bracket_jacobi : ∀ i v w z, bracket i v (bracket i w z) +
    bracket i w (bracket i z v) + bracket i z (bracket i v w) = 0
  deck : ∀ i, ZMod (A.order i) → V i ≃L[ℝ] V i
  deck_zero : ∀ i v, deck i 0 v = v
  deck_add : ∀ i g h v, deck i (g+h) v = deck i g (deck i h v)
  deck_inner : ∀ i g v w, inner ℝ (deck i g v) (deck i g w) = inner ℝ v w
  deck_bracket : ∀ i g v w,
    deck i g (bracket i v w) = bracket i (deck i g v) (deck i g w)
  orientationForm : ∀ i, ContinuousAlternatingMap ℝ (V i) ℝ (Fin 3)
  orientation_nonzero : ∀ i, orientationForm i ≠ 0
  deck_orientation : ∀ i g v,
    orientationForm i (fun j => deck i g (v j)) = orientationForm i v
  transition : ∀ a, A.Model → V (A.sourceChart a) ≃L[ℝ] V (A.targetChart a)
  transition_smooth : ∀ a, ContDiffOn ℝ ∞
    (fun x => (transition a x).toContinuousLinearMap) (A.arrowDomain a)
  transition_inner : ∀ a x, x ∈ A.arrowDomain a → ∀ v w,
    inner ℝ (transition a x v) (transition a x w) = inner ℝ v w
  transition_bracket : ∀ a x, x ∈ A.arrowDomain a → ∀ v w,
    transition a x (bracket (A.sourceChart a) v w) =
      bracket (A.targetChart a) (transition a x v) (transition a x w)

/-- Index equality transport is only a cast, not a geometric fibre map. -/
def nativeFibreCast {I : Type u} (V : I → Type v) {i j : I}
    (h : i = j) : V i → V j := fun v => h ▸ v

/-- Exact fibre identity/inverse/triple/deck equations for GG28 to construct.
No global ordinary vector bundle on an isotropy axis is asserted. -/
structure NativeAdjointLaws {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (V : A.Chart → Type v)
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
  orientation : ∀ a x, x ∈ A.arrowDomain a → ∀ v : Fin 3 → V (A.sourceChart a),
    B.orientationForm (A.targetChart a) (fun j => B.transition a x (v j)) =
      B.orientationForm (A.sourceChart a) v

/-- Linear fibre transports of the concrete tensor types below. The
calibration equations in NativeOrdered/AlternatingTensorData fix their actual
all-slot values, so these maps cannot be chosen as an arbitrary surrogate. -/
structure NativeLinearTransport {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (F : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] where
  deck : ∀ i, ZMod (A.order i) → A.Model → F i →L[ℝ] F i
  overlap : ∀ a, A.Model → F (A.sourceChart a) →L[ℝ] F (A.targetChart a)

abbrev NativeOrdered (d q : ℕ) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin q => NativeE d) V

abbrev NativeAlternating (d q : ℕ) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContinuousAlternatingMap ℝ (NativeE d) V (Fin q)

structure NativeOrderedTensorData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (q : ℕ)
    extends NativeLinearTransport A (fun i => NativeOrdered A.dimension q (V i)) where
  deck_apply : ∀ i g x, x ∈ A.domain i → ∀ T v,
    toNativeLinearTransport.deck i g x T v =
      B.deck i g (T (fun j => (A.deckDerivative i g x).symm (v j)))
  overlap_apply : ∀ a x, x ∈ A.arrowDomain a → ∀ T v,
    toNativeLinearTransport.overlap a x T v =
      B.transition a x (T (fun j => (A.derivative a x).symm (v j)))

structure NativeAlternatingTensorData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (q : ℕ)
    extends NativeLinearTransport A (fun i => NativeAlternating A.dimension q (V i)) where
  deck_apply : ∀ i g x, x ∈ A.domain i → ∀ T v,
    toNativeLinearTransport.deck i g x T v =
      B.deck i g (T (fun j => (A.deckDerivative i g x).symm (v j)))
  overlap_apply : ∀ a x, x ∈ A.arrowDomain a → ∀ T v,
    toNativeLinearTransport.overlap a x T v =
      B.transition a x (T (fun j => (A.derivative a x).symm (v j)))

/-- Only the actual pointwise degree-two star; no kernel/domain output. -/
structure NativeHodgeTwoData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] where
  star : ∀ i, A.Model → NativeAlternating A.dimension 2 (V i) →L[ℝ] NativeAlternating A.dimension 2 (V i)
  smooth : ∀ i, ContDiffOn ℝ ∞ (star i) (A.domain i)
  involution : ∀ i x, x ∈ A.domain i → ∀ T, star i x (star i x T) = T

/-- Geometry GG35 constructs pointwise naturality of the SAME star. -/
structure NativeHodgeTwoLaws {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) where
  deck : ∀ i g x, x ∈ A.domain i → ∀ T,
    H.star i (A.deck i g x) (R.toNativeLinearTransport.deck i g x T) =
      R.toNativeLinearTransport.deck i g x (H.star i x T)
  overlap : ∀ a x, x ∈ A.arrowDomain a → ∀ T,
    H.star (A.targetChart a) (A.arrow a x) (R.toNativeLinearTransport.overlap a x T) =
      R.toNativeLinearTransport.overlap a x (H.star (A.sourceChart a) x T)

/-- An ACTUAL ordinary regular coordinate patch, not an axis chart. Its
construction/readback belongs to geometry; no test section is a field. -/
structure NativeRegularCoordinateData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) where
  base : Set M
  base_open : IsOpen base
  model : Set A.Model
  model_open : IsOpen model
  toBase : A.Model → M
  fromBase : M → A.Model
  toBase_mem : ∀ x, x ∈ model → toBase x ∈ base
  fromBase_mem : ∀ p, p ∈ base → fromBase p ∈ model
  left_inv : ∀ x, x ∈ model → fromBase (toBase x) = x
  right_inv : ∀ p, p ∈ base → toBase (fromBase p) = p
  toBase_continuous : ContinuousOn toBase model
  fromBase_continuous : ContinuousOn fromBase base
  liftedDomain : A.Chart → Set A.Model
  liftedDomain_eq : ∀ i, liftedDomain i = {x | x ∈ A.domain i ∧ A.projection i x ∈ base}
  liftedDomain_open : ∀ i, IsOpen (liftedDomain i)
  liftedCoordinate_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun x => fromBase (A.projection i x)) (liftedDomain i)

/-- Actual ordinary regular fibre frame readback on EVERY full chart above
one regular patch. Its pointwise inverse is a genuine fibre isomorphism;
compact smooth test sections are NOT supplied as a desired field. -/
structure NativeRegularFrameData {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (P : NativeRegularCoordinateData A)
    (F : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  frame : ∀ i, A.Model → W ≃L[ℝ] F i
  smooth : ∀ i, ContDiffOn ℝ ∞
    (fun x => (frame i x).toContinuousLinearMap) (P.liftedDomain i)
  deck : ∀ i g x, x ∈ P.liftedDomain i → ∀ w,
    frame i (A.deck i g x) w = R.deck i g x (frame i x w)
  overlap : ∀ a x, x ∈ A.arrowDomain a →
    A.projection (A.sourceChart a) x ∈ P.base → ∀ w,
    frame (A.targetChart a) (A.arrow a x) w =
      R.overlap a x (frame (A.sourceChart a) x w)

end KnotHolonomy.ContractRevision20261117.SourceForward0306
