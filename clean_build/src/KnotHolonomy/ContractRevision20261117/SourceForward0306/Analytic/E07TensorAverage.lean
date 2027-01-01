import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorDeck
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
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ) (R : NativeAlternatingTensorData A V B q)

/-- Literal E06 ae readback for the production native-colour decoder.
No assertion that the subsequent nonlinear deck average is an L2 isometry. -/
theorem nativeColourSmoothed_readback (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : NativeEuclideanL2.ChartL2 A.dimension 3) :
    (fun x => Geometry.GG37.nativeColour A V B i (nativeColourSmoothed A V B i ε hε u x)) =ᵐ[volume]
      (NativeEuclideanL2.l2Mollify A.dimension 3 ε hε u : A.Model → NativeE 3) := by
  filter_upwards [NativeEuclideanL2.l2Mollify_ae_smoothTest A.dimension 3 ε hε u] with x hx
  change Geometry.GG37.nativeColour A V B i
    ((Geometry.GG37.nativeColour A V B i).symm (NativeMollifiers.smoothTest A.dimension 3 ε hε u x)) = _
  rw [(Geometry.GG37.nativeColour A V B i).apply_symm_apply]
  exact hx.symm

theorem nativeDeck_neg_apply (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) : A.deck i (-g) (A.deck i g x) = x := by
  rw [← A.deck_add i (-g) g x hx,neg_add_cancel,A.deck_zero i x hx]

/-- Actual all-slot pullback average. The inverse deck transport is based
at the transported point; omitting this basepoint would be incorrect. -/
def nativeTensorAverage (i : A.Chart) (T : A.Model → NativeAlternating A.dimension q (V i))
    (x : A.Model) : NativeAlternating A.dimension q (V i) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  exact (A.order i : ℝ)⁻¹ • ∑ g : ZMod (A.order i),
    R.toNativeLinearTransport.deck i (-g) (A.deck i g x) (T (A.deck i g x))

theorem nativeTensorAverage_deck (i : A.Chart) (T : A.Model → NativeAlternating A.dimension q (V i))
    (h : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeTensorAverage A V B q R i T (A.deck i h x) =
      R.toNativeLinearTransport.deck i h x (nativeTensorAverage A V B q R i T x) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  have hs : (∑ g : ZMod (A.order i),
      R.toNativeLinearTransport.deck i (-g) (A.deck i g (A.deck i h x)) (T (A.deck i g (A.deck i h x)))) =
      ∑ k : ZMod (A.order i), R.toNativeLinearTransport.deck i h x
        (R.toNativeLinearTransport.deck i (-k) (A.deck i k x) (T (A.deck i k x))) := by
    apply Fintype.sum_equiv (Equiv.addRight h)
    intro g
    change R.toNativeLinearTransport.deck i (-g) (A.deck i g (A.deck i h x)) (T (A.deck i g (A.deck i h x))) =
      R.toNativeLinearTransport.deck i h x
        (R.toNativeLinearTransport.deck i (-(g+h)) (A.deck i (g+h) x) (T (A.deck i (g+h) x)))
    rw [← A.deck_add i g h x hx]
    have hh := nativeAlternatingDeck_add A V B q R i h (-(g+h)) (A.deck i (g+h) x)
      (A.deck_mem i (g+h) x hx) (T (A.deck i (g+h) x))
    have he : h + -(g+h) = -g := by abel
    rw [he,nativeDeck_neg_apply A i (g+h) x hx] at hh
    exact hh
  change (A.order i : ℝ)⁻¹ • _ = R.toNativeLinearTransport.deck i h x ((A.order i : ℝ)⁻¹ • _)
  rw [hs]
  simp only [map_smul,map_sum]

theorem nativeTensorAverage_fixes (i : A.Chart) (T : A.Model → NativeAlternating A.dimension q (V i))
    (hT : ∀ g x, x ∈ A.domain i → T (A.deck i g x) = R.toNativeLinearTransport.deck i g x (T x))
    (x : A.Model) (hx : x ∈ A.domain i) : nativeTensorAverage A V B q R i T x = T x := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  have hh : ∀ g : ZMod (A.order i),
      R.toNativeLinearTransport.deck i (-g) (A.deck i g x) (T (A.deck i g x)) = T x := by
    intro g
    rw [hT g x hx,← nativeAlternatingDeck_add A V B q R i (-g) g x hx,
      neg_add_cancel,nativeAlternatingDeck_zero A V B q R i x hx]
  have hn : (A.order i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (A.order_pos i))
  unfold nativeTensorAverage
  simp only [hh,Finset.sum_const,Finset.card_univ,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hn,one_smul]

variable (H : NativeHodgeTwoData A V) (R2 : NativeAlternatingTensorData A V B 2)

def nativeGenuineTensorAverage (i : A.Chart) (T : A.Model → NativeAlternating A.dimension 2 (V i))
    (x : A.Model) : NativeAlternating A.dimension 2 (V i) :=
  nativeSelfDualProjection A V H i x (nativeTensorAverage A V B 2 R2 i T x)

theorem nativeGenuineTensorAverage_fixed (i : A.Chart) (T : A.Model → NativeAlternating A.dimension 2 (V i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x (nativeGenuineTensorAverage A V B H R2 i T x) = nativeGenuineTensorAverage A V B H R2 i T x :=
  nativeSelfDualProjection_fixed A V H i x hx _

variable (HL : NativeHodgeTwoLaws A V B R2 H)
include HL

theorem nativeGenuineTensorAverage_deck (i : A.Chart) (T : A.Model → NativeAlternating A.dimension 2 (V i))
    (g : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeGenuineTensorAverage A V B H R2 i T (A.deck i g x) =
      R2.toNativeLinearTransport.deck i g x (nativeGenuineTensorAverage A V B H R2 i T x) := by
  unfold nativeGenuineTensorAverage
  rw [nativeTensorAverage_deck A V B 2 R2 i T g x hx]
  exact nativeSelfDualProjection_deck A V B H R2 HL i g x hx _

#print axioms nativeTensorAverage_deck
#print axioms nativeTensorAverage_fixes
#print axioms nativeGenuineTensorAverage_deck
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
