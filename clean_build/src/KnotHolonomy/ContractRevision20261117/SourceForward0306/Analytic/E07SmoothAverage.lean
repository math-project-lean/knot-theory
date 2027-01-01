import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07TensorPolynomial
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

theorem nativeTensorAverage_smooth (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension q (V i)) (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeTensorAverage A V B q R i T) (A.domain i) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  change ContDiffOn ℝ ∞ (fun x => (A.order i : ℝ)⁻¹ • ∑ g : ZMod (A.order i),
    R.toNativeLinearTransport.deck i (-g) (A.deck i g x) (T (A.deck i g x))) (A.domain i)
  have hc : ContDiffOn ℝ ∞ (fun _ : A.Model => (A.order i : ℝ)⁻¹) (A.domain i) := contDiffOn_const
  apply hc.smul
  apply ContDiffOn.sum
  intro g _
  exact (nativeTensorDeckField_smooth A V B q R i (-g) T hT).comp (A.deck_smooth i g)
    (fun x hx => A.deck_mem i g x hx)

theorem nativeTensorAverage_support (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension q (V i)) (K : Set M)
    (hT : ∀ x ∈ A.domain i, A.projection i x ∉ K → T x = 0)
    (x : A.Model) (hx : x ∈ A.domain i) (hK : A.projection i x ∉ K) :
    nativeTensorAverage A V B q R i T x = 0 := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  unfold nativeTensorAverage
  have hh : ∀ g : ZMod (A.order i),
      R.toNativeLinearTransport.deck i (-g) (A.deck i g x) (T (A.deck i g x)) = 0 := by
    intro g
    rw [hT (A.deck i g x) (A.deck_mem i g x hx)
      (by simpa only [A.deck_projection i g x hx] using hK),map_zero]
  simp only [hh,Finset.sum_const_zero,smul_zero]

theorem nativeTensorAverage_idempotent (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension q (V i)) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeTensorAverage A V B q R i (nativeTensorAverage A V B q R i T) x =
      nativeTensorAverage A V B q R i T x :=
  nativeTensorAverage_fixes A V B q R i _
    (fun g y hy => nativeTensorAverage_deck A V B q R i T g y hy) x hx

variable (H : NativeHodgeTwoData A V) (R2 : NativeAlternatingTensorData A V B 2)

theorem nativeGenuineTensorAverage_smooth (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeGenuineTensorAverage A V B H R2 i T) (A.domain i) :=
  nativeSelfDualProjection_smooth A V H i _ (nativeTensorAverage_smooth A V B 2 R2 i T hT)

/-- Canonical outside-domain value required by the actual I01 native core.
Smoothness is asserted on the full open native chart, not across an arbitrary
boundary of its global extension. -/
def nativeGenuineTensorAverageZero (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (x : A.Model) :
    NativeAlternating A.dimension 2 (V i) := by
  classical
  exact if x ∈ A.domain i then nativeGenuineTensorAverage A V B H R2 i T x else 0

theorem nativeGenuineTensorAverageZero_outside (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (x : A.Model) (hx : x ∉ A.domain i) :
    nativeGenuineTensorAverageZero A V B H R2 i T x = 0 := by
  simp only [nativeGenuineTensorAverageZero,if_neg hx]

theorem nativeGenuineTensorAverageZero_smooth (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeGenuineTensorAverageZero A V B H R2 i T) (A.domain i) := by
  apply (nativeGenuineTensorAverage_smooth A V B H R2 i T hT).congr
  intro x hx
  simp only [nativeGenuineTensorAverageZero,if_pos hx]

theorem nativeGenuineTensorAverageZero_support (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (K : Set M)
    (hT : ∀ x ∈ A.domain i, A.projection i x ∉ K → T x = 0)
    (x : A.Model) (hx : x ∈ A.domain i) (hK : A.projection i x ∉ K) :
    nativeGenuineTensorAverageZero A V B H R2 i T x = 0 := by
  simp only [nativeGenuineTensorAverageZero,if_pos hx,nativeGenuineTensorAverage,nativeSelfDualProjection]
  rw [nativeTensorAverage_support A V B 2 R2 i T K hT x hx hK,map_zero,add_zero,smul_zero]

theorem nativeGenuineTensorAverageZero_fixed (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x (nativeGenuineTensorAverageZero A V B H R2 i T x) =
      nativeGenuineTensorAverageZero A V B H R2 i T x := by
  simp only [nativeGenuineTensorAverageZero,if_pos hx]
  exact nativeGenuineTensorAverage_fixed A V B H R2 i T x hx

variable (HL : NativeHodgeTwoLaws A V B R2 H)
include HL

theorem nativeGenuineTensorAverageZero_deck (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    nativeGenuineTensorAverageZero A V B H R2 i T (A.deck i g x) =
      R2.toNativeLinearTransport.deck i g x (nativeGenuineTensorAverageZero A V B H R2 i T x) := by
  simp only [nativeGenuineTensorAverageZero,if_pos hx,if_pos (A.deck_mem i g x hx)]
  exact nativeGenuineTensorAverage_deck A V B H R2 HL i T g x hx

#print axioms nativeTensorAverage_smooth
#print axioms nativeGenuineTensorAverageZero_smooth
#print axioms nativeGenuineTensorAverageZero_deck
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
