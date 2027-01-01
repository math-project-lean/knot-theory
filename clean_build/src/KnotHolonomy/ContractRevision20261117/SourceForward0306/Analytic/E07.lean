import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06SmoothJets
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2 NativeMollifiers
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/-- Actual chart-colour Reynolds average, using the supplied native cyclic
deck maps and the actual metric-Lie colour action. This is chart-local:
independent chart averages are not asserted to glue across all arrows. -/
def nativeColourAverage (i : A.Chart) (f : A.Model → V i) (x : A.Model) : V i := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  exact (A.order i : ℝ)⁻¹ • ∑ g : ZMod (A.order i), B.deck i (-g) (f (A.deck i g x))

theorem nativeColourAverage_deck (i : A.Chart) (f : A.Model → V i)
    (h : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeColourAverage A V B i f (A.deck i h x) =
      B.deck i h (nativeColourAverage A V B i f x) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  have hs : (∑ g : ZMod (A.order i), B.deck i (-g) (f (A.deck i g (A.deck i h x)))) =
      ∑ k : ZMod (A.order i), B.deck i h (B.deck i (-k) (f (A.deck i k x))) := by
    apply Fintype.sum_equiv (Equiv.addRight h)
    intro g
    change B.deck i (-g) (f (A.deck i g (A.deck i h x))) =
      B.deck i h (B.deck i (-(g+h)) (f (A.deck i (g+h) x)))
    rw [← A.deck_add i g h x hx]
    have he : h + -(g+h) = -g := by abel
    rw [← B.deck_add,he]
  change (A.order i : ℝ)⁻¹ • _ = B.deck i h ((A.order i : ℝ)⁻¹ • _)
  rw [hs]
  simp only [map_smul,map_sum]

theorem nativeColourAverage_smooth (i : A.Chart) (f : A.Model → V i)
    (hf : ContDiffOn ℝ ∞ f (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeColourAverage A V B i f) (A.domain i) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  change ContDiffOn ℝ ∞ (fun x => (A.order i : ℝ)⁻¹ •
    ∑ g : ZMod (A.order i), B.deck i (-g) (f (A.deck i g x))) (A.domain i)
  apply contDiffOn_const.smul
  apply ContDiffOn.sum
  intro g _
  exact (B.deck i (-g)).contDiff.comp_contDiffOn
    (hf.comp (A.deck_smooth i g) (fun x hx => A.deck_mem i g x hx))

theorem nativeColourAverage_support (i : A.Chart) (f : A.Model → V i) (K : Set M)
    (hf : ∀ x ∈ A.domain i, A.projection i x ∉ K → f x = 0)
    (x : A.Model) (hx : x ∈ A.domain i) (hK : A.projection i x ∉ K) :
    nativeColourAverage A V B i f x = 0 := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  unfold nativeColourAverage
  have hh : ∀ g : ZMod (A.order i), B.deck i (-g) (f (A.deck i g x)) = 0 := by
    intro g
    rw [hf (A.deck i g x) (A.deck_mem i g x hx)
      (by simpa only [A.deck_projection i g x hx] using hK),map_zero]
  simp only [hh,Finset.sum_const_zero,smul_zero]

/-- The E06 convolution is decoded through the actual constructed native
rank-three colour isometry, not an arbitrary replacement fibre. The original
E03 producer of u from native completed sections remains a separate boundary. -/
def nativeColourSmoothed (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 A.dimension 3) (x : A.Model) : V i :=
  (Geometry.GG37.nativeColour A V B i).symm (smoothTest A.dimension 3 ε hε u x)

theorem nativeColourSmoothed_smooth (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 A.dimension 3) : ContDiff ℝ ∞ (nativeColourSmoothed A V B i ε hε u) :=
  (Geometry.GG37.nativeColour A V B i).symm.toContinuousLinearEquiv.contDiff.comp
    (smoothTest_contDiff A.dimension 3 ε hε u ((Lp.memLp u).locallyIntegrable (by norm_num)))

def nativeColourSmoothedAverage (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 A.dimension 3) : A.Model → V i :=
  nativeColourAverage A V B i (nativeColourSmoothed A V B i ε hε u)

theorem nativeColourSmoothedAverage_deck (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 A.dimension 3) (g : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeColourSmoothedAverage A V B i ε hε u (A.deck i g x) =
      B.deck i g (nativeColourSmoothedAverage A V B i ε hε u x) :=
  nativeColourAverage_deck A V B i _ g x hx

variable (H : NativeHodgeTwoData A V)

def nativeSelfDualProjection (i : A.Chart) (x : A.Model)
    (T : NativeAlternating A.dimension 2 (V i)) : NativeAlternating A.dimension 2 (V i) :=
  (1/2 : ℝ) • (T + H.star i x T)

theorem nativeSelfDualProjection_fixed (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeAlternating A.dimension 2 (V i)) :
    H.star i x (nativeSelfDualProjection A V H i x T) = nativeSelfDualProjection A V H i x T := by
  unfold nativeSelfDualProjection
  rw [map_smul,map_add,H.involution i x hx]
  rw [add_comm (H.star i x T) T]

theorem nativeSelfDualProjection_smooth (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i)) (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => nativeSelfDualProjection A V H i x (T x)) (A.domain i) := by
  unfold nativeSelfDualProjection
  have hc : ContDiffOn ℝ ∞ (fun _ : A.Model => (1/2 : ℝ)) (A.domain i) := contDiffOn_const
  exact hc.smul (hT.add ((H.smooth i).clm_apply hT))

variable (R : NativeAlternatingTensorData A V B 2) (HL : NativeHodgeTwoLaws A V B R H)
include HL

theorem nativeSelfDualProjection_deck (i : A.Chart) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) (T : NativeAlternating A.dimension 2 (V i)) :
    nativeSelfDualProjection A V H i (A.deck i g x) (R.toNativeLinearTransport.deck i g x T) =
      R.toNativeLinearTransport.deck i g x (nativeSelfDualProjection A V H i x T) := by
  unfold nativeSelfDualProjection
  rw [HL.deck i g x hx,map_smul,map_add]

theorem nativeSelfDualProjection_overlap (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension 2 (V (A.sourceChart a))) :
    nativeSelfDualProjection A V H (A.targetChart a) (A.arrow a x)
      (R.toNativeLinearTransport.overlap a x T) =
      R.toNativeLinearTransport.overlap a x (nativeSelfDualProjection A V H (A.sourceChart a) x T) := by
  unfold nativeSelfDualProjection
  rw [HL.overlap a x hx,map_smul,map_add]

#print axioms nativeColourAverage_deck
#print axioms nativeColourSmoothedAverage_deck
#print axioms nativeSelfDualProjection_overlap
end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
