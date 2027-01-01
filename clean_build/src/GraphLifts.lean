import HeatFredholm

/-! Two families of graph lifts and ordinary integration by parts
supply all Green comparisons and the faithfulness of the closed graph. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {T M t : ℝ}

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

structure GraphLifts (J : W →L[ℝ] H) (D : W →L[ℝ] K)
    (A : Approximation H) (B : Approximation K) where
  a : ℝ → H →L[ℝ] W
  b : ℝ → K →L[ℝ] W
  source : ∀ s : ℝ, 0 < s → ∀ x, J (a s x) = A.U s x
  target : ∀ s : ℝ, 0 < s → ∀ y, D (b s y) = B.L s y
  first : ∀ s : ℝ, 0 < s → ∀ x w, ⟪A.L s x,J w⟫_ℝ = ⟪D (a s x), D w⟫_ℝ
  second : ∀ s : ℝ, 0 < s → ∀ w y, ⟪D w, B.U s y⟫_ℝ = ⟪J w, J (b s y)⟫_ℝ
  ca : ∀ s : ℝ, 0 < s → ∀ x, ContinuousAt (fun t => D (a t x)) s
  cb : ∀ s : ℝ, 0 < s → ∀ y, ContinuousAt (fun t => J (b t y)) s

namespace GraphLifts
variable {J : W →L[ℝ] H} {D : W →L[ℝ] K}
  {A : Approximation H} {B : Approximation K} (G : GraphLifts J D A B)
include G

def pair : GreenPair A B where
  X t := D.comp (G.a t)
  Y t := J.comp (G.b t)
  continuous_X := G.ca
  continuous_Y := G.cb
  green s hs r hr x y := by
    simp only [comp_apply, ← G.source s hs, G.second r hr]
  second s hs r hr x y := by
    simp only [comp_apply, G.first s hs, G.target r hr]

theorem symmetricA : A.SymmetricSquare := by
  intro s hs r hr x y
  rw [← G.source r hr,← G.source s hs,G.first s hs,real_inner_comm (A.L r y),G.first r hr,
    real_inner_comm (D (G.a r y))]

theorem symmetricB : B.SymmetricSquare := by
  intro s hs r hr x y
  rw [← G.target r hr,← G.target s hs,G.second r hr,real_inner_comm (D (G.b r y)),
    G.second s hs,real_inner_comm (J (G.b r y))]

theorem injective (hg : ∀ w, ‖w‖ ≤ ‖J w‖ + ‖D w‖) : Function.Injective J := by
  apply (injective_iff_map_eq_zero J).2
  intro w hw
  have hc : ContinuousWithinAt (fun t => ⟪D w,B.U t (D w)⟫_ℝ) (Ici 0) 0 :=
    continuousWithinAt_const.inner (B.continuous (D w) 0 self_mem_Ici)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪D w,B.U t (D w)⟫_ℝ = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [G.second t ht,hw,inner_zero_left]
  have hd : D w = 0 := by
    have hz := tendsto_nhds_unique (hc.mono Ioi_subset_Ici_self).tendsto
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
    rwa [B.initial,inner_self_eq_zero] at hz
  have h := hg w
  rw [hw,hd,norm_zero,norm_zero,add_zero] at h
  exact norm_le_zero_iff.mp h

theorem fredholm {e : HilbertBasis ι ℝ H} {f : HilbertBasis κ ℝ K}
    (hg : ∀ w, ‖w‖ ≤ ‖J w‖ + ‖D w‖) (hT : 0 < T)
    (ha : Bounds A e T M) (hb : Bounds B f T M) (hp : CrossBounds G.pair e T M) :
    D.IsFredholm :=
  heat_fredholm J D hg G.pair ha hb hp hT (fun s hs => G.first s hs.1)
    (fun s hs y => ⟨G.b s y,G.target s hs.1 y⟩)

#print axioms pair
#print axioms symmetricA
#print axioms symmetricB
#print axioms injective
#print axioms fredholm
end GraphLifts
end Knot036.ShortIndex
end
