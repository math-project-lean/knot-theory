import GreenComparison
import ShortTimeIndex

/-! Four-dimensional scaling. Bounds are local in the time parameter.
A residual of Hilbert–Schmidt norm O(t) gives O(t √t) for the commutator,
and O(√t) after taking the trace against a kernel of size O(1/t). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open Set

variable {I : Type*} {l : Filter I} {t : I → ℝ} {T M : ℝ}

structure Bounds (A : Approximation H) (e : HilbertBasis ι ℝ H) (T M : ℝ) : Prop where
  nonneg : 0 ≤ M
  symmetric : A.SymmetricSquare
  norm : ∀ s ∈ Ioc 0 T, ‖A.U s‖ ≤ M
  size : ∀ s ∈ Ioc 0 T, HSBound e (A.U s) (M/s)
  residual : ∀ s ∈ Ioc 0 T, HSBound e (A.R s) (M*s)

structure CrossBounds {A : Approximation H} {B : Approximation K} (P : GreenPair A B)
    (e : HilbertBasis ι ℝ H) (T M : ℝ) : Prop where
  source : ∀ s ∈ Ioc 0 T, ‖P.X s‖ ≤ M / Real.sqrt s
  target : ∀ s ∈ Ioc 0 T, ‖P.Y s‖ ≤ M / Real.sqrt s
  finite : ∀ s ∈ Ioc 0 T, ∃ r, HSBound e (P.X s) r

theorem square_convergence (U : I → H →L[ℝ] H)
    (ho : ∀ i, ‖U i‖ ≤ M)
    (h : ∀ x, Tendsto (fun i => U i x) l (𝓝 x)) (x : H) :
    Tendsto (fun i => U i (U i x)) l (𝓝 x) := by
  have hd : Tendsto (fun i => U i (U i x - x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 := ((h x).sub_const x).norm.const_mul M
    rw [sub_self,norm_zero,mul_zero] at h0
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      ((U i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ho i) (norm_nonneg _))) h0
  simpa only [map_sub,sub_add_cancel,zero_add] using hd.add (h x)

namespace Bounds
variable {A : Approximation H} {e : HilbertBasis ι ℝ H} (hA : Bounds A e T M)
include hA

theorem strong (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) (x : H) :
    Tendsto (fun i => A.U (t i) x) l (𝓝 x) := by
  have h0 : Tendsto t l (𝓝[Ici 0] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall fun i => (ht i).1.le⟩
  have hu := (A.continuous x 0 self_mem_Ici).tendsto.comp h0
  rwa [A.initial] at hu

theorem square (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) (x : H) :
    Tendsto (fun i => A.U (t i) (A.U (t i) x)) l (𝓝 x) :=
  square_convergence (fun i => A.U (t i)) (fun i => hA.norm _ (ht i))
    (hA.strong ht hlim) x

theorem skew {s : ℝ} (hs : s ∈ Ioc 0 T) :
    HSBound e (A.U s - adjoint (A.U s)) (2*(M*M*s)*s) :=
  A.transpose_bound e hA.symmetric hs.1 hA.nonneg hA.nonneg
    (fun u hu => hA.residual u ⟨hu.1, hu.2.trans hs.2⟩)
    (fun u hu => hA.norm u ⟨hu.1, hu.2.trans hs.2⟩)

end Bounds

namespace GreenPair
variable {A : Approximation H} {B : Approximation K} (P : GreenPair A B)

theorem small_cross (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    (hA : Bounds A e T M) (hB : Bounds B f T M) (hP : CrossBounds P e T M)
    {s : ℝ} (hs : s ∈ Ioc 0 T) :
    HSBound e (P.X s - adjoint (P.Y s)) (4 * (M*M*s) * Real.sqrt s) :=
  P.comparison e f hs.1 hA.nonneg hA.nonneg
    (fun u hu => hA.residual u ⟨hu.1,hu.2.trans hs.2⟩)
    (fun u hu => hB.residual u ⟨hu.1,hu.2.trans hs.2⟩)
    (fun u hu => hP.source u ⟨hu.1,hu.2.trans hs.2⟩)
    (fun u hu => hP.target u ⟨hu.1,hu.2.trans hs.2⟩)

end GreenPair

theorem rate_limit (M : ℝ) (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (4 * (M*M*t i) * Real.sqrt (t i)) * (M/t i + M/t i)) l (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).const_mul (8*M^3)
  rw [Real.sqrt_zero,mul_zero] at h
  refine h.congr' (Eventually.of_forall (fun i => ?_))
  have hp := (ht i).1
  simp only [Function.comp_apply]
  field_simp
  <;> ring

#print axioms Bounds.square
#print axioms Bounds.skew
#print axioms GreenPair.small_cross
#print axioms rate_limit
end Knot036.ShortIndex
end
