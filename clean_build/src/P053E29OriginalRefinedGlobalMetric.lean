import P053E29OriginalRefinedDeckOrientation
import P037OrientedMetricRefinement
/-! Finite global deck covariance survives the existing P037 orientation
refinement in all true tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RefinedGlobalMetric
open P037NativeAtlas P037OriginalFlat P037OrientedCharts P037OrientedMetric
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} [NeZero m] {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (σ : ∀i,(C i).source → ℝ) (hσ : ∀i,IsLocallyConstant (σ i))
  (cover : ∀p,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
  (base : ZMod n → Diffeomorph I I M M ∞)
  (hcov : ∀k i j z,z∈(globalDeckChange I C base k i j).source → ∀v w,
    g.tensor j (globalDeckChange I C base k i j z)
      (fderiv ℝ (globalDeckChange I C base k i j) z v)
      (fderiv ℝ (globalDeckChange I C base k i j) z w)=g.tensor i z v w)
local notation "C'" => refinedChart I C σ hσ

theorem tangent (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) (v : NativeE m) :
    (signEquiv (m:=m) b.2).symm (fderiv ℝ (globalDeckChange I C' base k a b) z v)=
      fderiv ℝ (globalDeckChange I C base k a.1 b.1)
        ((signEquiv (m:=m) a.2).symm z) ((signEquiv (m:=m) a.2).symm v) := by
  rw [P043RotationRefinedDeckOrientation.derivative I C σ hσ base k a b z hz]
  exact (signEquiv (m:=m) b.2).symm_apply_apply _

include hcov in
theorem covariance (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) (v w : NativeE m) :
    refinedTensor I C cover g b (globalDeckChange I C' base k a b z)
      (fderiv ℝ (globalDeckChange I C' base k a b) z v)
      (fderiv ℝ (globalDeckChange I C' base k a b) z w)=
      refinedTensor I C cover g a z v w := by
  have h := hcov k a.1 b.1 ((signEquiv (m:=m) a.2).symm z)
    (P043RotationRefinedDeckOrientation.raw_source I C σ hσ base k a b z hz)
    ((signEquiv (m:=m) a.2).symm v) ((signEquiv (m:=m) a.2).symm w)
  have hv : globalDeckChange I C' base k a b z=
      signEquiv (m:=m) b.2
        (globalDeckChange I C base k a.1 b.1 ((signEquiv (m:=m) a.2).symm z)) := rfl
  rw [refinedTensor_all_slots,refinedTensor_all_slots,hv,
    ContinuousLinearEquiv.symm_apply_apply,
    tangent I C σ hσ base k a b z hz v,tangent I C σ hσ base k a b z hz w]
  exact h

#print axioms covariance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RefinedGlobalMetric
