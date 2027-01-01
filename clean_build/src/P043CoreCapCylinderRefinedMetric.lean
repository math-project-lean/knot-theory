import P037RefinedHodgeReadout
import P037OrientedGeometry

/-! The literal fixed sign reflections preserve an actual calibrated
isometry between two native chart covers. Both tangent slots and the
orientation determinant are read through the original coordinate map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinedMetric
open P037NativeAtlas P037OrientedCharts P037OrientedMetric
universe u v w r w' r'
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {ι κ : Type u}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
  (σ : ∀i,(C i).source→ℝ) (τ : ∀j,(D j).source→ℝ)
  (hσ : ∀i,IsLocallyConstant (σ i)) (hτ : ∀j,IsLocallyConstant (τ j))
  (F : PartialDiffeomorph I J M N ∞)

def transition (i : ι) (j : κ) :
    PartialDiffeomorph 𝓘(ℝ,NativeE 4) 𝓘(ℝ,NativeE 4) (NativeE 4) (NativeE 4) ∞ :=
  (C i).symm.trans (F.trans (D j))

local notation "C'" => refinedChart I C σ hσ
local notation "D'" => refinedChart J D τ hτ
local notation "R" => transition I J C D F
local notation "R'" => transition I J C' D' F

theorem raw_source (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source) :
    (signEquiv (m:=4) a.2).symm z∈(R a.1 b.1).source := by
  refine ⟨refined_target_raw I C σ hσ a z hz.1,hz.2.1,?_⟩
  have h := hz.2.2
  change F ((C' a).symm z)∈(D' b).source at h
  rw [refinedChart_source] at h
  exact signSource_subset J D τ b.1 b.2 h

theorem value (a : ι×Bool) (b : κ×Bool) (z : NativeE 4) :
    R' a b z=signEquiv (m:=4) b.2 (R a.1 b.1 ((signEquiv (m:=4) a.2).symm z)) := rfl

theorem derivative (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source) :
    fderiv ℝ (R' a b) z=(signEquiv (m:=4) b.2).toContinuousLinearMap.comp
      ((fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z)).comp
        (signEquiv (m:=4) a.2).symm.toContinuousLinearMap) := by
  have hr := raw_source I J C D σ τ hσ hτ F a b z hz
  have hd := ((R a.1 b.1).contMDiffOn_toFun.contDiffOn.contDiffAt
    ((R a.1 b.1).open_source.mem_nhds hr)).differentiableAt (by simp)
  exact ((signEquiv (m:=4) b.2).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z (signEquiv (m:=4) a.2).symm.hasFDerivAt)).fderiv

theorem tangent (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source) (v : NativeE 4) :
    (signEquiv (m:=4) b.2).symm (fderiv ℝ (R' a b) z v)=
      fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z)
        ((signEquiv (m:=4) a.2).symm v) := by
  rw [derivative I J C D σ τ hσ hτ F a b z hz]
  exact (signEquiv (m:=4) b.2).symm_apply_apply _

theorem determinant (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source) :
    (fderiv ℝ (R' a b) z).det=signValue b.2 *
      (fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z)).det * signValue a.2 := by
  rw [derivative I J C D σ τ hσ hτ F a b z hz]
  change ((signEquiv (m:=4) b.2).toLinearEquiv.toLinearMap.comp
    ((fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z)).toLinearMap.comp
      (signEquiv (m:=4) a.2).symm.toLinearEquiv.toLinearMap)).det=_
  rw [LinearMap.det_comp,LinearMap.det_comp,signEquiv_det,signEquiv_symm_det]
  exact (mul_assoc _ _ _).symm

variable (cover : ∀p : M,∃i,p∈(C i).source)
  (newcover : ∀p : N,∃j,p∈(D j).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
  (h : NativeMetricData (ofDiffeomorphicCover J D newcover))

theorem metric (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source)
    (hmetric : ∀v w,h.tensor b.1 (R a.1 b.1 ((signEquiv (m:=4) a.2).symm z))
      (fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z) v)
      (fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z) w)=
      g.tensor a.1 ((signEquiv (m:=4) a.2).symm z) v w) (v w : NativeE 4) :
    refinedTensor J D newcover h b (R' a b z)
      (fderiv ℝ (R' a b) z v) (fderiv ℝ (R' a b) z w)=
      refinedTensor I C cover g a z v w := by
  rw [refinedTensor_all_slots,refinedTensor_all_slots,
    tangent I J C D σ τ hσ hτ F a b z hz v,
    tangent I J C D σ τ hσ hτ F a b z hz w,
    value I J C D σ τ hσ hτ F a b z,ContinuousLinearEquiv.symm_apply_apply]
  exact hmetric _ _

variable (ε : ι→NativeE 4→ℝ) (η : κ→NativeE 4→ℝ)
  (hε : ∀i (p : (C i).source),σ i p=ε i (C i p.val))
  (hη : ∀j (p : (D j).source),τ j p=η j (D j p.val))

include hε hη in
theorem positive (a : ι×Bool) (b : κ×Bool) (z : NativeE 4)
    (hz : z∈(R' a b).source)
    (hpositive : 0 < η b.1 (R a.1 b.1 ((signEquiv (m:=4) a.2).symm z)) *
      (fderiv ℝ (R a.1 b.1) ((signEquiv (m:=4) a.2).symm z)).det *
        ε a.1 ((signEquiv (m:=4) a.2).symm z)) :
    0 < (fderiv ℝ (R' a b) z).det := by
  have hi := P037RefinedHodge.refined_target_sign I C σ hσ ε hε a z hz.1
  have hj := P037RefinedHodge.refined_target_sign J D τ hτ η hη b (R' a b z)
    ((D' b).map_source hz.2.2)
  rw [value I J C D σ τ hσ hτ F a b z,ContinuousLinearEquiv.symm_apply_apply] at hj
  rw [hi,hj] at hpositive
  rw [determinant I J C D σ τ hσ hτ F a b z hz]
  exact hpositive

#print axioms metric
#print axioms positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinedMetric
