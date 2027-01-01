import P037OrientedChartRefinement
import P037GlobalSignedCore
/-! The actual finite global arrows in P037's positive chart refinement
retain the original calibrated orientation. All maps are the preserved
globalDeckChange, conjugated by the existing fixed sign reflections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRefinedDeckOrientation
open P037NativeAtlas P037OriginalFlat P037OrientedCharts
universe u
variable {m n : ℕ} [NeZero m]
  {M ι : Type u} {E H : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (σ : ∀ i, (C i).source → ℝ) (hσ : ∀ i, IsLocallyConstant (σ i))
  (base : ZMod n → Diffeomorph I I M M ∞)

local notation "C'" => refinedChart I C σ hσ

theorem raw_source (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) :
    (signEquiv (m:=m) a.2).symm z∈(globalDeckChange I C base k a.1 b.1).source := by
  let p := (C' a).symm z
  have hpa : p∈signSource I C σ a.1 a.2 := by
    have h := (C' a).map_target hz.1.1
    rwa [refinedChart_source] at h
  have hpb : base k p∈signSource I C σ b.1 b.2 := by
    have h := hz.2
    change base k p∈(C' b).source at h
    rwa [refinedChart_source] at h
  have hv : C a.1 p=(signEquiv (m:=m) a.2).symm z := by
    apply (signEquiv (m:=m) a.2).injective
    exact ((C' a).right_inv hz.1.1).trans
      ((signEquiv (m:=m) a.2).apply_symm_apply z).symm
  refine ⟨⟨?_,mem_univ _⟩,?_⟩
  · rw [←hv]
    exact (C a.1).map_source (signSource_subset I C σ a.1 a.2 hpa)
  · exact signSource_subset I C σ b.1 b.2 hpb

theorem derivative (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) :
    fderiv ℝ (globalDeckChange I C' base k a b) z=
      (signEquiv (m:=m) b.2).toContinuousLinearMap.comp
        ((fderiv ℝ (globalDeckChange I C base k a.1 b.1)
          ((signEquiv (m:=m) a.2).symm z)).comp
            (signEquiv (m:=m) a.2).symm.toContinuousLinearMap) := by
  have hr := raw_source I C σ hσ base k a b z hz
  have hd := (((globalDeckChange I C base k a.1 b.1).contMDiffOn_toFun.contDiffOn).contDiffAt
    ((globalDeckChange I C base k a.1 b.1).open_source.mem_nhds hr)).differentiableAt (by simp)
  exact ((signEquiv (m:=m) b.2).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z (signEquiv (m:=m) a.2).symm.hasFDerivAt)).fderiv

theorem determinant (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) :
    (fderiv ℝ (globalDeckChange I C' base k a b) z).det=
      signValue b.2 * (fderiv ℝ (globalDeckChange I C base k a.1 b.1)
        ((signEquiv (m:=m) a.2).symm z)).det * signValue a.2 := by
  rw [derivative I C σ hσ base k a b z hz]
  change ((signEquiv (m:=m) b.2).toLinearEquiv.toLinearMap.comp
    ((fderiv ℝ (globalDeckChange I C base k a.1 b.1)
      ((signEquiv (m:=m) a.2).symm z)).toLinearMap.comp
        (signEquiv (m:=m) a.2).symm.toLinearEquiv.toLinearMap)).det=_
  rw [LinearMap.det_comp,LinearMap.det_comp,signEquiv_det,signEquiv_symm_det]
  exact (mul_assoc _ _ _).symm

variable (calibrated : ∀ (k : ZMod n) (i j : ι) (p : M)
  (hi : p∈(C i).source) (hj : base k p∈(C j).source),
    0<σ j ⟨base k p,hj⟩ *
      (fderiv ℝ (globalDeckChange I C base k i j) (C i p)).det * σ i ⟨p,hi⟩)

include calibrated in
theorem positive (k : ZMod n) (a b : ι×Bool) (z : NativeE m)
    (hz : z∈(globalDeckChange I C' base k a b).source) :
    0<(fderiv ℝ (globalDeckChange I C' base k a b) z).det := by
  let p := (C' a).symm z
  have hpa : p∈signSource I C σ a.1 a.2 := by
    have h := (C' a).map_target hz.1.1
    rwa [refinedChart_source] at h
  have hpb : base k p∈signSource I C σ b.1 b.2 := by
    have h := hz.2
    change base k p∈(C' b).source at h
    rwa [refinedChart_source] at h
  have hv : C a.1 p=(signEquiv (m:=m) a.2).symm z := by
    apply (signEquiv (m:=m) a.2).injective
    exact ((C' a).right_inv hz.1.1).trans
      ((signEquiv (m:=m) a.2).apply_symm_apply z).symm
  have hc := calibrated k a.1 b.1 p
    (signSource_subset I C σ a.1 a.2 hpa)
    (signSource_subset I C σ b.1 b.2 hpb)
  rw [signSource_value I C σ b.1 b.2 (base k p) hpb,
    signSource_value I C σ a.1 a.2 p hpa,hv] at hc
  rw [determinant I C σ hσ base k a b z hz]
  exact hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRefinedDeckOrientation
