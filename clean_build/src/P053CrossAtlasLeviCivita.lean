import P026NativeLCOperator

/-! The full two-slot Levi-Civita law for two independent chart metrics.
The only matrix hypothesis is the existing GC04 metric overlap record;
its fields are metric smoothness, positivity and the actual pullback
identity. No connection-transformation law is assumed. The canonical
coordinate conversion below is the same one used in nativeLC. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CrossAtlasLC
open GC03 GC04 P026LC
variable {m : ℕ}

def coordinates (m : ℕ) : NativeE m ≃L[ℝ] Coord m := EuclideanSpace.equiv (Fin m) ℝ

def coordinateChange (f : NativeE m → NativeE m) (q : Coord m) : Coord m :=
  coordinates m (f ((coordinates m).symm q))

def liftedLC (g : MetricCoeff m) (z : NativeE m) :
    NativeE m →L[ℝ] NativeE m →L[ℝ] NativeE m :=
  (ContinuousLinearMap.compL ℝ (NativeE m) (Coord m) (NativeE m)
    (coordinates m).symm.toContinuousLinearMap).comp
      ((coordinateLC g (coordinates m z)).bilinearComp
        (coordinates m).toContinuousLinearMap (coordinates m).toContinuousLinearMap)

theorem liftedLC_apply (g : MetricCoeff m) (z v w : NativeE m) :
    liftedLC g z v w = (coordinates m).symm
      (coordinateLC g (coordinates m z) (coordinates m v) (coordinates m w)) := rfl

variable (U : Set (NativeE m)) (hU : IsOpen U)
  (f : NativeE m → NativeE m) (hf : ContDiffOn ℝ ∞ f U)

include hU hf

theorem coordinateChange_smoothAt (q : Coord m) (hq : (coordinates m).symm q ∈ U) :
    ContDiffAt ℝ ∞ (coordinateChange f) q :=
  (coordinates m).contDiff.contDiffAt.comp q
    ((hf.contDiffAt (hU.mem_nhds hq)).comp q (coordinates m).symm.contDiff.contDiffAt)

theorem coordinateChange_fderiv (q : Coord m) (hq : (coordinates m).symm q ∈ U) :
    fderiv ℝ (coordinateChange f) q =
      (coordinates m).toContinuousLinearMap.comp
        ((fderiv ℝ f ((coordinates m).symm q)).comp
          (coordinates m).symm.toContinuousLinearMap) := by
  exact ((coordinates m).hasFDerivAt.comp q
    (((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q
      (coordinates m).symm.hasFDerivAt)).fderiv

theorem coordinateChange_fderiv_apply (q : Coord m)
    (hq : (coordinates m).symm q ∈ U) (v : NativeE m) :
    fderiv ℝ (coordinateChange f) q (coordinates m v) =
      coordinates m (fderiv ℝ f ((coordinates m).symm q) v) := by
  rw [coordinateChange_fderiv U hU f hf q hq]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem coordinateChange_hessian (q : Coord m)
    (hq : (coordinates m).symm q ∈ U) (v w : NativeE m) :
    fderiv ℝ (fderiv ℝ (coordinateChange f)) q (coordinates m v) (coordinates m w) =
      coordinates m (fderiv ℝ (fderiv ℝ f) ((coordinates m).symm q) v w) := by
  have hs := hf.contDiffAt (hU.mem_nhds hq)
  have hn : DifferentiableAt ℝ (fderiv ℝ f) ((coordinates m).symm q) :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (coordinateChange f)) q :=
    ((coordinateChange_smoothAt U hU f hf q hq).fderiv_right
      (m := 1) (by simp)).differentiableAt (by simp)
  have hl := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (coordinates m w) q)
  have hr := (coordinates m).hasFDerivAt.comp q
    ((hn.hasFDerivAt.comp q (coordinates m).symm.hasFDerivAt).clm_apply
      (hasFDerivAt_const w q))
  have he : (fun y => fderiv ℝ (coordinateChange f) y (coordinates m w)) =ᶠ[𝓝 q]
      (fun y => coordinates m (fderiv ℝ f ((coordinates m).symm y) w)) := by
    have hb := (coordinates m).symm.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)
    filter_upwards [hb] with y hy
    exact coordinateChange_fderiv_apply U hU f hf y hy w
  have h := congrArg (fun L : Coord m →L[ℝ] Coord m => L (coordinates m v))
    (hl.fderiv.symm.trans (he.fderiv_eq.trans hr.fderiv))
  simpa using h

theorem two_metric_connection_change (g h : MetricCoeff m) (z : NativeE m) (hz : z ∈ U)
    (M : MetricOverlapAt g h (coordinateChange f) (coordinates m z)) (v w : NativeE m) :
    fderiv ℝ f z (liftedLC g z v w) =
      fderiv ℝ (fderiv ℝ f) z v w +
        liftedLC h (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  have hz' : (coordinates m).symm (coordinates m z) ∈ U := by simpa using hz
  have H := coordinateLC_change M (coordinates m v) (coordinates m w)
  have he : coordinateLC g (coordinates m z) (coordinates m v) (coordinates m w) =
      coordinates m (liftedLC g z v w) := by
    rw [liftedLC_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [he,coordinateChange_fderiv_apply U hU f hf _ hz',
    coordinateChange_hessian U hU f hf _ hz',
    coordinateChange_fderiv_apply U hU f hf _ hz',
    coordinateChange_fderiv_apply U hU f hf _ hz'] at H
  apply (coordinates m).injective
  simpa only [ContinuousLinearEquiv.map_add,liftedLC_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply,
    coordinateChange] using H

#print axioms coordinateChange_fderiv
#print axioms coordinateChange_hessian
#print axioms two_metric_connection_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CrossAtlasLC
