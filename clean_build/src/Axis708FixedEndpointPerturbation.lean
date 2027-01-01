import Axis708EndpointConnectors
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem finiteAffineFixedEndpointPerturbation {ι : Type*}
    (s : Finset ι) (a b : ι → AxisNormalBox)
    (p q : AxisNormalBox) (hp : p∉normalAxis) (hq : q∉normalAxis)
    (eps : ℝ) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<eps ∧
      (∀ i∈s,∀ t : ℝ,a i+t • (b i-a i)+(0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,p+t • (0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,q+(1-t) • (0,w)∉normalAxis) := by
  have hp0 : 0<‖p.2‖ := norm_pos_iff.mpr hp
  have hq0 : 0<‖q.2‖ := norm_pos_iff.mpr hq
  let delta := min eps (min ‖p.2‖ ‖q.2‖)
  have hd : 0<delta := lt_min he (lt_min hp0 hq0)
  obtain ⟨w,hw,avoid⟩ := finiteAffineBoxAxisAvoidance s a b delta hd
  have wp : ‖w‖<‖p.2‖ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have wq : ‖w‖<‖q.2‖ := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hc := endpointFixedNormalConnectors p q w wp wq
  exact ⟨w,hw.trans_le (min_le_left _ _),avoid,hc.1,hc.2.1⟩

theorem translatedAffineHasDeriv (a b : AxisNormalBox) (w : AxisNormalPlane) (t : ℝ) :
    HasDerivAt (fun t : ℝ=>a+t • (b-a)+(0,w)) (b-a) t := by
  simpa using (((hasDerivAt_id t).smul_const (b-a)).const_add a).add_const (0,w)
theorem endpointConnectorHasDeriv (a : AxisNormalBox) (w : AxisNormalPlane) (t : ℝ) :
    HasDerivAt (fun t : ℝ=>a+t • (0,w)) (0,w) t := by
  simpa using ((hasDerivAt_id t).smul_const (0,w)).const_add a
#print axioms finiteAffineFixedEndpointPerturbation
#print axioms translatedAffineHasDeriv
#print axioms endpointConnectorHasDeriv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
