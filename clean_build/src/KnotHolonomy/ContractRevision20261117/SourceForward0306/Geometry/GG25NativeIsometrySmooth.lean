import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalFourDistanceChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GC06 Geometry.GG13 KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
theorem compact_center_box {V : Set (Coord 4)} (oV : IsOpen V) {c : Coord 4} (hc : c ∈ V) :
    ∃ K : Set (Coord 4), IsCompact K ∧ K ⊆ V ∧ c∈interior K := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (oV.mem_nhds hc)
  exact ⟨Metric.closedBall c (r/2),isCompact_closedBall _ _,(Metric.closedBall_subset_ball (half_lt_self hr)).trans sub,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds c (half_pos hr))⟩

theorem coord_isometry_is_smooth (p₂ : Completion.Surface d.disk) (hS : S.GeometryConditions)
    (e : Coord 4 ≃L[ℝ] Model 4) (U V : Set (Model 4)) (oU : IsOpen U) (oV : IsOpen V)
    (f g : Coord 4 → Coord 4) (c : Coord 4) (hc : e c ∈ U) (hv : e (f c) ∈ V)
    (cf : ContinuousAt f c) (cg : ContinuousAt g (f c)) (inv : g (f c)=c)
    (ri : ∀ z∈e ⁻¹' V, f (g z)=z)
    (law : ∀ a∈e ⁻¹' U,∀ b∈e ⁻¹' U,
      Geometry.GG25Canonical.nativePieceDistance x d S p₂ V (e (f a)) (e (f b)) =
      Geometry.GG25Canonical.nativePieceDistance x d S p U (e a) (e b)) :
    ContDiffAt ℝ ∞ f c := by
  obtain ⟨K,kK,ki,ck⟩ := compact_center_box (oU.preimage e.continuous) hc
  obtain ⟨L,kL,li,cl⟩ := compact_center_box (oV.preimage e.continuous) hv
  obtain ⟨W,ow,cw,smooth⟩ := physical_joint_smooth_window x d S p hS e U oU K kK ki c ck
  have nb : (e ⁻¹' V) ∩ g ⁻¹' (W ∩ (e ⁻¹' U)) ∈ 𝓝 (f c) := inter_mem ((oV.preimage e.continuous).mem_nhds hv)
    (cg.preimage_mem_nhds ((ow.inter (oU.preimage e.continuous)).mem_nhds (by rw [inv]; exact ⟨cw,hc⟩)))
  obtain ⟨N,sub,opN,cn⟩ := mem_nhds_iff.mp nb
  obtain ⟨a,H,reg,form,src,invs⟩ := actual_four_distance_chart x d S p₂ hS e V oV L kL li (f c) cl N opN cn
  let T := fun y : Coord 4 => fun i : Fin 4 =>
    ((Geometry.GG25Canonical.nativePieceDistance x d S p U (e (g (a i))) (e y)).toReal)^2
  have same (y) (hy : e y∈U) : T y = H (f y) := by
    rw [form]; funext i
    have ai := sub (reg i).1
    have eq := law (g (a i)) ai.2.2 y hy
    rw [ri _ ai.1] at eq
    exact congrArg (fun z : ENNReal => z.toReal ^ 2) eq.symm
  have sT : ContDiffAt ℝ ∞ T c := by
    apply contDiffAt_pi.mpr; intro i
    exact (smooth (g (a i)) (sub (reg i).1).2.1).comp (f:=fun y : Coord 4 => (g (a i),y)) c (contDiffAt_const.prodMk contDiffAt_id)
  have h : ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (T c) := by rw [same c hc]; exact invs
  apply (h.comp c sT).congr_of_eventuallyEq
  filter_upwards [(oU.preimage e.continuous).mem_nhds hc,cf.preimage_mem_nhds (H.open_source.mem_nhds src)] with y uy fy
  change f y = H.symm (T y)
  rw [same y uy,H.left_inv fy]
#print axioms coord_isometry_is_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
