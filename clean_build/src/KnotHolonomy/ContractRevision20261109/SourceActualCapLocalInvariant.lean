import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPlaneWindow
import KnotHolonomy.ContractRevision20261109.SourceLocalODEUniqueness

/-!
Actual local invariance of the unchanged SOURCE cap.  At a boundary point
the assertion is one-sided; at an interior point it is two-sided.  The
comparison curve is constructed by the actual planar ODE in the genuine
whole-cap half-plane chart and identified with the original ambient flow
by Lipschitz uniqueness.  Cap invariance is not an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff NNReal

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapLocalInvariant
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCollarField SourceActualCapSphereCoordinates SourceActualCapTangentDynamics
open SourceActualCapHalfPlaneWindow

private theorem eventually_nonneg_right_of_positive_derivative
    {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (h0 : f 0=0) (ha : 0<a) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0≤f t := by
  have hs := hf.tendsto_slope_zero_right.eventually (Ioi_mem_nhds ha)
  have hfpos : ∀ᶠ t in 𝓝 0, 0<t → 0<f t := by
    filter_upwards [eventually_nhdsWithin_iff.mp hs] with t ht htp
    have hh := ht htp
    simp only [zero_add,h0,sub_zero,smul_eq_mul] at hh
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htp)).mp hh
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hfpos] with t ht htn
  by_cases hz : t=0
  · simpa only [hz,h0] using (le_refl (0 : ℝ))
  · exact (ht (lt_of_le_of_ne htn (Ne.symm hz))).le

private theorem right_germ_unique_global_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (f g : ℝ → E)
    (hf : ∀ t, HasDerivAt f (v (f t)) t)
    (hg : ∀ᶠ t in 𝓝[≥] (0 : ℝ), HasDerivAt g (v (g t)) t)
    (h0 : f 0=g 0) : f=ᶠ[𝓝[≥] (0 : ℝ)] g := by
  have hgfull := eventually_nhdsWithin_iff.mp hg
  obtain ⟨a,b,hab,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp hgfull
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Iio_mem_nhds hab.2] with t ht htn
  have hdg : ∀ s∈Icc (0 : ℝ) t, HasDerivAt g (v (g s)) s := by
    intro s hs
    exact hn ⟨lt_of_lt_of_le hab.1 hs.1,lt_of_le_of_lt hs.2 ht⟩ hs.1
  exact ODE_solution_unique (v := fun _ z => v z) (fun _ => hv)
    (HasDerivAt.continuousOn (fun s _ => hf s))
    (fun s _ => (hf s).hasDerivWithinAt)
    (HasDerivAt.continuousOn hdg)
    (fun s hs => (hdg s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    h0 ⟨htn,le_rfl⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem exists_actualCapPlanarCurve (p : CapSurface x)
    (U : Set (Plane × ℂ)) (hU : IsOpen U) (hpU : (capChartCenter x d p,0)∈U)
    (hUC : U⊆(capAmbientChart x d p).target) :
    ∃ α : ℝ → Plane, α 0=capChartCenter x d p ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt α (capPlaneField x d p (α t)) t ∧ (α t,0)∈U := by
  have hv := (capPlaneField_contDiffAt x d p _ (hUC hpU)).of_le (by simp : (1 : ℕ∞ω)≤∞)
  obtain ⟨α,hα0,e,he,hα⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  have hd0 := hα 0 (by constructor <;> linarith)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), (α t,0)∈U :=
    (hd0.continuousAt.prodMk continuousAt_const).preimage_mem_nhds
      (hU.mem_nhds (hα0.symm ▸ hpU))
  refine ⟨α,hα0,?_⟩
  filter_upwards [hm,Ioo_mem_nhds (show (0 : ℝ)-e<0 by linarith)
    (show (0 : ℝ)<0+e by linarith)] with t ht hte
  exact ⟨hα t hte,ht⟩

private theorem actualCapPlanarLift_hasDerivAt (p : CapSurface x) (α : ℝ → Plane) (t : ℝ)
    (hα : HasDerivAt α (capPlaneField x d p (α t)) t)
    (hu : (α t,0)∈(capAmbientChart x d p).target)
    (hn : (capChartField x d p (α t,0)).2=0) :
    HasDerivAt (fun r => (capAmbientChart x d p).symm (α r,0))
      (capField x d ((capAmbientChart x d p).symm (α t,0))) t := by
  let C := capAmbientChart x d p
  let J := ContinuousLinearMap.inl ℝ Plane ℂ
  have hαJ := J.hasFDerivAt.comp_hasDerivAt t hα
  have hI := (capAmbientChart_smooth x d p).2.contDiffAt (C.open_target.mem_nhds hu)
  have hd := (hI.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hαJ
  have hnormal : J (capPlaneField x d p (α t))=capChartField x d p (α t,0) :=
    Prod.ext rfl hn.symm
  rw [hnormal] at hd
  have hinv := congrArg (fun L : E4 →L[ℝ] E4 => L (capField x d (C.symm (α t,0))))
    (capAmbientChart_inverse_derivative x d p (C.symm (α t,0)) (C.map_target hu))
  rw [C.right_inv hu] at hinv
  exact hd.congr_deriv hinv

private theorem actualCapPlanarLift_zero (p : CapSurface x) (α : ℝ → Plane)
    (hα0 : α 0=capChartCenter x d p) :
    (capAmbientChart x d p).symm (α 0,0)=(sourceCap x d).map p := by
  rw [hα0,←capAmbientChart_cap_value x d p p (capSurfaceChart_source x d p)]
  exact (capAmbientChart x d p).left_inv (capAmbientChart_source x d p)

/-- Boundary trajectories are proved to stay on the actual cap for small nonnegative times. -/
theorem capFlow_eventually_mem_right (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), capFlow x d ((sourceCap x d).map p) t∈sourceCapDivisor x d := by
  obtain ⟨U,hU,hpU,hUC,_,hread,hnorm⟩ := exists_actualCapHalfPlaneWindow x d p
  obtain ⟨α,hα0,hα⟩ := exists_actualCapPlanarCurve x d p U hU hpU hUC
  have hαD0 := (mem_of_mem_nhds hα).1
  have hnD := normalCoordinate.hasFDerivAt.comp_hasDerivAt 0 hαD0
  have h0 : normalCoordinate (α 0)=0 := by
    rw [hα0]
    exact capChartCenter_boundary x d p hp
  have hIn : 0 < normalCoordinate (capPlaneField x d p (α 0)) := by
    rw [hα0]
    exact capPlaneField_boundary_inward x d p hp
  have hpos := eventually_nonneg_right_of_positive_derivative hnD h0 hIn
  let g : ℝ → E4 := fun t => (capAmbientChart x d p).symm (α t,0)
  have hg0 : g 0=(sourceCap x d).map p := actualCapPlanarLift_zero x d p α hα0
  have hg : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      HasDerivAt g (capField x d (g t)) t ∧ g t∈sourceCapDivisor x d := by
    filter_upwards [hα.filter_mono nhdsWithin_le_nhds,hpos] with t ht htpos
    exact ⟨actualCapPlanarLift_hasDerivAt x d p α t ht.1 (hUC ht.2)
      (hnorm (α t) ht.2 htpos),(hread (α t,0) ht.2).mpr ⟨rfl,htpos⟩⟩
  obtain ⟨K,hK⟩ := (actualCapSphereFlowData x d).field_smooth.lipschitzWith_of_hasCompactSupport
    (actualCapSphereFlowData x d).field_compact (by simp)
  have hEq := right_germ_unique_global_lipschitz (capField x d) hK
    (capFlow x d ((sourceCap x d).map p)) g
    ((actualCapSphereFlowData x d).ode ((sourceCap x d).map p))
    (hg.mono (fun _ ht => ht.1))
    ((actualCapSphereFlowData x d).zero _ |>.trans hg0.symm)
  filter_upwards [hEq,hg] with t ht hgt
  rw [ht]
  exact hgt.2

/-- At actual interior points the same generated flow preserves the cap on a two-sided germ. -/
theorem capFlow_eventually_mem_interior (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), capFlow x d ((sourceCap x d).map p) t∈sourceCapDivisor x d := by
  obtain ⟨U,hU,hpU,hUC,_,hread,hnorm⟩ := exists_actualCapHalfPlaneWindow x d p
  obtain ⟨α,hα0,hα⟩ := exists_actualCapPlanarCurve x d p U hU hpU hUC
  have hαD0 := (mem_of_mem_nhds hα).1
  have hn : ¬boundaryModel.IsBoundaryPoint p :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
  have hcenter : 0<capChartCenter x d p 0 := by
    apply lt_of_le_of_ne (capChartCenter_normal_nonneg x d p)
    intro he
    exact hn ((maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p)
      (capSurfaceChart_source x d p)).mpr he.symm)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0≤normalCoordinate (α t) := by
    have hc := normalCoordinate.continuous.continuousAt.comp hαD0.continuousAt
    have hv : 0<normalCoordinate (α 0) := by rw [hα0]; exact hcenter
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hv)] with t ht
    exact ht.le
  let g : ℝ → E4 := fun t => (capAmbientChart x d p).symm (α t,0)
  have hg0 : g 0=(sourceCap x d).map p := actualCapPlanarLift_zero x d p α hα0
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (capField x d (g t)) t ∧ g t∈sourceCapDivisor x d := by
    filter_upwards [hα,hpos] with t ht htpos
    exact ⟨actualCapPlanarLift_hasDerivAt x d p α t ht.1 (hUC ht.2)
      (hnorm (α t) ht.2 htpos),(hread (α t,0) ht.2).mpr ⟨rfl,htpos⟩⟩
  obtain ⟨K,hK⟩ := (actualCapSphereFlowData x d).field_smooth.lipschitzWith_of_hasCompactSupport
    (actualCapSphereFlowData x d).field_compact (by simp)
  have hEq : (capFlow x d ((sourceCap x d).map p))=ᶠ[𝓝 (0 : ℝ)] g :=
    ODE_solution_unique_of_eventually (v := fun _ y => capField x d y)
      (s := fun _ => univ) (K := K)
      (.of_forall (fun _ => hK.lipschitzOnWith))
      (.of_forall (fun t => ⟨(actualCapSphereFlowData x d).ode ((sourceCap x d).map p) t,trivial⟩))
      (hg.mono (fun _ ht => ⟨ht.1,trivial⟩))
      ((actualCapSphereFlowData x d).zero _ |>.trans hg0.symm)
  filter_upwards [hEq,hg] with t ht hgt
  rw [ht]
  exact hgt.2

#print axioms capFlow_eventually_mem_right
#print axioms capFlow_eventually_mem_interior
end KnotHolonomy.ContractRevision20261109.SourceActualCapLocalInvariant
