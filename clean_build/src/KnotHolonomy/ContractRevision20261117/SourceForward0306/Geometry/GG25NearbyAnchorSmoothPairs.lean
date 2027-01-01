import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OpenGradientNeighborhood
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

private theorem pairSmoothTensor_smooth (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (originalTensor x d S p e) := by
  have H := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
  let L := e.toContinuousLinearMap
  have c : ContDiff ℝ ∞ (fun _ : Coord 4 => L) := contDiff_const
  have cc : ContDiff ℝ ∞ (fun _ : Coord 4 =>
    (L.precomp ℝ : (Model 4 →L[ℝ] ℝ) →L[ℝ] (Coord 4 →L[ℝ] ℝ))) := contDiff_const
  exact cc.clm_comp (H.clm_comp c)

private theorem pairSmoothTensor_pos (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :
    (tensorMatrix (originalTensor x d S p e z)).PosDef := by
  apply tensorMatrix_posDef
  · intro a b
    exact actualCoverMetricTensor_symmetric n _ _ (e z) (e a) (e b)
  · intro a ha
    exact actualCoverMetricTensor_positive n _ _ (e z) (e a) (fun h => ha (e.injective (h.trans e.map_zero.symm)))

open GC06
theorem physical_joint_smooth_window (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (oU : IsOpen U) (K : Set (Coord 4)) (kK : IsCompact K) (inside : K ⊆ e ⁻¹' U)
    (c : Coord 4) (hc : c∈interior K) :
    let F := fun w : Phase 4 => ((Geometry.GG25Canonical.nativePieceDistance x d S p U (e w.1) (e w.2)).toReal)^2
    ∃ W : Set (Coord 4), IsOpen W ∧ c∈W ∧ ∀ a∈W, ContDiffAt ℝ ∞ F (a,c) := by
  intro F
  let O := e ⁻¹' U
  have ho : IsOpen O := oU.preimage e.continuous
  let g := fun z => tensorMatrix (originalTensor x d S p e z)
  have hs := tensorMatrix_contDiffOn _ O (pairSmoothTensor_smooth x d S p hS e).contDiffOn
  have hp := fun (z : Coord 4) (_ : z∈O) => pairSmoothTensor_pos x d S p e z
  let D := buildGC03 g K O O kK inside ho Subset.rfl ho hs hp
  let sm := fun q (hq : q∈O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q∈O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D inside ho Subset.rfl sm nd
  let B := buildGC05 D A kK inside ho Subset.rfl sm nd
  let C := buildGC06 D A B kK inside ho Subset.rfl ho hs hp
  obtain ⟨δ,hd,_,rec⟩ := C.distance_smooth_minimum
  obtain ⟨η,hη,_,law⟩ := same_original_distance_and_square x d S p hS e U oU K kK inside
  let W := interior K ∩ Metric.ball c (min δ η)
  refine ⟨W,isOpen_interior.inter Metric.isOpen_ball,⟨hc,Metric.mem_ball_self (lt_min hd hη)⟩,?_⟩
  intro a ha
  have gt (r : ℝ) (hr : dist c a < r) : ∀ᶠ w : Phase 4 in 𝓝 (a,c), dist w.2 w.1 < r :=
    (continuous_snd.dist continuous_fst).continuousAt.preimage_mem_nhds (gt_mem_nhds hr)
  have ka : ∀ᶠ w : Phase 4 in 𝓝 (a,c), w.1∈K := continuousAt_fst.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ha.1)
  have distac : dist c a < min δ η := (dist_comm c a) ▸ ha.2
  have germ : F =ᶠ[𝓝 (a,c)] normalSquare B := by
    filter_upwards [ka,gt δ (lt_min_iff.mp distac).1,gt η (lt_min_iff.mp distac).2] with w kw hδ hη
    change ((Geometry.GG25Canonical.nativePieceDistance x d S p U (e w.1) (e w.2)).toReal)^2 = _
    rw [law _ kw _ hη,ENNReal.toReal_ofReal]
    · exact (rec _ kw _ hδ).2.2.1
    · have least := (rec _ kw _ hδ).2.1
      change 0 ≤ intrinsicBoxDistance g O w.1 w.2
      rw [intrinsicBoxDistance,least.isGLB.csInf_eq ⟨_,least.1⟩]
      exact Real.sqrt_nonneg _
  have tgt := (rec a (interior_subset ha.1) c (lt_min_iff.mp distac).1).1
  exact (((normal_square_laws B ho sm).1 _ tgt).contDiffAt (B.chart.open_target.mem_nhds tgt)).congr_of_eventuallyEq germ
#print axioms physical_joint_smooth_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
