import SC30OriginalFilledCapH2Rank
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30FilledMembraneSpanRange
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open SourceCurtainSlitBaseRetraction SourceCurtainPolarNeighborhood SourceCurtainShiftedRibbon
open SeifertRadialPushIn (unitDirection unitDirection_smul_sphere norm_smul_sphere smul_sphere_ne_zero)
variable (n : ℕ) (hn : 0<n) (j : Fin n)
private abbrev rr (a : CapSurface x) := capRadialScale x d a
private def frac (a : CapSurface x) : ℝ := (1/3) / rr x d a
private theorem frac_pos (a : CapSurface x) : 0 < frac x d a := div_pos (by norm_num) (capRadialScale_pos x d a)
private theorem frac_lt (a : CapSurface x) : frac x d a < 1 := by
  apply (div_lt_one (capRadialScale_pos x d a)).mpr
  linarith [(capRadialScale_bounds x d a).1]
private theorem frac_scale (a : CapSurface x) : frac x d a * rr x d a = 1/3 := div_mul_cancel₀ _ (capRadialScale_pos x d a).ne'
private theorem frac_cont : Continuous (frac x d) := by
  apply continuous_const.div _ (fun a => (capRadialScale_pos x d a).ne')
  have h : (fun a : CapSurface x => ‖(sourceCap x d).map a‖) = rr x d := funext (capMap_norm_eq_radialScale x d)
  change Continuous (rr x d)
  rw [←h]
  exact (sourceCap x d).map.contMDiff.continuous.norm
def originalCutTime : unitInterval := ⟨3/4,by norm_num⟩
private theorem mid_lt : originalCutTime.val < 1 := by norm_num [originalCutTime]
private def interp (t : unitInterval) (a : CapSurface x) : unitInterval :=
  ⟨(1-t.val)*frac x d a+t.val*originalCutTime.val, by
    have u := frac_pos x d a
    have v := frac_lt x d a
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) u.le) (mul_nonneg t.property.1 originalCutTime.property.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr v.le),mul_nonneg t.property.1 (sub_nonneg.mpr mid_lt.le)]⟩
private theorem interp_cont : Continuous (fun q : unitInterval × CapSurface x => interp x d q.1 q.2) := by
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((frac_cont x d).comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).subtype_mk _
private theorem interp_lt (t : unitInterval) (a : CapSurface x) : (interp x d t a).val < 1 := by
  change (1-t.val)*frac x d a+t.val*originalCutTime.val < 1
  by_cases h : t.val=1
  · simpa [h] using mid_lt
  · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 h)) (sub_pos.mpr (frac_lt x d a)),
      mul_nonneg t.property.1 (sub_nonneg.mpr mid_lt.le)]
private abbrev V := originalWholeV x d n
private abbrev U := slitOpenPart x d n
private abbrev Ovl := ↥(U x d n ∩ V x d n)
private abbrev lab := currentNumberedRadialSheet x d n hn j
private abbrev ray (a : CapSurface x) (t : unitInterval) := currentRadialFilledMap x d n hn (lab x d n hn j) (a,t)
private theorem ray_V (a : CapSurface x) (t : unitInterval) (ht : 1/4<t.val * rr x d a) :
    ray x d n hn j a t ∈ V x d n := by
  change capBranchedProjection x d n (currentRadialFilledMap x d n hn _ _) ∈ curtainBallNeighborhood x d
  rw [currentRadialFilledMap_projection]
  change t.val • (sourceCap x d).map a ∈ curtainAmbientNeighborhood x d
  rw [(sourceCap x d).formula]
  change t.val • (rr x d a • (sourceCapSphereEmbedding x d a:E4)) ∈ _
  rw [smul_smul]
  let r := t.val * rr x d a
  have hr : 0 < r := by dsimp [r]; linarith
  refine ⟨⟨smul_sphere_ne_zero _ hr _,?_⟩,?_⟩
  · change unitDirection (r • (sourceCapSphereEmbedding x d a:E4)) ∈ (shiftedRibbonHomeomorph x d).target
    rw [unitDirection_smul_sphere _ hr]
    exact shiftedRibbonHomeomorph_contains_original_surface x d (mem_range_self a)
  · change 1/4 < ‖r • (sourceCapSphereEmbedding x d a:E4)‖
    rw [norm_smul_sphere _ hr]
    exact ht
theorem namedRayLowerInU (a : CapSurface x) (t : unitInterval) (h : t ≤ originalCutTime) :
    ray x d n hn j a t ∈ U x d n := by
  apply (slitOpenPart_iff x d n _).mpr
  rw [currentRadialFilledMap_projection]
  exact capRadialInterior_not_mem_curtain x d a t.val t.property.1 (lt_of_le_of_lt h mid_lt)
theorem namedRayUpperInV (a : CapSurface x) (t : unitInterval) (h : originalCutTime ≤ t) :
    ray x d n hn j a t ∈ V x d n := by
  apply ray_V
  have h' : 3/4 ≤ t.val := h
  have hr := (capRadialScale_bounds x d a).1
  change 1/4 < t.val * capRadialScale x d a
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (capRadialScale_pos x d a).le]
def originalRadialMiddle : C(CapSurface x,Ovl x d n) := ⟨fun a => ⟨ray x d n hn j a originalCutTime,
  namedRayLowerInU x d n hn j a _ le_rfl,namedRayUpperInV x d n hn j a _ le_rfl⟩,
  ((currentRadialFilledMap x d n hn _).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
private theorem interpOvl (t : unitInterval) (a : CapSurface x) : ray x d n hn j a (interp x d t a) ∈ U x d n ∩ V x d n := by
  constructor
  · apply (slitOpenPart_iff x d n _).mpr
    rw [currentRadialFilledMap_projection]
    exact capRadialInterior_not_mem_curtain _ _ _ _ (interp x d t a).property.1 (interp_lt x d t a)
  · apply ray_V
    change 1/4 < ((1-t.val)*frac x d a+t.val*originalCutTime.val)*rr x d a
    have h := frac_scale x d a
    have lower : 1/3 ≤ originalCutTime.val * rr x d a := by
      change 1/3 ≤ 3/4 * capRadialScale x d a
      linarith [(capRadialScale_bounds x d a).1]
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr lower),congrArg (fun z : ℝ => t.val*z) h]
variable (p : ℕ)
def originalSectionToMiddle (k : Fin (p+1)) : (physicalOverlapSection x d p k).Homotopy
    (originalRadialMiddle x d (p+1) (Nat.zero_lt_succ p) k) where
  toFun q := ⟨ray x d (p+1) (Nat.zero_lt_succ p) k q.2 (interp x d q.1 q.2),interpOvl x d _ _ _ _ _⟩
  continuous_toFun := ((currentRadialFilledMap x d (p+1) (Nat.zero_lt_succ p) _).continuous.comp
    (continuous_snd.prodMk (interp_cont x d))).subtype_mk _
  map_zero_left a := by
    apply Subtype.ext
    have h : (interp x d 0 a).val = frac x d a := by change (1-0)*_+0*_= _;ring
    change currentRadialFilled x d (p+1) _ (a,interp x d 0 a) = _
    rw [currentRadialFilled_interior x d (p+1) _ _ (h.trans_lt (frac_lt x d a)),originalRadial_is_exact_whole_sheet]
    apply congrArg (capCoverInclusion x d (p+1))
    apply congrArg (wholeSlitSheet x d (p+1) _)
    apply Subtype.ext
    change (interp x d 0 a).val • (sourceCap x d).map a = (1/3:ℝ) • _
    rw [h,(sourceCap x d).formula]
    change frac x d a • (rr x d a • (sourceCapSphereEmbedding x d a:E4)) = _
    rw [smul_smul,frac_scale]
  map_one_left a := by
    apply Subtype.ext
    have h : interp x d 1 a = originalCutTime := by apply Subtype.ext;change (1-1)*_+1*_= _;ring
    change ray x d _ _ _ a (interp x d 1 a) = _
    rw [h];rfl
#print axioms originalSectionToMiddle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
