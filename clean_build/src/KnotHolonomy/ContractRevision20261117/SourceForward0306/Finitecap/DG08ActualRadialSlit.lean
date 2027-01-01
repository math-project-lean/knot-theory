import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ProjectedInteriorMargin
import Mathlib.Topology.Homotopy.Lifting
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapSlitContraction SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

#check IsCoveringMap.liftHomotopy
#check IsCoveringMap.liftHomotopy_lifts
#check IsCoveringMap.liftHomotopy_zero
#check sourceCapSlitInclusion
#check sourceCapSlitInclusion_value
#check capCyclicCoverProjection_isCovering

theorem capMap_norm_eq_radialScale (p : CapSurface x) :
    ‖(sourceCap x d).map p‖=capRadialScale x d p := by
  rw [(sourceCap x d).formula]
  exact SeifertRadialPushIn.norm_smul_sphere _ (capRadialScale_pos x d p) _

theorem capRadialInterior_not_mem_curtain (p : CapSurface x) (a : ℝ)
    (ha : 0≤a) (ha1 : a<1) : a • (sourceCap x d).map p∉sourceRadialCurtain x d := by
  intro h
  obtain ⟨q,r,hr,hr1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp h
  have hrpos : 0<r := (capRadialScale_pos x d q).trans_le hr
  have hnorm := congrArg norm he
  rw [SeifertRadialPushIn.norm_smul_sphere r hrpos,norm_smul,
    Real.norm_of_nonneg ha,capMap_norm_eq_radialScale] at hnorm
  have he' : r • (sourceCapSphereEmbedding x d q:E4)=
      r • (sourceCapSphereEmbedding x d p:E4) := by
    change r • (sourceCapSphereEmbedding x d q:E4)=
      a • (capRadialScale x d p • (sourceCapSphereEmbedding x d p:E4)) at he
    rw [smul_smul,←hnorm] at he
    exact he
  have hq : q=p := by
    apply (sourceCapSphereEmbedding x d).isEmbedding.injective
    apply Subtype.ext
    have hcancel := congrArg (fun z : E4 => r⁻¹ • z) he'
    simpa only [smul_smul,inv_mul_cancel₀ hrpos.ne',one_smul] using hcancel
  subst q
  have hlt : a*capRadialScale x d p<capRadialScale x d p := by
    nlinarith [capRadialScale_pos x d p]
  apply (not_lt_of_ge hr)
  rw [hnorm]
  exact hlt

theorem capRadialInterior_mem_slit (p : CapSurface x) (a : ℝ)
    (ha : 0≤a) (ha1 : a<1) :
    a • (sourceCap x d).map p∈sourceCurtainComplementSet x d := by
  refine ⟨?_,capRadialInterior_not_mem_curtain x d p a ha ha1⟩
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul,Real.norm_of_nonneg ha,capMap_norm_eq_radialScale]
  exact (mul_le_mul_of_nonneg_left (capRadialScale_bounds x d p).2 ha).trans
    (by simpa only [mul_one] using ha1.le)

abbrev CapRadialOpenParameters := CapSurface x × Set.Ico (0:ℝ) 1

def capRadialInteriorMap : C(CapRadialOpenParameters x,SourceCapSlit x d) where
  toFun q := ⟨q.2.val • (sourceCap x d).map q.1,
    capRadialInterior_mem_slit x d q.1 q.2.val q.2.property.1 q.2.property.2⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).smul
    ((sourceCap x d).map.contMDiff.continuous.comp continuous_fst)).subtype_mk _

theorem capRadialInteriorMap_value (q : CapRadialOpenParameters x) :
    (capRadialInteriorMap x d q).val=q.2.val • (sourceCap x d).map q.1 := rfl

theorem capRadialInteriorMap_zero (p : CapSurface x) :
    capRadialInteriorMap x d (p,⟨0,by norm_num⟩)=sourceCapSlitOrigin x d := by
  apply Subtype.ext
  exact zero_smul _ _


#print axioms capRadialInteriorMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
