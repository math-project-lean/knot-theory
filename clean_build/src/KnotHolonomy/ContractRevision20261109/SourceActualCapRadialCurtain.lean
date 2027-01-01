import KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
import Mathlib.Analysis.Convex.Star

/-!
The actual radial curtain from the SAME pushed-in SOURCE cap to its SAME
Seifert surface on the original unit sphere. Its complement in the actual
closed ball is star-convex about zero. No cyclic cover or H2 calculation is
assumed or claimed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology Manifold Metric
open scoped Topology Manifold ContDiff InnerProductSpace unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
abbrev CurtainSurface := (sourceCapSurface x).core.carrier

def capRadialScale (p : CurtainSurface x) : ℝ :=
  SeifertRadialPushIn.scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p

theorem capRadialScale_bounds (p : CurtainSurface x) :
    1/2 < capRadialScale x d p ∧ capRadialScale x d p ≤ 1 :=
  (sourceCap x d).scale_bounds p

theorem capRadialScale_pos (p : CurtainSurface x) : 0 < capRadialScale x d p :=
  lt_trans (by norm_num) (capRadialScale_bounds x d p).1

theorem capRadialScale_continuous : Continuous (capRadialScale x d) :=
  (SeifertRadialPushIn.scale_contMDiff (sourceCapSphereEmbedding x d) (sourceCap x d).delta).continuous

def curtainParameterSet : Set (CurtainSurface x × I) :=
  {pr | capRadialScale x d pr.1 ≤ (pr.2 : ℝ)}

def curtainPoint (pr : CurtainSurface x × I) : E4 :=
  (pr.2 : ℝ) • (sourceCapSphereEmbedding x d pr.1 : E4)

theorem curtainPoint_continuous : Continuous (curtainPoint x d) :=
  (continuous_subtype_val.comp continuous_snd).smul
    ((SeifertRadialPushIn.ambient_contMDiff (sourceCapSphereEmbedding x d)).continuous.comp continuous_fst)

def sourceRadialCurtain : Set E4 :=
  curtainPoint x d '' curtainParameterSet x d

theorem sourceRadialCurtain_mem_iff (q : E4) : q ∈ sourceRadialCurtain x d ↔
    ∃ (p : CurtainSurface x) (r : ℝ),
      capRadialScale x d p ≤ r ∧ r ≤ 1 ∧ r • (sourceCapSphereEmbedding x d p : E4)=q := by
  constructor
  · rintro ⟨⟨p,r⟩,hr,hq⟩
    exact ⟨p,r,hr,r.property.2,hq⟩
  · rintro ⟨p,r,hl,hu,hq⟩
    exact ⟨(p,⟨r,⟨(capRadialScale_pos x d p).le.trans hl,hu⟩⟩),hl,hq⟩

theorem sourceRadialCurtain_isCompact : IsCompact (sourceRadialCurtain x d) := by
  have hc : IsClosed (curtainParameterSet x d) :=
    isClosed_le ((capRadialScale_continuous x d).comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact hc.isCompact.image (curtainPoint_continuous x d)

theorem sourceRadialCurtain_norm (q : E4) (hq : q ∈ sourceRadialCurtain x d) :
    1/2 < ‖q‖ ∧ ‖q‖ ≤ 1 := by
  obtain ⟨p,r,hl,hu,rfl⟩ := (sourceRadialCurtain_mem_iff x d q).mp hq
  rw [SeifertRadialPushIn.norm_smul_sphere r ((capRadialScale_pos x d p).trans_le hl)]
  exact ⟨(capRadialScale_bounds x d p).1.trans_le hl,hu⟩

theorem sourceRadialCurtain_subset_ball : sourceRadialCurtain x d ⊆ closedBall (0:E4) 1 := by
  intro q hq
  exact mem_closedBall_zero_iff.mpr (sourceRadialCurtain_norm x d q hq).2

theorem sourceRadialCurtain_zero_not_mem : (0:E4) ∉ sourceRadialCurtain x d := by
  intro h
  have h := (sourceRadialCurtain_norm x d 0 h).1
  norm_num at h

theorem sourceCapDivisor_subset_curtain : sourceCapDivisor x d ⊆ sourceRadialCurtain x d := by
  rintro q ⟨p,rfl⟩
  apply (sourceRadialCurtain_mem_iff x d _).mpr
  exact ⟨p,capRadialScale x d p,le_rfl,(capRadialScale_bounds x d p).2,
    ((sourceCap x d).formula p).symm⟩

theorem sourceRadialCurtain_sphere_iff (q : S3) :
    (q:E4) ∈ sourceRadialCurtain x d ↔ q ∈ range (sourceCapSphereEmbedding x d) := by
  constructor
  · intro h
    obtain ⟨p,r,hl,hu,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp h
    have hr : r=1 := by
      have hn := congrArg norm he
      rw [SeifertRadialPushIn.norm_smul_sphere r ((capRadialScale_pos x d p).trans_le hl),
        mem_sphere_zero_iff_norm.mp q.property] at hn
      exact hn
    refine ⟨p,?_⟩
    apply Subtype.ext
    simpa only [hr,one_smul] using he
  · rintro ⟨p,rfl⟩
    exact (sourceRadialCurtain_mem_iff x d _).mpr
      ⟨p,1,(capRadialScale_bounds x d p).2,le_rfl,one_smul _ _⟩

def sourceCurtainComplementSet : Set E4 :=
  Set.diff (closedBall (0:E4) 1) (sourceRadialCurtain x d)

theorem sourceCurtainComplement_zero : (0:E4) ∈ sourceCurtainComplementSet x d :=
  ⟨mem_closedBall_zero_iff.mpr (by norm_num),sourceRadialCurtain_zero_not_mem x d⟩

theorem sourceCurtainComplement_smul (q : E4) (hq : q ∈ sourceCurtainComplementSet x d)
    (s : ℝ) (hs0 : 0≤s) (hs1 : s≤1) : s • q ∈ sourceCurtainComplementSet x d := by
  have hqnorm : ‖q‖≤1 := mem_closedBall_zero_iff.mp hq.1
  refine ⟨?_,?_⟩
  · apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hqnorm hs0).trans (by simpa only [mul_one] using hs1)
  · intro hsq
    obtain ⟨p,r,hl,hu,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp hsq
    have hr : 0<r := (capRadialScale_pos x d p).trans_le hl
    have hs : 0<s := by
      by_contra hn
      have hz : s=0 := le_antisymm (le_of_not_gt hn) hs0
      have hzero : r • (sourceCapSphereEmbedding x d p : E4)=0 := by simpa only [hz,zero_smul] using he
      exact SeifertRadialPushIn.smul_sphere_ne_zero r hr _ hzero
    have hqeq : (r/s) • (sourceCapSphereEmbedding x d p : E4)=q := by
      have h := congrArg (fun v : E4 => s⁻¹ • v) he
      simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul,div_eq_mul_inv,mul_comm] using h
    have hrnorm : ‖q‖=r/s := by
      rw [←hqeq,SeifertRadialPushIn.norm_smul_sphere (r/s) (div_pos hr hs)]
    have hlow : capRadialScale x d p≤r/s := by
      apply hl.trans
      apply (le_div_iff₀ hs).mpr
      exact mul_le_of_le_one_right hr.le hs1
    exact hq.2 ((sourceRadialCurtain_mem_iff x d q).mpr
      ⟨p,r/s,hlow,by rwa [←hrnorm],hqeq⟩)

theorem sourceCurtainComplement_starConvex :
    StarConvex ℝ (0:E4) (sourceCurtainComplementSet x d) := by
  intro q hq a b ha hb hab
  simpa only [smul_zero,zero_add] using
    sourceCurtainComplement_smul x d q hq b hb (by linarith)

#print axioms sourceRadialCurtain_isCompact
#print axioms sourceCapDivisor_subset_curtain
#print axioms sourceRadialCurtain_sphere_iff
#print axioms sourceCurtainComplement_starConvex
end KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain
