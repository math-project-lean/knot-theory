import KnotHolonomy.ContractRevision20261109.SourceActualCapCompactField
import KnotHolonomy.ContractRevision20261109.SourceNormedSmoothFlow

/-!
One actual global smooth flow of the generated compact field and one common
time interval for the entire original unit sphere.  The radial-definer is
exactly the flow time on this whole interval.  This is stronger than unrelated
pointwise local ODEs.  Flow invariance of the cap and the relative tubular
construction remain explicit subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSphereFlow
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCompactField

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem exists_actualCapUniformSphereFlow :
    ∃ (X : E4 → E4) (Phi : E4 → ℝ → E4) (e : ℝ),
      ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ 0 < e ∧
      ContDiff ℝ ∞ (fun p : E4 × ℝ => Phi p.1 p.2) ∧
      (∀ y, Phi y 0=y) ∧
      (∀ y t r, Phi y (t+r)=Phi (Phi y t) r) ∧
      (∀ y t, Phi (Phi y t) (-t)=y) ∧
      (∀ y t, HasDerivAt (Phi y) (X (Phi y t)) t) ∧
      (∀ y ∈ sphere (0 : E4) 1, ∀ t ∈ Ioo (-e) e,
        ballDefiner (Phi y t)=t) ∧
      (∀ p : CapSurface x,
        X ((sourceCap x d).map p) ∈ (mvfderiv boundaryModel (sourceCap x d).map p).range) := by
  obtain ⟨U,X,hU,hSphere,hX,hcX,hSpeed,hTangent⟩ := exists_actualCapCompactCollarField x d
  obtain ⟨L,hL⟩ := hX.lipschitzWith_of_hasCompactSupport hcX (by simp)
  let Phi : E4 → ℝ → E4 := ODE.globalSolution X hL
  have hs : ContDiff ℝ ∞ (fun p : E4 × ℝ => Phi p.1 p.2) :=
    SourceNormedSmoothFlow.globalSolution_contDiff X hL hX
  have hzero (y : E4) : Phi y 0=y := ODE.globalSolution_zero X hL y
  have hadd (y : E4) (t r : ℝ) : Phi y (t+r)=Phi (Phi y t) r :=
    ODE.globalSolution_add X hL y t r
  have hback (y : E4) (t : ℝ) : Phi (Phi y t) (-t)=y := by
    rw [←hadd,add_neg_cancel,hzero]
  have hode (y : E4) (t : ℝ) : HasDerivAt (Phi y) (X (Phi y t)) t :=
    ODE.hasDerivAt_globalSolution X hL y t
  let W : Set (E4 × ℝ) := {p | Phi p.1 p.2 ∈ U}
  have hW : IsOpen W := hU.preimage hs.continuous
  have hK : IsCompact (sphere (0 : E4) 1 ×ˢ ({0} : Set ℝ)) :=
    (isCompact_sphere (0 : E4) 1).prod isCompact_singleton
  have hKW : sphere (0 : E4) 1 ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have ht0 : t=0 := ht
    subst t
    change Phi y 0 ∈ U
    rw [hzero]
    exact hSphere hy
  obtain ⟨e,he,hroom⟩ := hK.exists_thickening_subset_open hW hKW
  have hmem (y : E4) (hy : y ∈ sphere (0 : E4) 1) (t : ℝ) (ht : t ∈ Ioo (-e) e) :
      Phi y t ∈ U := by
    change (y,t) ∈ W
    apply hroom
    apply mem_thickening_iff.mpr
    refine ⟨(y,0),⟨hy,rfl⟩,?_⟩
    simpa only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,
      max_eq_right (abs_nonneg t)] using abs_lt.mpr ht
  have htime (y : E4) (hy : y ∈ sphere (0 : E4) 1) (t : ℝ) (ht : t ∈ Ioo (-e) e) :
      ballDefiner (Phi y t)=t := by
    have hd (r : ℝ) (hr : r ∈ Ioo (-e) e) :
        HasDerivAt (fun u => ballDefiner (Phi y u)-u) 0 r := by
      have hc := (ballDefiner_contDiff.differentiable (by simp) (Phi y r)).hasFDerivAt.comp_hasDerivAt r
        (hode y r)
      rw [hSpeed _ (hmem y hy r hr)] at hc
      convert hc.sub (hasDerivAt_id r) using 1 <;> first | rfl | simp
    have hc : (fun u => ballDefiner (Phi y u)-u) t =
        (fun u => ballDefiner (Phi y u)-u) 0 := by
      apply (convex_Ioo (-e) e).is_const_of_fderivWithin_eq_zero
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) _ ht
        (show (0 : ℝ) ∈ Ioo (-e) e by constructor <;> linarith)
      intro r hr
      have hfd : HasFDerivWithinAt (fun u => ballDefiner (Phi y u)-u)
          (0 : ℝ →L[ℝ] ℝ) (Ioo (-e) e) r := by
        simpa using (hd r hr).hasFDerivAt.hasFDerivWithinAt (s := Ioo (-e) e)
      exact hfd.fderivWithin (isOpen_Ioo.uniqueDiffOn r hr)
    have hdef : ballDefiner y=0 := by
      rw [ballDefiner,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp hy]
      norm_num
    simp only [hzero,hdef,sub_zero] at hc
    linarith
  exact ⟨X,Phi,e,hX,hcX,he,hs,hzero,hadd,hback,hode,htime,hTangent⟩

#print axioms exists_actualCapUniformSphereFlow
end KnotHolonomy.ContractRevision20261109.SourceActualCapSphereFlow
