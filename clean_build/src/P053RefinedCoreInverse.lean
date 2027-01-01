import P053RefinedPhysicalCore

/-! Inverse coordinate field for the original orientation-sign refinement.
The finite sum has exactly one nonzero chart contribution at each actual
raw point; local smoothness follows on that original open sign component. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
open Geometry Geometry.GG41Original Geometry.GG41Product P037OriginalFlat P037NativeAtlas
open P037OrientedCharts P037OrientedMetric P037OrientedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "PlusCore" q => AtlasCore x d S hS hAb anchor I plusC plusCover q

theorem raw_sign_cover (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    ∃ b : Bool, signEquiv (m:=m) b z ∈ (plusC (i,b)).target := by
  let p := (C i).symm z
  have hp : p ∈ (C i).source := (C i).map_target hz
  rcases sq_eq_one_iff.mp (cal.square i ⟨p,hp⟩) with h | h
  · have hs : p ∈ (plusC (i,true)).source := by
      rw [P037OrientedGeometry.charts,refinedChart_source]
      exact ⟨⟨p,hp⟩,h,rfl⟩
    have hh := (plusC (i,true)).map_source hs
    change signEquiv (m:=m) true (C i p) ∈ (plusC (i,true)).target at hh
    refine ⟨true,?_⟩
    have hpz : C i p = z := (C i).right_inv hz
    simpa only [hpz] using hh
  · have hs : p ∈ (plusC (i,false)).source := by
      rw [P037OrientedGeometry.charts,refinedChart_source]
      exact ⟨⟨p,hp⟩,h,rfl⟩
    have hh := (plusC (i,false)).map_source hs
    change signEquiv (m:=m) false (C i p) ∈ (plusC (i,false)).target at hh
    refine ⟨false,?_⟩
    have hpz : C i p = z := (C i).right_inv hz
    simpa only [hpz] using hh

theorem raw_sign_unique (i : ι) (z : NativeE m) (a b : Bool)
    (ha : signEquiv (m:=m) a z ∈ (plusC (i,a)).target)
    (hb : signEquiv (m:=m) b z ∈ (plusC (i,b)).target) : a = b := by
  have hpa := (plusC (i,a)).map_target ha
  have hpb := (plusC (i,b)).map_target hb
  change (C i).symm ((signEquiv (m:=m) a).symm (signEquiv (m:=m) a z)) ∈
    (plusC (i,a)).source at hpa
  change (C i).symm ((signEquiv (m:=m) b).symm (signEquiv (m:=m) b z)) ∈
    (plusC (i,b)).source at hpb
  rw [ContinuousLinearEquiv.symm_apply_apply,P037OrientedGeometry.charts,refinedChart_source] at hpa hpb
  have hsa := signSource_value I C cal.sign i a ((C i).symm z) hpa
  have hsb := signSource_value I C cal.sign i b ((C i).symm z) hpb
  have he : signValue a = signValue b := hsa.symm.trans hsb
  cases a <;> cases b
  · rfl
  · norm_num [signValue] at he
  · norm_num [signValue] at he
  · rfl

def unrefineField (q : ℕ) (s : PlusCore q) (i : ι) (z : NativeE m) :
    NativeAlternating m q V :=
  ∑ b : Bool, (s.val (i,b) (signEquiv (m:=m) b z)).compContinuousLinearMap
    (signEquiv (m:=m) b).toContinuousLinearMap

theorem unrefineField_on (q : ℕ) (s : PlusCore q) (i : ι) (b : Bool) (z : NativeE m)
    (hz : signEquiv (m:=m) b z ∈ (plusC (i,b)).target) :
    unrefineField x d S hS hAb anchor I C cover cal q s i z =
      (s.val (i,b) (signEquiv (m:=m) b z)).compContinuousLinearMap
        (signEquiv (m:=m) b).toContinuousLinearMap := by
  classical
  apply Finset.sum_eq_single b
  · intro c _ hcb
    have hc : signEquiv (m:=m) c z ∉ (plusC (i,c)).target :=
      fun hh => hcb (raw_sign_unique I C cal i z c b hh hz)
    rw [s.property.2.2.2 (i,c) (signEquiv (m:=m) c z) hc]
    ext v
    rfl
  · intro h
    exact (h (Finset.mem_univ b)).elim

theorem unrefineField_smooth (q : ℕ) (s : PlusCore q) (i : ι) :
    ContDiffOn ℝ ∞ (unrefineField x d S hS hAb anchor I C cover cal q s i) (C i).target := by
  intro z hz
  obtain ⟨b,hb⟩ := raw_sign_cover I C cal i z hz
  let U := (signEquiv (m:=m) b) ⁻¹' (plusC (i,b)).target
  have ho : IsOpen U := (plusC (i,b)).open_target.preimage (signEquiv (m:=m) b).continuous
  let T : NativeAlternating m q V →L[ℝ] NativeAlternating m q V :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (signEquiv (m:=m) b).toContinuousLinearMap
  have hf : ContDiffOn ℝ ∞ (fun y => T (s.val (i,b) (signEquiv (m:=m) b y))) U :=
    T.contDiff.comp_contDiffOn ((s.property.1 (i,b)).comp
      (signEquiv (m:=m) b).contDiff.contDiffOn (fun y hy => hy))
  have he : unrefineField x d S hS hAb anchor I C cover cal q s i =ᶠ[𝓝 z]
      (fun y => T (s.val (i,b) (signEquiv (m:=m) b y))) := by
    filter_upwards [ho.mem_nhds hb] with y hy
    exact unrefineField_on x d S hS hAb anchor I C cover cal q s i b y hy
  exact ((hf.contDiffAt (ho.mem_nhds hb)).congr_of_eventuallyEq he).contDiffWithinAt

theorem raw_overlap_refined_mem (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) (a b : Bool)
    (ha : signEquiv (m:=m) a z ∈ (plusC (i,a)).target)
    (hb : signEquiv (m:=m) b (overlap I C i j z) ∈ (plusC (j,b)).target) :
    signEquiv (m:=m) a z ∈ (overlap I plusC (i,a) (j,b)).source := by
  refine ⟨ha,?_⟩
  have hh := (plusC (j,b)).map_target hb
  change (C j).symm ((signEquiv (m:=m) b).symm
    (signEquiv (m:=m) b (overlap I C i j z))) ∈ (plusC (j,b)).source at hh
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  have hp : (C j).symm (overlap I C i j z) = (C i).symm z := (C j).left_inv hz.2
  rw [hp] at hh
  change (C i).symm ((signEquiv (m:=m) a).symm (signEquiv (m:=m) a z)) ∈
    (plusC (j,b)).source
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh

theorem unrefineField_covariance (q : ℕ) (s : PlusCore q) (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) (v : Fin q → NativeE m) :
    unrefineField x d S hS hAb anchor I C cover cal q s j (overlap I C i j z)
      (fun k => fderiv ℝ (overlap I C i j) z (v k)) =
        unrefineField x d S hS hAb anchor I C cover cal q s i z v := by
  obtain ⟨a,ha⟩ := raw_sign_cover I C cal i z hz.1
  obtain ⟨b,hb⟩ := raw_sign_cover I C cal j (overlap I C i j z) ((C j).map_source hz.2)
  rw [unrefineField_on x d S hS hAb anchor I C cover cal q s i a z ha,
    unrefineField_on x d S hS hAb anchor I C cover cal q s j b (overlap I C i j z) hb]
  have hab := raw_overlap_refined_mem I C cal i j z hz a b ha hb
  have h := raw_covariance x d S hS hAb anchor I plusC plusCover q s
    (i,a) (j,b) (signEquiv (m:=m) a z) hab (fun k => signEquiv (m:=m) a (v k))
  have hp : overlap I plusC (i,a) (j,b) (signEquiv (m:=m) a z) =
      signEquiv (m:=m) b (overlap I C i j z) := by
    erw [refined_overlap_value I C cal.sign cal.locally_constant (i,a) (j,b) (signEquiv (m:=m) a z),ContinuousLinearEquiv.symm_apply_apply]
  have hv : (fun k => fderiv ℝ (overlap I plusC (i,a) (j,b)) (signEquiv (m:=m) a z)
      (signEquiv (m:=m) a (v k))) =
      (fun k => signEquiv (m:=m) b (fderiv ℝ (overlap I C i j) z (v k))) := by
    funext k
    apply (signEquiv (m:=m) b).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simpa only [P037OrientedGeometry.charts,ContinuousLinearEquiv.symm_apply_apply] using
      refined_overlap_tangent I C cal.sign cal.locally_constant (i,a) (j,b)
        (signEquiv (m:=m) a z) hab (signEquiv (m:=m) a (v k))
  erw [hp,hv] at h
  exact h

def unrefineCore (q : ℕ) (s : PlusCore q) : AtlasCore x d S hS hAb anchor I C cover q := by
  classical
  let A := ofDiffeomorphicCover I C cover
  let f := unrefineField x d S hS hAb anchor I C cover cal q s
  refine ⟨f,unrefineField_smooth x d S hS hAb anchor I C cover cal q s,?_,?_,?_⟩
  · constructor
    · intro i k z hz
      apply ContinuousAlternatingMap.ext
      intro v
      erw [nativeAlternating_deck_all_slots x d S hS hAb anchor A q i k z hz]
      all_goals rfl
    · intro ij z hz
      apply ContinuousAlternatingMap.ext
      intro v
      erw [nativeAlternating_arrow_all_slots x d S hS hAb anchor A q ij z hz]
      have hd := overlapDerivative_eq I C ij.1 ij.2 z hz
      rw [fderivWithin_of_isOpen (overlap I C ij.1 ij.2).open_source hz] at hd
      have h := unrefineField_covariance x d S hS hAb anchor I C cover cal q s ij.1 ij.2 z hz
        (fun k => ((A).derivative ij z).symm (v k))
      have hv : (fun k => fderiv ℝ (overlap I C ij.1 ij.2) z
          (((A).derivative ij z).symm (v k))) = v := by
        funext k
        rw [←hd]
        exact (overlapDerivative I C ij.1 ij.2 z).apply_symm_apply (v k)
      rw [hv] at h
      exact h
  · obtain ⟨K,hK,hs⟩ := s.property.2.2.1
    refine ⟨K,hK,?_⟩
    intro i z hz hnot
    obtain ⟨b,hb⟩ := raw_sign_cover I C cal i z hz
    change unrefineField x d S hS hAb anchor I C cover cal q s i z = 0
    rw [unrefineField_on x d S hS hAb anchor I C cover cal q s i b z hb]
    change (C i).symm z ∉ K at hnot
    have hp : (plusC (i,b)).symm (signEquiv (m:=m) b z) ∉ K := by
      change (C i).symm ((signEquiv (m:=m) b).symm (signEquiv (m:=m) b z)) ∉ K
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hnot
    rw [hs (i,b) (signEquiv (m:=m) b z) hb hp]
    ext v
    rfl
  · intro i z hz
    change (∑ b : Bool, (s.val (i,b) (signEquiv (m:=m) b z)).compContinuousLinearMap
      (signEquiv (m:=m) b).toContinuousLinearMap) = (0 : NativeAlternating m q V)
    apply Finset.sum_eq_zero
    intro b _
    have hb : signEquiv (m:=m) b z ∉ (plusC (i,b)).target := by
      intro h
      have hh := refined_target_raw I C cal.sign cal.locally_constant (i,b) _ h
      exact hz (by
        change z ∈ (C i).target
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh)
    rw [s.property.2.2.2 (i,b) (signEquiv (m:=m) b z) hb]
    ext v
    rfl

theorem unrefineCore_readback (q : ℕ) (s : PlusCore q) (i : ι) (b : Bool) (z : NativeE m)
    (hz : signEquiv (m:=m) b z ∈ (plusC (i,b)).target) (v : Fin q → NativeE m) :
    (unrefineCore x d S hS hAb anchor I C cover cal q s).val i z v =
      s.val (i,b) (signEquiv (m:=m) b z) (fun k => signEquiv (m:=m) b (v k)) := by
  change unrefineField x d S hS hAb anchor I C cover cal q s i z v = _
  rw [unrefineField_on x d S hS hAb anchor I C cover cal q s i b z hz]
  rfl

theorem unrefine_refine (q : ℕ) (s : AtlasCore x d S hS hAb anchor I C cover q) :
    unrefineCore x d S hS hAb anchor I C cover cal q
      (refineCore x d S hS hAb anchor I C cover cal q s) = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  obtain ⟨b,hb⟩ := raw_sign_cover I C cal i z hz
  apply ContinuousAlternatingMap.ext
  intro v
  rw [unrefineCore_readback x d S hS hAb anchor I C cover cal q
    (refineCore x d S hS hAb anchor I C cover cal q s) i b z hb,
    refineCore_readback x d S hS hAb anchor I C cover cal q s (i,b)
      (signEquiv (m:=m) b z) hb]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem refine_unrefine (q : ℕ) (s : PlusCore q) :
    refineCore x d S hS hAb anchor I C cover cal q
      (unrefineCore x d S hS hAb anchor I C cover cal q s) = s := by
  apply NativeCompactCore.ext_on
  intro a z hz
  apply ContinuousAlternatingMap.ext
  intro v
  rw [refineCore_readback x d S hS hAb anchor I C cover cal q
    (unrefineCore x d S hS hAb anchor I C cover cal q s) a z hz]
  have hh : signEquiv (m:=m) a.2 ((signEquiv (m:=m) a.2).symm z) ∈
      (plusC (a.1,a.2)).target := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  rw [unrefineCore_readback x d S hS hAb anchor I C cover cal q s a.1 a.2
    ((signEquiv (m:=m) a.2).symm z) hh]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  all_goals rfl

#print axioms raw_sign_cover
#print axioms unrefineField_on
#print axioms unrefineField_smooth
#print axioms unrefineCore
#print axioms unrefine_refine
#print axioms refine_unrefine
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedCore
