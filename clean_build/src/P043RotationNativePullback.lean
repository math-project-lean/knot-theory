import P043RotationNativeSmooth

/-! Pullback of a smooth compact global-coordinate tensor into every
unchanged auxiliary native chart. Its full compatibility follows from
the true derivative chain rule on the original overlaps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing NativeInvariantSmoothing

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "R" q => nativeOrdered x d S hS hAb anchor A q

def localToGlobal (i : ι) : PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
    (NativeE m) (NativeE m) ∞ := (C i).symm.trans L.toPartialDiffeomorph

theorem localToGlobal_source (i : ι) : (localToGlobal I C L i).source=(C i).target := by
  ext z
  exact and_iff_left (mem_univ _)

variable {q : ℕ}
  (f : NativeE m → NativeOrdered m q (InitialFibre x d S hS hAb anchor))

def pullFamily (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (f : NativeE m → NativeOrdered m q V) (i : ι) (z : NativeE m) : NativeOrdered m q V := by
  classical
  exact if z∈(C i).target then
    (f (localToGlobal I C L i z)).compContinuousLinearMap
      (fun _=>fderiv ℝ (localToGlobal I C L i) z)
  else 0

theorem pullFamily_read (i : ι) (z : NativeE m) (hz : z∈(C i).target)
    (v : Fin q→NativeE m) :
    pullFamily x d S hS hAb anchor I C L f i z v =
      f (localToGlobal I C L i z) (fun j=>fderiv ℝ (localToGlobal I C L i) z (v j)) := by
  rw [pullFamily,if_pos hz]
  rfl

theorem pullFamily_smooth (hf : ContDiff ℝ ∞ f) :
    NativeCompactCore.Smooth A (fun _=>NativeOrdered m q V)
      (pullFamily x d S hS hAb anchor I C L f) := by
  intro i
  let e := localToGlobal I C L i
  have he : ContDiffOn ℝ ∞ e (C i).target :=
    (localToGlobal_source I C L i) ▸ e.contMDiffOn_toFun.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) (C i).target := by
    intro z hz
    exact ((he.contDiffAt ((C i).open_target.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  have hp := orderedPullback_smooth m q V (C i).target
    (fun z=>f (e z)) (fderiv ℝ e) (hf.comp_contDiffOn he) hd
  apply hp.congr
  intro z hz
  simp only [pullFamily,if_pos hz]
  rfl

theorem localToGlobal_overlap (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) :
    localToGlobal I C L j (overlap I C i j z)=localToGlobal I C L i z := by
  change L ((C j).symm (C j ((C i).symm z)))=L ((C i).symm z)
  erw [(C j).left_inv hz.2]
  rfl

theorem localToGlobal_overlap_derivative (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) :
    (fderiv ℝ (localToGlobal I C L j) (overlap I C i j z)).comp
      (fderiv ℝ (overlap I C i j) z)=fderiv ℝ (localToGlobal I C L i) z := by
  let e := localToGlobal I C L j
  have htarget : overlap I C i j z∈e.source := by
    rw [localToGlobal_source]
    exact (C j).map_source hz.2
  have heq : (e ∘ overlap I C i j) =ᶠ[𝓝 z] localToGlobal I C L i := by
    filter_upwards [(overlap I C i j).open_source.mem_nhds hz] with y hy
    exact localToGlobal_overlap I C L i j y hy
  have hd := heq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z
    ((e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds htarget)).differentiableAt (by simp))
    (((overlap I C i j).contMDiffOn_toFun.contDiffOn.contDiffAt
      ((overlap I C i j).open_source.mem_nhds hz)).differentiableAt (by simp))] at hd
  exact hd

theorem pullFamily_covariant (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) (v : Fin q→NativeE m) :
    pullFamily x d S hS hAb anchor I C L f j (overlap I C i j z)
      (fun a=>fderiv ℝ (overlap I C i j) z (v a)) =
    pullFamily x d S hS hAb anchor I C L f i z v := by
  erw [pullFamily_read x d S hS hAb anchor I C L f j _ ((C j).map_source hz.2),
    pullFamily_read x d S hS hAb anchor I C L f i z hz.1,
    localToGlobal_overlap I C L i j z hz]
  congr 1
  funext a
  exact congrArg (fun D=>D (v a)) (localToGlobal_overlap_derivative I C L i j z hz)

theorem pullFamily_compatible :
    NativeCompactCore.Compatible A (fun _=>NativeOrdered m q V) (R q).toNativeLinearTransport
      (pullFamily x d S hS hAb anchor I C L f) := by
  constructor
  · intro i k z hz
    apply ContinuousMultilinearMap.ext
    intro v
    erw [(R q).deck_apply i k z hz]
  · intro a z hz
    apply ContinuousMultilinearMap.ext
    intro v
    erw [(R q).overlap_apply a z hz]
    have h := pullFamily_covariant x d S hS hAb anchor I C L f a.1 a.2 z hz
      (fun j=>(overlapDerivative I C a.1 a.2 z).symm (v j))
    have hd := overlapDerivative_eq I C a.1 a.2 z hz
    rw [fderivWithin_of_isOpen (overlap I C a.1 a.2).open_source hz] at hd
    rw [←hd] at h
    change pullFamily x d S hS hAb anchor I C L f a.2
      (overlap I C a.1 a.2 z) v =
      pullFamily x d S hS hAb anchor I C L f a.1 z
        (fun j=>(overlapDerivative I C a.1 a.2 z).symm (v j))
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h

def pullCore (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (f : NativeE m → NativeOrdered m q V)
    (hf : ContDiff ℝ ∞ f) (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z, z∉K → f z=0) : OrderedCore x d S hS hAb anchor I C covers q := by
  refine NativeCompactCore.ofFamily (pullFamily x d S hS hAb anchor I C L f)
    (pullFamily_smooth x d S hS hAb anchor I C covers L f hf)
    (pullFamily_compatible x d S hS hAb anchor I C covers L f)
    (L.symm '' K) (hK.image L.symm.continuous) ?_ ?_
  · intro i z hz hp
    change z ∈ (C i).target at hz
    have hk : localToGlobal I C L i z∉K := by
      intro h
      exact hp ⟨localToGlobal I C L i z,h,L.symm_apply_apply ((C i).symm z)⟩
    simp only [pullFamily,if_pos hz,hs _ hk]
    rfl
  · intro i z hz
    change z ∉ (C i).target at hz
    exact if_neg hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
