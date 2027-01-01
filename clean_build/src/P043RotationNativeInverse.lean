import P043RotationNativePullback

/-! Both inverse identities for the actual full native coordinate
re-expression. They are proved on every true native chart domain. -/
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
open P037OriginalFlat P037NativeAtlas P037MetricGluing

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

local notation "V" => InitialFibre x d S hS hAb anchor

theorem localToGlobal_eq_symm (i : ι) :
    localToGlobal I C L i=(globalChart I C L i).symm := rfl

theorem localToGlobal_globalChart (i : ι) (z : NativeE m)
    (hz : z∈(globalChart I C L i).source) :
    localToGlobal I C L i (globalChart I C L i z)=z := by
  exact (globalChart I C L i).left_inv hz

theorem globalChart_localToGlobal (i : ι) (z : NativeE m)
    (hz : z∈(C i).target) :
    globalChart I C L i (localToGlobal I C L i z)=z := by
  apply (globalChart I C L i).right_inv
  exact ⟨hz,mem_univ _⟩

theorem localGlobal_derivative (i : ι) (z : NativeE m)
    (hz : z∈(globalChart I C L i).source) (v : NativeE m) :
    fderiv ℝ (localToGlobal I C L i) (globalChart I C L i z)
      (fderiv ℝ (globalChart I C L i) z v)=v := by
  have h := partial_right_tangent 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
    (globalChart I C L i).symm z hz v
  rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv] at h
  exact h

theorem globalLocal_derivative (i : ι) (z : NativeE m)
    (hz : z∈(C i).target) (v : NativeE m) :
    fderiv ℝ (globalChart I C L i) (localToGlobal I C L i z)
      (fderiv ℝ (localToGlobal I C L i) z v)=v := by
  have h := partial_right_tangent 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
    (globalChart I C L i) z ⟨hz,mem_univ _⟩ v
  rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv] at h
  exact h

variable {q : ℕ}

theorem globalField_pullCore (f : NativeE m→ NativeOrdered m q V)
    (hf : ContDiff ℝ ∞ f) (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z,z∉K→ f z=0) (z : NativeE m) :
    globalField x d S hS hAb anchor I C covers
      (pullCore x d S hS hAb anchor I C covers L f hf K hK hs) L z=f z := by
  obtain ⟨i,hi⟩ := covers (L.symm z)
  have hz : z∈(globalChart I C L i).source := ⟨mem_univ z,hi⟩
  apply ContinuousMultilinearMap.ext
  intro v
  erw [globalField_chart x d S hS hAb anchor I C covers _ L i z hz]
  change pullFamily x d S hS hAb anchor I C L f i (globalChart I C L i z)
      (fun a=>fderiv ℝ (globalChart I C L i) z (v a))=f z v
  erw [pullFamily_read x d S hS hAb anchor I C L f i _ ((C i).map_source hi),
    localToGlobal_globalChart I C L i z hz]
  congr 1
  funext a
  exact localGlobal_derivative I C L i z hz (v a)

theorem pullCore_globalField (s : OrderedCore x d S hS hAb anchor I C covers q)
    (K : Set (NativeE m)) (hK : IsCompact K)
    (hs : ∀ z,z∉K→ globalField x d S hS hAb anchor I C covers s L z=0) :
    pullCore x d S hS hAb anchor I C covers L
      (globalField x d S hS hAb anchor I C covers s L)
      (globalField_smooth x d S hS hAb anchor I C covers s L) K hK hs=s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  change pullFamily x d S hS hAb anchor I C L
      (globalField x d S hS hAb anchor I C covers s L) i z v = s.val i z v
  erw [pullFamily_read x d S hS hAb anchor I C L _ i z hz]
  have ht : localToGlobal I C L i z∈(globalChart I C L i).source :=
    (globalChart I C L i).map_target ⟨hz,mem_univ _⟩
  erw [globalField_chart x d S hS hAb anchor I C covers s L i _ ht,
    globalChart_localToGlobal I C L i z hz]
  congr 1
  funext a
  exact globalLocal_derivative I C L i z hz (v a)

theorem globalField_injective :
    Injective (fun s : OrderedCore x d S hS hAb anchor I C covers q=>
      globalField x d S hS hAb anchor I C covers s L) := by
  intro s t h
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have ht : localToGlobal I C L i z∈(globalChart I C L i).source :=
    (globalChart I C L i).map_target ⟨hz,mem_univ _⟩
  have hs := congrArg (fun f=>f (localToGlobal I C L i z)
      (fun a=>fderiv ℝ (localToGlobal I C L i) z (v a))) h
  erw [globalField_chart x d S hS hAb anchor I C covers s L i _ ht,
    globalField_chart x d S hS hAb anchor I C covers t L i _ ht,
    globalChart_localToGlobal I C L i z hz] at hs
  have hv : (fun a=>fderiv ℝ (globalChart I C L i) (localToGlobal I C L i z)
      (fderiv ℝ (localToGlobal I C L i) z (v a)))=v := by
    funext a
    exact globalLocal_derivative I C L i z hz (v a)
  rw [hv] at hs
  exact hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
