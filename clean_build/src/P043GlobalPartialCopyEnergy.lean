import P043CorePartialCompactSupport
import P043GlobalFlatLocalEnergy
import P043GlobalLocalEnergyTools
import P043NativeScalarJets

/-! Exact coordinate-free readings of the two actual partial copies.
These formulas retain the genuine differential of the posting and prove
zero outside its source from the actual cutoff support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialCopyEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPartialCopy

universe tensorLevel

/-- Smooth scalar multiplication is checked with an abstract coefficient
fibre before instantiating the original initial fibre. -/
private theorem native_smul_smooth {dim rank : ℕ} {V : Type tensorLevel}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : NativeE dim→ℝ) (b : NativeE dim→NativeOrdered dim rank V)
    (U : Set (NativeE dim)) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun z=>a z • b z) U := ha.smul hb

/-- Ordinary derivatives of the same Euclidean partial chart cancel.
The proof differentiates its actual local inverse identity directly. -/
private theorem euclidean_left {dim : ℕ}
    (T : PartialDiffeomorph 𝓘(ℝ,NativeE dim) 𝓘(ℝ,NativeE dim)
      (NativeE dim) (NativeE dim) ∞)
    (z : NativeE dim) (hz : z∈T.source) (v : NativeE dim) :
    fderiv ℝ T.symm (T z) (fderiv ℝ T z v)=v := by
  have hT := (T.contMDiffOn_toFun.contDiffOn.contDiffAt
    (T.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hTi := (T.symm.contMDiffOn_toFun.contDiffOn.contDiffAt
    (T.open_target.mem_nhds (T.map_source hz))).differentiableAt (by simp)
  have he : (T.symm ∘ T : NativeE dim→NativeE dim)=ᶠ[𝓝 z] id := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact T.left_inv hy
  have hd := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z hTi hT,fderiv_id] at hd
  exact congrArg (fun L : NativeE dim→L[ℝ]NativeE dim=>L v) hd

universe u v w r w' r'
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)
  (f : N→ℝ) (g : M→ℝ)
  (hgs : ContMDiff I 𝓘(ℝ) ∞ g)
  (hfs : ContMDiff J 𝓘(ℝ) ∞ f) (hf : tsupport f⊆F.source)
  (hg : tsupport g⊆F.target) (hmatch : ∀p∈F.source,f p=g (F p))
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) := P043InitialFibreInstances.inner x d S hS hAb anchor

open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
variable (gin : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) (gout : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) (i : ι) (j : κ)

theorem inverse_chart_read (z : NativeE m) (hz : z∈((chartMap J I D C F.symm j i)).source) (v : Fin q→NativeE m) :
    (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch).val j ((chartMap J I D C F.symm j i) z) (fun a=>fderiv ℝ (chartMap J I D C F.symm j i) z (v a))=(fun y=>g ((C i).symm y)) z • s.val i z v := by
  rw [pairedCore_read,family_read x d S hS hAb anchor I J C covers D F s f j ((chartMap J I D C F.symm j i) z)
    ((D j).map_source hz.2.2)]
  have hR0 := ((chartMap J I D C F.symm j i)).map_source hz
  have hR : (chartMap J I D C F.symm j i) z∈(chartMap I J C D F i j).source :=
    ⟨hR0.1.1,hR0.1.2,hR0.2⟩
  rw [localField_chart x d S hS hAb anchor I J C covers D F s f i j ((chartMap J I D C F.symm j i) z) hR]
  change f ((D j).symm ((chartMap J I D C F.symm j i) z)) • s.val i (((chartMap J I D C F.symm j i)).symm ((chartMap J I D C F.symm j i) z))
    (fun a=>fderiv ℝ ((chartMap J I D C F.symm j i)).symm ((chartMap J I D C F.symm j i) z) (fderiv ℝ (chartMap J I D C F.symm j i) z (v a)))=_
  have hder : (fun a=>fderiv ℝ ((chartMap J I D C F.symm j i)).symm ((chartMap J I D C F.symm j i) z) (fderiv ℝ (chartMap J I D C F.symm j i) z (v a)))=v := by
    funext a
    exact euclidean_left (chartMap J I D C F.symm j i) z hz (v a)
  have hzleft : ((chartMap J I D C F.symm j i)).symm ((chartMap J I D C F.symm j i) z)=z := ((chartMap J I D C F.symm j i)).left_inv hz
  rw [hder,hzleft]
  have hp : (D j).symm ((chartMap J I D C F.symm j i) z)=F.symm ((C i).symm z) := (D j).left_inv hz.2.2
  rw [hp]
  have hpoint : F (F.symm ((C i).symm z))=(C i).symm z := F.right_inv hz.2.1
  have hscalar : f (F.symm ((C i).symm z))=g ((C i).symm z) :=
    (hmatch (F.symm ((C i).symm z)) (F.map_target hz.2.1)).trans (congrArg g hpoint)
  rw [hscalar]

variable (hmetric : ∀z∈((chartMap J I D C F.symm j i)).source,∀v w,
  gout.tensor j ((chartMap J I D C F.symm j i) z) (fderiv ℝ (chartMap J I D C F.symm j i) z v) (fderiv ℝ (chartMap J I D C F.symm j i) z w)=gin.tensor i z v w)


/- The actual inverse transition is the inverse isometry on every point
of its open domain. The derivative identities come from the same partial
diffeomorphism, including all axis points. -/
include hmetric in
theorem metric_inverse (z : NativeE m) (hz : z∈((chartMap J I D C F.symm j i)).target) (v w : NativeE m) :
    gin.tensor i (((chartMap J I D C F.symm j i)).symm z) (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z v) (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z w)=
      gout.tensor j z v w := by
  have h := hmetric (((chartMap J I D C F.symm j i)).symm z) (((chartMap J I D C F.symm j i)).map_target hz)
    (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z v) (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z w)
  have hv : fderiv ℝ (chartMap J I D C F.symm j i) (((chartMap J I D C F.symm j i)).symm z) (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z v)=v := by
    exact euclidean_left (chartMap J I D C F.symm j i).symm z hz v
  have hw : fderiv ℝ (chartMap J I D C F.symm j i) (((chartMap J I D C F.symm j i)).symm z) (fderiv ℝ ((chartMap J I D C F.symm j i)).symm z w)=w := by
    exact euclidean_left (chartMap J I D C F.symm j i).symm z hz w
  have hzright : (chartMap J I D C F.symm j i) (((chartMap J I D C F.symm j i)).symm z)=z := ((chartMap J I D C F.symm j i)).right_inv hz
  rw [hzright,hv,hw] at h
  exact h.symm

include hgs hmetric in
theorem local_bound (order : ℕ) (z : NativeE m) (hz : z∈((chartMap J I D C F.symm j i)).source) (B0 : ℝ) (hB0 : 0≤B0)
    (hb : ∀k≤order,coefficientL1 (Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin i z)
      (P043NativeScalarJets.field (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin g k i z)≤B0) :
    nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) gout) gout (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) order j ((chartMap J I D C F.symm j i) z)≤
      (multiplierBudget m q order B0)^2*nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin) gin s order i z := by
  have hrho : ContDiffOn ℝ ∞ (fun y=>g ((C i).symm y)) ((chartMap J I D C F.symm j i)).source :=
    (hgs.comp_contMDiffOn (C i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=>h.1)
  have hs : ContDiffOn ℝ ∞ (s.val i) (chartMap J I D C F.symm j i).source :=
    (NativeCompactCore.core_smooth s i).mono (fun y hy=>hy.1)
  have he := P043GlobalFlatLocalEnergy.energy (m:=m) x d S hS hAb anchor I J C covers D newcovers
    gin gout i j (chartMap J I D C F.symm j i) ((chartMap J I D C F.symm j i)).source ((chartMap J I D C F.symm j i)).open_source (fun _ h=>h.1)
    (fun _ h=>(D j).map_source h.2.2) ((chartMap J I D C F.symm j i)).contMDiffOn_toFun.contDiffOn hmetric
    (fun y=>(fun y=>g ((C i).symm y)) y • s.val i y) (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch)
    (native_smul_smooth (dim:=m) (rank:=q) (V:=InitialFibre x d S hS hAb anchor)
      (fun y=>g ((C i).symm y)) (s.val i)
      (chartMap J I D C F.symm j i).source hrho hs)
    (inverse_chart_read x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch i j)
    order z hz
  rw [←he,nativeJetEnergy_eq_jetEnergy]
  exact scalar_mul_jet_energy_bound (P026LC.nativeLC (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin i)
    (0 : NativeE m→NativeE m→L[ℝ](InitialFibre x d S hS hAb anchor)→L[ℝ](InitialFibre x d S hS hAb anchor)) ((chartMap J I D C F.symm j i)).open_source
    ((P026LC.nativeLC_smooth (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin i).mono (fun _ h=>h.1)) contDiffOn_const
    (fun y=>g ((C i).symm y)) (s.val i) hrho hs order z hz (Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin i z) B0 hB0 hb

theorem zero_outside (order : ℕ) (j : κ) (z : NativeE m) (hz : z∈(D j).target)
    (hp : (D j).symm z∉F.source) : nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) gout) gout (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) order j z=0 := by
  let U := (D j).target∩(D j).symm⁻¹' (tsupport f)ᶜ
  have hU : IsOpen U := (D j).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (D j).open_target (isClosed_tsupport f).isOpen_compl
  have hzero : ∀y∈U,(pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch).val j y=0 := by
    intro y hy
    rw [pairedCore_read,family_read x d S hS hAb anchor I J C covers D F s f j y hy.1]
    apply ContinuousMultilinearMap.ext
    intro v
    change f ((D j).symm y) • _=(0 : InitialFibre x d S hS hAb anchor)
    rw [image_eq_zero_of_notMem_tsupport hy.2]
    exact zero_smul ℝ _
  rw [nativeJetEnergy_eq_jetEnergy]
  exact P043GlobalLocalEnergyTools.energy_zero_on_open _ _ ((pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch).val j) hU hzero order _ z
    ⟨hz,fun h=>hp (hf h)⟩

#print axioms inverse_chart_read
#print axioms local_bound
#print axioms zero_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialCopyEnergy
