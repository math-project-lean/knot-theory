import P043GlobalPartialCopyEnergy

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialCopyPointEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationPartialCopy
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

variable
  (gin : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) I C covers))
  (gout : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) J D newcovers))

/-- Actual open-chart metric comparisons at every point of a posting. -/
def MetricPairs : Prop :=
  ∀p∈F.source,∃i j,p∈(D j).source ∧ F p∈(C i).source ∧
    ∀z∈(chartMap J I D C F.symm j i).source,∀v w,
      gout.tensor j (chartMap J I D C F.symm j i z)
        (fderiv ℝ (chartMap J I D C F.symm j i) z v)
        (fderiv ℝ (chartMap J I D C F.symm j i) z w)=gin.tensor i z v w

include gin gout in
theorem metricPairs_symm (h : MetricPairs I J C covers D newcovers F gin gout) :
    MetricPairs J I D newcovers C covers F.symm gout gin := by
  intro p hp
  obtain ⟨i,j,hj,hi,hm⟩ := h (F.symm p) (F.map_target hp)
  have hFp : F (F.symm p)=p := F.right_inv hp
  rw [hFp] at hi
  refine ⟨j,i,hi,hj,?_⟩
  intro z hz v w
  have hz' : z∈(chartMap J I D C F.symm j i).target :=
    ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  exact P043GlobalPartialCopyEnergy.metric_inverse (m:=m) I J C covers D newcovers F gin gout i j hm z hz' v w

variable (ea : M→ℝ) (eb : N→ℝ) (order : ℕ)
  (ha : ∀i z,z∈(C i).target→ea ((C i).symm z)=
    nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) I C covers) gin) gin s order i z)
  (hb : ∀j z,z∈(D j).target→eb ((D j).symm z)=
    nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) J D newcovers) gout) gout (pairedCore x d S hS hAb anchor I J C covers D newcovers F s f g hfs hf hg hmatch) order j z)

include hgs ha hb in
theorem point_bound (hpairs : MetricPairs I J C covers D newcovers F gin gout)
    (B0 : ℝ) (hB0 : 0≤B0)
    (hjets : ∀k≤order,∀i z,z∈(C i).target→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin i z)
        (P043NativeScalarJets.field (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) gin g k i z)≤B0)
    (p : N) (hp : p∈F.source) : eb p≤(multiplierBudget m q order B0)^2*ea (F p) := by
  obtain ⟨i,j,hj,hi,hm⟩ := hpairs p hp
  let R := chartMap J I D C F.symm j i
  let z := C i (F p)
  have hCi : (C i).symm (C i (F p))=F p := (C i).left_inv hi
  have hFleft : F.symm (F p)=p := F.left_inv hp
  have hDj : (D j).symm (D j p)=p := (D j).left_inv hj
  have hz : z∈R.source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm (C i (F p))∈F.target ∧ F.symm ((C i).symm (C i (F p)))∈(D j).source
    rw [hCi,hFleft]
    exact ⟨F.map_source hp,hj⟩
  have hv : R z=D j p := by
    change D j (F.symm ((C i).symm (C i (F p))))=D j p
    rw [hCi,hFleft]
  have heA := ha i z ((C i).map_source hi)
  have heB := hb j (D j p) ((D j).map_source hj)
  change ea ((C i).symm (C i (F p)))=_ at heA
  rw [hCi] at heA
  rw [hDj] at heB
  rw [heA,heB]
  have H := P043GlobalPartialCopyEnergy.local_bound (m:=m) x d S hS hAb anchor I J C covers D newcovers F
    s f g hgs hfs hf hg hmatch gin gout i j hm order z hz B0 hB0
    (fun k hk=>hjets k hk i z hz.1)
  rwa [hv] at H

include hb in
theorem energy_zero (p : N) (hp : p∉F.source) : eb p=0 := by
  obtain ⟨j,hj⟩ := newcovers p
  have H := hb j (D j p) ((D j).map_source hj)
  have hDj : (D j).symm (D j p)=p := (D j).left_inv hj
  rw [hDj] at H
  rw [H]
  exact P043GlobalPartialCopyEnergy.zero_outside (m:=m) x d S hS hAb anchor I J C covers D newcovers F
    s f g hfs hf hg hmatch gout order j (D j p) ((D j).map_source hj)
    (by simpa only [hDj] using hp)

#print axioms metricPairs_symm
#print axioms point_bound
#print axioms energy_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPartialCopyPointEnergy
