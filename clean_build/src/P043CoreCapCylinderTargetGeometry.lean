import P043CoreCapCylinderTargetTransport

/-! The actual cap-to-cylinder positive transition supplies its inverse
chart isometry for the forward target pullback. Only a local coordinate
inverse is used, not an inverse theorem for the P049 target operator. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTargetGeometry
open P037NativeAtlas P043RotationPartialCopy P043CoreCapCylinderTargetTransport
universe v w r w' r'
variable {M N ι κ : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  (gin : NativeMetricData (ofDiffeomorphicCover I C covers))
  (gout : NativeMetricData (ofDiffeomorphicCover J D newcovers))

def PositivePairs : Prop := ∀p∈F.source,
  ∃(i : ι) (j : κ) (T : NativeE 4≃L[ℝ]NativeE 4),
    p∈(D j).source ∧ F p∈(C i).source ∧
    fderiv ℝ (chartMap J I D C F.symm j i) (C i (F p))=T.toContinuousLinearMap ∧
    (∀v w,gout.tensor j (D j p) (T v) (T w)=gin.tensor i (C i (F p)) v w) ∧
    0<T.toLinearMap.det

variable (pairs : PositivePairs I J C covers D newcovers F gin gout)

include pairs in
theorem matched (f : N→ℝ) (hf : tsupport f⊆F.source) :
    Matched I J C covers D newcovers F f gin gout := by
  intro p hfp
  have hp : p∈F.source := hf (subset_tsupport _ hfp)
  obtain ⟨i,j,T,hj,hi,hder,hmetric,hpos⟩ := pairs p hp
  let R := chartMap J I D C F.symm j i
  have hR : C i (F p)∈R.source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm (C i (F p))∈F.target ∧
      F.symm ((C i).symm (C i (F p)))∈(D j).source
    exact (congrArg (fun q : M=>q∈F.target ∧ F.symm q∈(D j).source)
      ((C i).left_inv hi)).mpr ⟨F.map_source hp,
        (congrArg (fun q : N=>q∈(D j).source) (F.left_inv hp)).mpr hj⟩
  have hv : R (C i (F p))=D j p := by
    change D j (F.symm ((C i).symm (C i (F p))))=D j p
    exact (congrArg (fun q : M=>D j (F.symm q)) ((C i).left_inv hi)).trans
      (congrArg (fun q : N=>D j q) (F.left_inv hp))
  have he : (chartMap I J C D F i j : NativeE 4→NativeE 4)=R.symm := rfl
  have hd := P043CoreCapCylinderPositiveHodge.inverse_derivative R T (C i (F p)) hR hder
  rw [hv] at hd
  refine ⟨i,j,T.symm,hj,hi,?_,?_,P043CoreCapCylinderPositiveHodge.inverse_positive T hpos⟩
  · rw [he]
    exact hd
  · intro v w
    have hh := hmetric (T.symm v) (T.symm w)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh.symm

#print axioms matched
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderTargetGeometry
