import DG10R984SameFamily
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.Dots.SharedGeometry
theorem compact_chartwise_regular_fiber_finite
 {X:Type*} [TopologicalSpace X] (Z:Set X) (hZ:IsCompact Z)
 (hgerm:∀z∈Z,∃e:OpenPartialHomeomorph X E4,z∈e.source ∧
   ∃f:E4→E4,ContDiffAt ℝ 1 f (e z) ∧ Function.Bijective (fderiv ℝ f (e z)) ∧
   ∀y∈Z,y∈e.source→f (e y)=f (e z)) : Z.Finite := by
 classical
 have hlocal (z:Z):∃U:Set X,IsOpen U ∧ z.val∈U ∧ ∀y∈Z,y∈U→y=z.val := by
   obtain ⟨e,he,f,hf,hreg,hvalues⟩:=hgerm z.val z.property
   let A:E4≃L[ℝ]E4:=ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e z.val))
     (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
   have hd:HasFDerivAt f (A:E4→L[ℝ]E4) (e z.val):=(hf.differentiableAt (by norm_num)).hasFDerivAt
   let q:=hf.toOpenPartialHomeomorph f hd (by norm_num)
   have hq:e z.val∈q.source:=hf.mem_toOpenPartialHomeomorph_source hd (by norm_num)
   refine ⟨e.source ∩ e ⁻¹' q.source,e.isOpen_inter_preimage q.open_source,⟨he,hq⟩,?_⟩
   intro y hy hyU
   apply e.injOn hyU.1 he
   apply q.injOn hyU.2 hq
   rw [hf.toOpenPartialHomeomorph_coe hd (by norm_num)]
   exact hvalues y hy hyU.1
 choose U hU hz huniq using hlocal
 obtain ⟨T,hcover⟩:=hZ.elim_finite_subcover U hU
   (fun z hz'=>mem_iUnion.mpr ⟨⟨z,hz'⟩,hz ⟨z,hz'⟩⟩)
 apply (T.finite_toSet.image (fun z:Z=>z.val)).subset
 intro z hz'
 obtain ⟨q,hq,hzq⟩:=mem_iUnion₂.mp (hcover hz')
 exact ⟨q,hq,(huniq q z hz' hzq).symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
