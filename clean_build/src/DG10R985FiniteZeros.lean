import DG10R984SameFamily
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R985
open KnotHolonomy.Dots.SharedGeometry
/-- The actual inverse-function theorem isolates every point of a compact
regular fibre; compactness then supplies a finite subcover. -/
theorem compact_regular_fiber_finite
 (f:E4→E4) (V Z:Set E4) (hV:IsOpen V) (hZ:IsCompact Z) (hZV:Z⊆V)
 (c:E4) (hc:∀z∈Z,f z=c) (hf:ContDiffOn ℝ 1 f V)
 (hreg:∀z∈Z,Function.Bijective (fderiv ℝ f z)) : Z.Finite := by
 classical
 have hlocal (z:Z) : ∃U:Set E4, IsOpen U ∧ z.val∈U ∧ ∀y∈Z,y∈U→y=z.val := by
   have hs:ContDiffAt ℝ 1 f z.val:=hf.contDiffAt (hV.mem_nhds (hZV z.property))
   let A:E4≃L[ℝ]E4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z.val)
     (LinearMap.ker_eq_bot.mpr (hreg z z.property).1)
     (LinearMap.range_eq_top.mpr (hreg z z.property).2)
   have hd:HasFDerivAt f (A:E4→L[ℝ]E4) z.val := (hs.differentiableAt (by norm_num)).hasFDerivAt
   let e:=hs.toOpenPartialHomeomorph f hd (by norm_num)
   have he:z.val∈e.source:=hs.mem_toOpenPartialHomeomorph_source hd (by norm_num)
   refine ⟨e.source,e.open_source,he,?_⟩
   intro y hy hyU
   apply e.injOn hyU he
   rw [hs.toOpenPartialHomeomorph_coe hd (by norm_num)]
   exact (hc y hy).trans (hc z z.property).symm
 choose U hU hz huniq using hlocal
 obtain ⟨T,hcover⟩:=hZ.elim_finite_subcover U hU
   (fun z hz'=>mem_iUnion.mpr ⟨⟨z,hz'⟩,hz ⟨z,hz'⟩⟩)
 apply (T.finite_toSet.image (fun z:Z=>z.val)).subset
 intro z hz'
 obtain ⟨q,hq,hzq⟩:=mem_iUnion₂.mp (hcover hz')
 exact ⟨q,hq,(huniq q z hz' hzq).symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R985
