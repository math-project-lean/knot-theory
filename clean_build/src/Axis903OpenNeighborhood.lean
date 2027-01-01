import Axis903JointGate
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {E F H M:Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] (I:ModelWithCorners ℝ F H)
 [TopologicalSpace M] [ChartedSpace H M]
theorem axis903_fixed_native_neighborhood
 (es:Coord 4≃L[ℝ]E) (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (j:OpenPartialHomeomorph (Coord 4) M)
 (A:Set (Coord 4)) (oA:IsOpen A) (sub:A⊆P.source) (maps:MapsTo P A j.source)
 (sp:ContDiffOn ℝ ∞ P A) (sip:ContDiffOn ℝ ∞ P.symm (P '' A))
 (sj:ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ j j.source)
 (sij:ContMDiffOn I 𝓘(ℝ,Coord 4) ∞ j.symm j.target)
 (D:M→M) (sd:ContMDiff I I ∞ D)
 (u:Coord 4) (hu:u∈A)
 (fixed:D (native895Forward es P j (es u))=native895Forward es P j (es u)):
 ∃A':Set (Coord 4),IsOpen A' ∧ u∈A' ∧ A'⊆A ∧
 ∀v∈A',D (native895Forward es P j (es v))∈j '' (P '' A) ∧
 Deck898Germ I (native895Forward es P j) (native895Inverse es P j) D (es v) := by
 let f:=native895Forward es P j
 let T:=j '' (P '' A)
 have dm:=native895_domains_and_inverse es P j A oA sub maps
 have sf:ContMDiffOn 𝓘(ℝ,E) I ∞ f (es '' A):=
   (native895_smooth_readback I es P j A oA sub maps sp sip sj sij).1
 have fx:ContinuousAt f (es u):=(sf.contMDiffAt (dm.1.mem_nhds ⟨u,hu,rfl⟩)).continuousAt
 have mt:D (f (es u))∈T:=by rw [fixed];exact dm.2.2.1 ⟨u,hu,rfl⟩
 have near:(D ∘ f) ⁻¹' T∈𝓝 (es u):=
   ((sd.continuous.continuousAt).comp fx).preimage_mem_nhds (dm.2.1.mem_nhds mt)
 obtain ⟨V,vs,oV,uv⟩:=mem_nhds_iff.mp near
 refine ⟨es ⁻¹' V ∩ A,(oV.preimage es.continuous).inter oA,⟨uv,hu⟩,
   fun _ h=>h.2,?_⟩
 intro v hv
 have target:D (f (es v))∈T:=vs hv.1
 exact ⟨target,deck898_native895_representative I es P j A oA sub maps sp sip sj sij
   D sd (es v) ⟨v,hv.2,rfl⟩ target⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
