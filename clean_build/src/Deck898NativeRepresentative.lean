import Deck898TangentGerm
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
def Deck898Germ (f:E→M) (q:M→E) (D:M→M) (x:E):Prop :=
 let R:=q ∘ D ∘ f
 ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ R x ∧
 (f ∘ R)=ᶠ[𝓝 x](D ∘ f) ∧
 (mfderiv 𝓘(ℝ,E) I f (R x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) R x)=
 (tangentSpaceCast I (D (f x)) (f (R x))).toContinuousLinearMap.comp
 ((mfderiv I I D (f x)).comp (mfderiv 𝓘(ℝ,E) I f x))

theorem deck898_native895_representative
 (es:Coord 4≃L[ℝ]E) (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (j:OpenPartialHomeomorph (Coord 4) M)
 (A:Set (Coord 4)) (oA:IsOpen A) (sub:A⊆P.source) (maps:MapsTo P A j.source)
 (sp:ContDiffOn ℝ ∞ P A) (sip:ContDiffOn ℝ ∞ P.symm (P '' A))
 (sj:ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ j j.source)
 (sij:ContMDiffOn I 𝓘(ℝ,Coord 4) ∞ j.symm j.target)
 (D:M→M) (sd:ContMDiff I I ∞ D)
 (x:E) (hx:x∈es '' A) (ht:D (native895Forward es P j x)∈j '' (P '' A)):
 Deck898Germ I (native895Forward es P j) (native895Inverse es P j) D x := by
 obtain ⟨sf,sq⟩:=native895_smooth_readback I es P j A oA sub maps sp sip sj sij
 have dm:=native895_domains_and_inverse es P j A oA sub maps
 exact deck898_local_inverse_representative I _ _ D _ _ dm.1 dm.2.1 sf sq sd
   dm.2.2.2.1 dm.2.2.2.2.2 x hx ht
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
