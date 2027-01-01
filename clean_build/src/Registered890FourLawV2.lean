import Registered890RegularV2
import Actual885FourPhysicalGermsV2
import Inverse885OpenChartV2
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical GC05 GC06
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
/-- On the original partial seam P, compare ORIGINAL squared physical-distance
functions, in the original frames. Every requested open target neighborhood is
permitted, so the four points are actually arbitrarily near the center. -/
def Four890PhysicalCoordinates {M:Type*} [TopologicalSpace M]
 (j:OpenPartialHomeomorph (Coord 4) M) (div:Set M)
 (P:OpenPartialHomeomorph (Coord 4) (Coord 4)) (F G:Coord 4→Coord 4→ℝ)
 (A:Set (Coord 4)) (u:Coord 4):Prop:=
 IsOpen A ∧ u∈A ∧ A⊆P.source ∧
 ContDiffOn ℝ ∞ (P:Coord 4→Coord 4) A ∧ ContDiffOn ℝ ∞ (P.symm:Coord 4→Coord 4) (P '' A) ∧
 ∀ N:Set (Coord 4),IsOpen N→P u∈N→
 ∃ (a:Fin 4→Coord 4) (H:OpenPartialHomeomorph (Coord 4) (Coord 4)) (Z V:Set (Coord 4)),
 (∀i,a i∈N ∧ a i∈P '' A ∧ j (a i)∉div) ∧
 LinearIndependent ℝ (fun i=>fderiv ℝ (G (a i)) (P u)) ∧
 IsOpen Z ∧ P u∈Z ∧ Z⊆H.source ∧ ContDiffOn ℝ ∞ (H:Coord 4→Coord 4) Z ∧
 IsOpen V ∧ H (P u)∈V ∧ V⊆H '' Z ∧ ContDiffOn ℝ ∞ (H.symm:Coord 4→Coord 4) V ∧
 (∀z∈P '' A,H z=fun i=>G (a i) z) ∧ (∀z∈A,H (P z)=fun i=>F (P.symm (a i)) z)

theorem registered890_actual_four_metric
 {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
 {a:axisPlane} {r δ:ℝ} {hd:δ≤r} {U₀ W₀:Set M}
 {E₀:punctBox (a:=a) (R:=r) ≃ₜ U₀} {F₀:punctBox (a:=a) (R:=δ) ≃ₜ W₀}
 {L:axisBox a δ→M} {K:M→N} {div:Set N}
 (inv:Original829InverseData hd U₀ W₀ E₀ F₀ L K div) (emb:IsOpenEmbedding (K ∘ L))
 (q₀:axisBox a δ) (s:axisBox a δ→Coord 4) (hs:IsOpenEmbedding s)
 (j:OpenPartialHomeomorph (Coord 4) N) (P T:MetricCoeff 4) (U O:Set (Coord 4))
 (oU:IsOpen U) (oO:IsOpen O)
 (sP:∀i k,ContDiffOn ℝ ∞ (fun y=>P y i k) U) (pP:∀y∈U,(P y).PosDef)
 (sT:∀i k,ContDiffOn ℝ ∞ (fun y=>T y i k) O) (pT:∀y∈O,(T y).PosDef)
 (F G:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) (oA:IsOpen A) (ua:s q₀∈A)
 (aU:A⊆U):
 let E:=coordinate880Partial q₀ s hs (K ∘ L) emb j
 A⊆E.source → MapsTo E A O →
 (∀a∈A,∀w∈A,intrinsicBoxDistance T O (E a) (E w)=intrinsicBoxDistance P U a w) →
 (∀a∈A,∀b∈A,F a b=(intrinsicBoxDistance P U a b)^2) →
 (∀a∈E '' A,∀b∈E '' A,G a b=(intrinsicBoxDistance T O a b)^2) →
 Four890PhysicalCoordinates j div E F G A (s q₀) := by
 intro E As into eq f g
 obtain ⟨R,oR,dR,hR⟩:=registered890_same_chart_offaxis inv emb q₀ s hs j A oA As
 obtain ⟨sm,si⟩:=map883_GC_isometry_smooth_on P T U O oU oO sP pP sT pT E A oA As aU into eq
 refine ⟨oA,ua,As,sm,si,?_⟩
 intro D oD cD
 obtain ⟨anchors,H,Z,good,li,_,oZ,cZ,sub,smh,invh,dist,comp,_,_⟩:=
  four885_physical_packet P T U O oU oO sP pP sT pT E A oA As aU into eq F G f g (s q₀) ua D R oD cD oR dR
 obtain ⟨V,oV,cV,vs,siH⟩:=inverse885_open_smooth H Z (E (s q₀)) oZ cZ sub smh invh
 exact ⟨anchors,H,Z,V,fun i=>⟨(good i).1.1.2,(good i).2,hR _ ⟨(good i).2,(good i).1.2⟩⟩,
   li,oZ,cZ,sub,smh,oV,cV,vs,siH,dist,comp⟩
#print axioms registered890_actual_four_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
