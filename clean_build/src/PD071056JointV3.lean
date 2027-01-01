import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Manifold CategoryTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open GC02 GC03 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
/- A genuine original GC11 finite refinement supplies a compact cofinal hull
inside the specified open window. No chosen compact pieces are new inputs. -/
omit [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace Y] [T2Space Y] in
theorem original_compact_hull {m : ℕ} (L : E ≃L[ℝ] Coord m)
    (G : FibreTensor (M:=Y) 𝓘(ℝ,E)) (F N collar : Set Y) (height : Y → ℝ)
    (R : Y → E →L[ℝ] E) (sgn : Y → Y → ℝ)
    (H : GC11Data L G F N collar height R sgn)
    (K O : Set Y) (hK : IsCompact K) (kF : K ⊆ F)
    (hO : IsOpen O) (kO : K ⊆ O) :
    ∃ C : Set Y, IsCompact C ∧ K ⊆ interior C ∧ C ⊆ O := by
  obtain ⟨P,a,fit,cov,cp,_⟩ := H.finite_closed_common_signed K hK kF
    (fun _ => O) (fun _ => O) (fun _ => hO) (fun _ => hO)
    (fun p => ⟨kO p.property,kO p.property⟩)
  refine ⟨⋃ p ∈ a,(P p).carrier,cp,cov,?_⟩
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  obtain ⟨_,hz⟩ := mem_iUnion.mp hp
  exact ((fit p).2 hz).1

/-- Same original public relative cap packet in the joint graph. -/
theorem original_public (Z : TopCat.{0}) (A B : Set Z) (hA : IsOpen A) (hB : IsOpen B) :
    PD03Reentry1024.UnionCapCertificate SC20.actual PD01Data.actual PD02Data.actual Z A B hA hB :=
  PD03Data.actual.pair Z A B hA hB
#print axioms original_compact_hull
#print axioms original_public
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
