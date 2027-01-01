import Positive991Inverse
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
open GC03 GG02.Reentry983 GG02.Reentry990 GG02.Reentry991
theorem positive992_partial (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (op:IsOpen A) (c:Coord 4) (mem:c∈A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (bw:ContDiffOn ℝ ∞ P.symm (P '' A))
    (ws wt:ℝ) (cal:0<wt*(fderiv ℝ P c).det/ws):
    ∃(V:Set (Coord 4)) (oV:IsOpen V),c∈V ∧ V⊆A ∧
      let Q:=coordinate990Partial P ws wt V oV
      axis953Frame ws c∈Q.source ∧ Q (axis953Frame ws c)=axis953Frame wt (P c) ∧
      ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
      (∀u∈Q.source,0<(fderiv ℝ Q u).det) ∧ (∀v∈Q.target,0<(fderiv ℝ Q.symm v).det) := by
  obtain ⟨V,oV,cV,sV,_,pos⟩:=normalized990_positive_neighborhood P A op c mem sub fw ws wt cal
  have sm:=coordinate990_smooth P ws wt A V oV sV fw bw
  have positive:=coordinate990_positive P ws wt V oV pos
  refine ⟨V,oV,cV,sV,?_,coordinate990_apply P ws wt V oV c,sm.1,sm.2,positive,?_⟩
  · exact (coordinate990_source P ws wt V oV c).mpr ⟨cV,sub mem⟩
  · exact positive991_inverse _ sm.1 sm.2 positive
#print axioms positive992_partial
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
