import Incoming715LocalEscape
import Physical707BoundarySmallDiameter
import FullCapIntrinsicMetricLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem dense719_relative_shortPath
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (A : Set M) (dense : Dense A) (U : Set M) (op : IsOpen U)
    (q : M) (hq : q∈U) (ε : ℝ) (he : 0<ε) :
    ∃ y∈U, y∈A ∧ ∃ l : ℝ,0≤l ∧ l<ε ∧
      ambientPathLength I G U q y l ∧ ambientPathLength I G U y q l := by
  obtain ⟨V,ov,qv,vs,R,hr,localize⟩ := locallyCompactManifoldActualEscape I G pos cg q U op hq
  obtain ⟨W,ow,qw,small⟩ := boundaryPhysicalSmallDiameter I G cg q (min R ε) (lt_min hr he)
  obtain ⟨y,ya,yvw⟩ := dense.exists_mem_open (ov.inter ow) ⟨q,qv,qw⟩
  have short := small q qw y yvw.2
  obtain ⟨l,hl⟩ := iInf_lt_iff.mp short
  have lr : l.val<min R ε := (ENNReal.ofReal_lt_ofReal_iff (lt_min hr he)).mp hl
  have leg := localize q qv y l.val l.property (lr.trans_le (min_le_left _ _))
  exact ⟨y,vs yvw.1,ya,l.val,ambientPathLength_nonneg I l.property,
    lr.trans_le (min_le_right _ _),leg,ambientPathLength_reverse I G U leg⟩
#print axioms dense719_relative_shortPath
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
