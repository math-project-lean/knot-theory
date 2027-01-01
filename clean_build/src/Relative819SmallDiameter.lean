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
theorem relative819_small_diameter
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (F : Set M) (op : IsOpen F) (q : M) (hq : q∈F) (ε : ℝ) (he : 0<ε) :
    ∃ U : Set M,IsOpen U ∧ q∈U ∧ U⊆F ∧
      ∀ a∈U,∀ b∈U,ambientIntrinsic I G F a b<ENNReal.ofReal ε := by
  obtain ⟨V,ov,qv,vs,R,hr,localize⟩ := locallyCompactManifoldActualEscape I G pos cg q F op hq
  obtain ⟨W,ow,qw,small⟩ := boundaryPhysicalSmallDiameter I G cg q (min R ε) (lt_min hr he)
  refine ⟨V∩W,ov.inter ow,⟨qv,qw⟩,fun _ h=>vs h.1,?_⟩
  intro a ha b hb
  obtain ⟨l,hl⟩ := iInf_lt_iff.mp (small a ha.2 b hb.2)
  have lr : l.val<min R ε := (ENNReal.ofReal_lt_ofReal_iff (lt_min hr he)).mp hl
  have path := localize a ha.1 b l.val l.property (lr.trans_le (min_le_left _ _))
  exact (iInf_le_of_le ⟨l.val,path⟩ le_rfl).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff he).mpr (lr.trans_le (min_le_right _ _)))
#print axioms relative819_small_diameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
