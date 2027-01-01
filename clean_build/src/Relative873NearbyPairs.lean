import Relative819SmallDiameter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [TopologicalSpace H] (I:ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
 [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]

omit [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem relative873_domain_antitone
 (G:∀q:M,TangentSpace I q→L[ℝ] TangentSpace I q→L[ℝ]ℝ)
 {U B:Set M} (h:U⊆B) (a b:M) : ambientIntrinsic I G B a b ≤ ambientIntrinsic I G U a b := by
 apply le_iInf
 intro l
 exact iInf_le_of_le ⟨l.val,ambientPathLength_mono I h l.property⟩ le_rfl

theorem relative873_nearby_all_pairs
 (G:∀q:M,TangentSpace I q→L[ℝ] TangentSpace I q→L[ℝ]ℝ)
 (pos:∀q v,v≠0→0<G q v v)
 (cg:Continuous (fun z:TangentBundle I M=>G z.proj z.2 z.2))
 (p:M) (U:Set M) (op:IsOpen U) (hp:p∈U) :
 ∃V:Set M,IsOpen V ∧ p∈V ∧ V⊆U ∧
 ∀B:Set M,U⊆B→∀a∈V,∀b∈V,
 ambientIntrinsic I G B a b=ambientIntrinsic I G U a b ∧
 ambientIntrinsic I G univ a b=ambientIntrinsic I G U a b := by
 obtain ⟨A,oa,pa,au,eps,he,escape⟩:=locallyCompactManifoldActualEscape I G pos cg p U op hp
 obtain ⟨T,ot,pt,small⟩:=boundaryPhysicalSmallDiameter I G cg p eps he
 refine ⟨A∩T,oa.inter ot,⟨pa,pt⟩,fun _ h=>au h.1,?_⟩
 intro B ub a ha b hb
 have eq:= (ambientDistanceCutoff I (escape a ha.1 b)).2 (small a ha.2 b hb.2)
 refine ⟨le_antisymm (relative873_domain_antitone I G ub a b) ?_,eq⟩
 exact eq.symm.trans_le (relative873_domain_antitone I G (subset_univ B) a b)
#print axioms relative873_nearby_all_pairs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
