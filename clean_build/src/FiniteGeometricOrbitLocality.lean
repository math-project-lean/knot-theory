import OriginalJointPhysicalSmallWindow
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]

theorem physicalFiniteOrbit_localEqualsUnrestricted
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (n:ℕ) (hn:0<n) (D:M→M) (p:M) (W:Set M) (ow:IsOpen W) (pw:p∈W) :
    ∃ B:Set M,IsOpen B ∧ p∈B ∧ B⊆W ∧
      ∀ a∈B,∀ b∈B,finiteDeckDistance n D (ambientIntrinsic I G W) a b =
        finiteDeckDistance n D (ambientIntrinsic I G univ) a b := by
  obtain ⟨L,ol,pl,sl,eps,he,cut⟩:=locallyCompactManifoldActualEscape I G pos cg p W ow pw
  obtain ⟨K,ok,pk,sm⟩:=boundaryPhysicalSmallDiameter I G cg p eps he
  refine ⟨L∩K,ol.inter ok,⟨pl,pk⟩,inter_subset_left.trans sl,?_⟩
  intro a ha b hb
  let F:=ambientIntrinsic I G univ
  let R:=ambientIntrinsic I G W
  have mono (s t:M):F s t≤R s t := by
    apply le_iInf
    intro v
    exact iInf_le (fun j:{l:ℝ // ambientPathLength I G univ s t l}=>ENNReal.ofReal j.val)
      ⟨v.val,ambientPathLength_mono I (subset_univ W) v.property⟩
  have le0:finiteDeckDistance n D F a b≤F a b:=by
    simpa only [finiteDeckDistance,Function.iterate_zero_apply] using
      (iInf_le (fun j:Fin n=>F a (D^[j.val] b)) ⟨0,hn⟩)
  obtain ⟨j,hj⟩:=finiteDeckDistance_attained n hn D F a b
  obtain ⟨k,hk⟩:=finiteDeckDistance_attained n hn D R a b
  have small:F a (D^[j.val] b)<ENNReal.ofReal eps:=hj ▸ le0.trans_lt (sm a ha.2 b hb.2)
  have eq: F a (D^[j.val] b)=R a (D^[j.val] b) :=
    (ambientDistanceCutoff I (cut a ha.1 (D^[j.val] b))).2 small
  apply le_antisymm
  · rw [hj,eq]
    exact iInf_le _ j
  · rw [hk]
    exact (iInf_le (fun l:Fin n=>F a (D^[l.val] b)) k).trans (mono _ _)
#print axioms physicalFiniteOrbit_localEqualsUnrestricted
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
