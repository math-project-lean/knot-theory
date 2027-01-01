import Physical701HistoricalGG02TrueOutgoingCapEscape
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def ambientIntrinsic (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : Set M) (a b : M) : ENNReal := ⨅ l : {j : ℝ // ambientPathLength I G U a b j},ENNReal.ofReal l.val

theorem ambientDistanceCutoff {G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ}
    {U : Set M} {eps : ℝ} {a b : M}
    (localizes : ∀ l,ambientPathLength I G univ a b l → l<eps → ambientPathLength I G U a b l) :
    min (ambientIntrinsic I G univ a b) (ENNReal.ofReal eps)=min (ambientIntrinsic I G U a b) (ENNReal.ofReal eps) ∧
    (ambientIntrinsic I G univ a b < ENNReal.ofReal eps → ambientIntrinsic I G univ a b=ambientIntrinsic I G U a b) := by
  let X := ambientIntrinsic I G univ a b
  let Y := ambientIntrinsic I G U a b
  let k := ENNReal.ofReal eps
  have xy : X≤Y := by
    apply le_iInf; intro l
    exact iInf_le (fun j : {t : ℝ // ambientPathLength I G univ a b t}=>ENNReal.ofReal j.val)
      ⟨l.val,ambientPathLength_mono I (subset_univ U) l.property⟩
  have cut : min Y k≤X := by
    apply le_iInf; intro l
    by_cases small : l.val<eps
    · exact (min_le_left Y k).trans (iInf_le (fun j : {t : ℝ // ambientPathLength I G U a b t}=>ENNReal.ofReal j.val)
        ⟨l.val,localizes _ l.property small⟩)
    · exact (min_le_right Y k).trans (ENNReal.ofReal_le_ofReal (le_of_not_gt small))
  have eq : min X k=min Y k := le_antisymm (min_le_min_right k xy) (le_min cut (min_le_right _ _))
  refine ⟨eq,?_⟩
  intro small
  change X<k at small
  change X=Y
  have hy : Y<k := by
    by_contra bad
    rw [min_eq_right (le_of_not_gt bad),min_eq_left small.le] at eq
    exact small.ne eq
  simpa [min_eq_left small.le,min_eq_left hy.le] using eq
#print axioms ambientDistanceCutoff

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem trueOutgoingFullCapLocalDistance (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ z,∀ v : TangentSpace (𝓡∂ 4) z,v≠0 → 0<g z v v) →
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ (p : CapFilledCarrier x d n) (U : Set (CapFilledCarrier x d n)), IsOpen U → p∈U →
      ∃ V : Set (CapFilledCarrier x d n), IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧ ∀ a∈V,∀ b,
      let X := ambientIntrinsic (𝓡∂ 4) g univ a b
      let Y := ambientIntrinsic (𝓡∂ 4) g U a b
      min X (ENNReal.ofReal eps)=min Y (ENNReal.ofReal eps) ∧ (X<ENNReal.ofReal eps → X=Y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro pos sm p U op hp
  obtain ⟨V,ov,hv,sub,eps,he,bar⟩ := trueOutgoingCapEscape x d n hn g pos sm p U op hp
  exact ⟨V,ov,hv,sub,eps,he,fun a ha b=>ambientDistanceCutoff (𝓡∂ 4) (bar a ha b)⟩
#print axioms trueOutgoingFullCapLocalDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
