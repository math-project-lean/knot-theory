import Physical701HistoricalR013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem ambientPathLength_endpoints {G} {U : Set M} {a b : M} {l : ℝ}
    (h : ambientPathLength I G U a b l) : a∈U ∧ b∈U := by
  induction h with
  | leg α sm ins => exact ⟨ins (by simp),ins (by simp)⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem ambientIntrinsic_exit_lower_bound
    {G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ}
    {U : Set M} {a b : M} {eps : ℝ}
    (localizes : ∀ l,ambientPathLength I G univ a b l → l<eps → ambientPathLength I G U a b l)
    (outside : b∉U) :
    ENNReal.ofReal eps ≤ ambientIntrinsic I G univ a b := by
  apply le_iInf
  intro l
  apply ENNReal.ofReal_le_ofReal
  by_contra bad
  exact outside (ambientPathLength_endpoints I (localizes l.val l.property (lt_of_not_ge bad))).2

variable [CompactSpace M] [T2Space M]
theorem compactPhysicalIntrinsic_separation
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (p : M) (U : Set M) (op : IsOpen U) (hp : p∈U) :
    ∃ V : Set M, IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b, b∉U → ENNReal.ofReal eps ≤ ambientIntrinsic I G univ a b := by
  obtain ⟨V,ov,pv,vu,eps,he,h⟩ := compactManifoldActualEscape I G pos cg p U op hp
  exact ⟨V,ov,pv,vu,eps,he,fun a ha b hb=>ambientIntrinsic_exit_lower_bound I (h a ha b) hb⟩

theorem compactPhysicalIntrinsic_pos
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    {a b : M} (ne : a≠b) : 0 < ambientIntrinsic I G univ a b := by
  obtain ⟨V,ov,av,vu,eps,he,h⟩ := compactPhysicalIntrinsic_separation I G pos cg a {b}ᶜ
    isClosed_singleton.isOpen_compl (by simpa using ne)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr he) (h a av b (by simp))

#print axioms ambientPathLength_endpoints
#print axioms ambientIntrinsic_exit_lower_bound
#print axioms compactPhysicalIntrinsic_separation
#print axioms compactPhysicalIntrinsic_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
theorem trueOutgoingFullCapIntrinsicPositive
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ z,∀ v : TangentSpace (𝓡∂ 4) z,v≠0 → 0<g z v v) →
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ a b : CapFilledCarrier x d n,a≠b → 0<ambientIntrinsic (𝓡∂ 4) g univ a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  intro pos sm a b ne
  exact compactPhysicalIntrinsic_pos (𝓡∂ 4) g pos sm.continuous ne
#print axioms trueOutgoingFullCapIntrinsicPositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
