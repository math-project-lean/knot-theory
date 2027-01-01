import Physical701HistoricalR013
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem truePathInfimum_eq_of_endpointApprox
    (G : ∀ x : M,TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (P U : Set M) (sub : P⊆U) (a b : M)
    (approx : ∀ l,ambientPathLength I G U a b l → ∀ ε : ℝ, 0<ε →
      ∃ j,ambientPathLength I G P a b j ∧ j<l+ε) :
    ambientIntrinsic I G P a b=ambientIntrinsic I G U a b := by
  apply le_antisymm
  · apply le_iInf
    intro l
    by_contra! h
    obtain ⟨q,lh,hq⟩ := exists_between h
    have qne : q≠⊤ := (lt_top_of_lt hq).ne
    have qpos : 0<q.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le lh)) qne
    have lr : l.val<q.toReal := by
      rw [←ENNReal.ofReal_toReal qne] at lh
      exact (ENNReal.ofReal_lt_ofReal_iff qpos).mp lh
    obtain ⟨j,hj,js⟩ := approx l.val l.property (q.toReal-l.val) (sub_pos.mpr lr)
    have jlt : ENNReal.ofReal j < q := by
      conv_rhs => rw [←ENNReal.ofReal_toReal qne]
      exact (ENNReal.ofReal_lt_ofReal_iff qpos).mpr (by linarith)
    have bound : ambientIntrinsic I G P a b ≤ ENNReal.ofReal j :=
      iInf_le (fun x : {t : ℝ // ambientPathLength I G P a b t}=>ENNReal.ofReal x.val) ⟨j,hj⟩
    exact (not_lt_of_ge bound) (jlt.trans hq)
  · apply le_iInf
    intro l
    exact iInf_le (fun x : {t : ℝ // ambientPathLength I G U a b t}=>ENNReal.ofReal x.val)
      ⟨l.val,ambientPathLength_mono I sub l.property⟩
#print axioms truePathInfimum_eq_of_endpointApprox
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
