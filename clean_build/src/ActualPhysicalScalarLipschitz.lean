import OriginalR013FullAttachmentPointTrace
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory UniformSpace
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem actualPhysicalScalarLower (G:∀ q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg:Continuous (fun z:TangentBundle I M=>G z.proj z.2 z.2))
    (F:M→ℝ) (sf:ContMDiff I 𝓘(ℝ,ℝ) 1 F) (K:ℝ) (hk:0<K)
    (bd:∀q v,(abs (α:=ℝ) (mfderiv I 𝓘(ℝ,ℝ) F q v))≤K*Real.sqrt (G q v v)) (a b:M):
    ENNReal.ofReal ((F b-F a)/K)≤ambientIntrinsic I G univ a b := by
  apply le_iInf
  rintro ⟨l,leg⟩
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hk).mpr
  simpa only [mul_comm] using
    (ambientPath_scalar_budget I cg F sf K hk.le bd univ (by simp) leg).1

theorem scalarLipschitz_of_orderedDistance {X:Type*} [EMetricSpace X] (F:X→ℝ) (K:ℝ) (hk:0<K)
    (lo:∀a b:X,ENNReal.ofReal ((F b-F a)/K)≤edist a b):LipschitzWith ⟨K,hk.le⟩ F := by
  let k:NNReal := ⟨K,hk.le⟩
  intro a b
  change edist (F a) (F b) ≤ (↑k : ℝ≥0∞) * edist a b
  have ek : (↑k : ℝ≥0∞)=ENNReal.ofReal K := ENNReal.coe_nnreal_eq k
  rw [edist_dist,Real.dist_eq,ek,mul_comm]
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hk)) ENNReal.ofReal_ne_top).mp
  rw [←ENNReal.ofReal_div_of_pos hk]
  by_cases h:F b≤F a
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [edist_comm b a] using lo b a
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp h)),neg_sub]
    exact lo a b

theorem actualPhysicalScalarLipschitz (G:∀ q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg:Continuous (fun z:TangentBundle I M=>G z.proj z.2 z.2))
    (F:M→ℝ) (sf:ContMDiff I 𝓘(ℝ,ℝ) 1 F) (K:ℝ) (hk:0<K)
    (bd:∀q v,(abs (α:=ℝ) (mfderiv I 𝓘(ℝ,ℝ) F q v))≤K*Real.sqrt (G q v v))
    (A:EMetricSpace M) (hm:∀a b,A.edist a b=ambientIntrinsic I G univ a b):
    letI:=A
    LipschitzWith ⟨K,hk.le⟩ F := by
  letI:=A
  apply scalarLipschitz_of_orderedDistance F K hk
  intro a b
  rw [show edist a b=ambientIntrinsic I G univ a b from hm a b]
  exact actualPhysicalScalarLower I G cg F sf K hk bd a b
#print axioms scalarLipschitz_of_orderedDistance
#print axioms actualPhysicalScalarLipschitz
#print axioms actualPhysicalScalarLower
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
