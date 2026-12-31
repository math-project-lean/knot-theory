import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeLocalGaugeRegularity

/-! Actual jointly smooth spatial tangent inclusion and native spatial
derivative evaluation for a parameterized original field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Manifold Bundle
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] [ChartedSpace H M] [ChartedSpace H' T]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [IsManifold I ∞ M] [IsManifold J ∞ T]

/-- The actual tangent vector with zero parameter component on the product. -/
def spatialFamilyTangent (z : TangentBundle I M × T) : TangentBundle (I.prod J) (M × T) :=
  ⟨(z.1.proj, z.2), (z.1.2, 0)⟩

/-- Joint native smoothness follows from Mathlib's genuine tangent-product
equivalence and its actual smooth zero section. -/
theorem spatialFamilyTangent_contMDiff :
    ContMDiff (I.tangent.prod J) (I.prod J).tangent ∞ (spatialFamilyTangent I J (M := M) (T := T)) := by
  have hz : ContMDiff J J.tangent ∞
      (fun t : T => (⟨t, (0 : TangentSpace J t)⟩ : TangentBundle J T)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace J)
  exact (contMDiff_equivTangentBundleProd_symm (I := I) (I' := J) (M := M) (M' := T) (n := ∞)).comp
    (contMDiff_fst.prodMk (hz.comp contMDiff_snd))

/-- The actual spatial slice derivative is the product derivative evaluated
on this genuine zero-parameter tangent, by the native chain rule. -/
theorem spatialFamilyDerivative_eq (f : M × T → V) (x : M) (t : T) (v : TangentSpace I x)
    (hf : MDifferentiableAt (I.prod J) 𝓘(ℝ, V) f (x, t)) :
    mvfderiv I (fun y => f (y, t)) x v =
      mvfderiv (I.prod J) f (x, t) (v, 0) := by
  have hc := congrArg (fun L : TangentSpace I x →L[ℝ] V => L v)
    (mvfderiv_comp x hf (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  simpa only [id_eq, mfderiv_prod_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    Function.comp_def] using! hc

/-- True local joint spatial derivative smoothness, with a fixed genuine
open spatial patch and no parameter extension assumption. -/
theorem spatialFamilyDerivative_contMDiffOn (s : Set M) (hs : IsOpen s) (f : M × T → V)
    (hf : ContMDiffOn (I.prod J) 𝓘(ℝ, V) ∞ f (s ×ˢ univ)) :
    ContMDiffOn (I.tangent.prod J) 𝓘(ℝ, V) ∞
      (fun z : TangentBundle I M × T => mvfderiv I (fun x => f (x, z.2)) z.1.proj z.1.2)
      {z | z.1.proj ∈ s} := by
  have hd := native_mvfderiv_evaluation_contMDiffOn (I.prod J) (s ×ˢ univ) (hs.prod isOpen_univ) f hf
  have hc := hd.comp (spatialFamilyTangent_contMDiff I J).contMDiffOn (fun z hz => ⟨hz, mem_univ _⟩)
  apply hc.congr
  intro z hz
  exact spatialFamilyDerivative_eq I J f z.1.proj z.2 z.1.2
    (((hf (z.1.proj, z.2) ⟨hz, mem_univ _⟩).contMDiffAt
      ((hs.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).mdifferentiableAt (by simp))

end KnotHolonomy.Dots.Development.FlatCorrespondence
