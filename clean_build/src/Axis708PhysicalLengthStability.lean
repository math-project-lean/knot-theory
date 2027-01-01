import Axis708FixedEndpointPerturbation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace W]
theorem actualPhysicalLength_continuous
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (α : W → ℝ → M)
    (cv : Continuous (fun z : W × ℝ=>ambientVelocity I (α z.1) z.2)) :
    Continuous (fun w : W=>∫ t in (0:ℝ)..1,ambientSpeed I G (α w) t) := by
  have cs : Continuous (fun z : W × ℝ=>ambientSpeed I G (α z.1) z.2) :=
    Real.continuous_sqrt.comp (cg.comp cv)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cs continuous_const

theorem actualConstantPhysicalLength_zero
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (p : M) : (∫ t in (0:ℝ)..1,ambientSpeed I G (fun _ : ℝ=>p) t)=0 := by
  change (∫ t in (0:ℝ)..1,Real.sqrt (G p (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>p) t 1)
    (mfderiv 𝓘(ℝ,ℝ) I (fun _ : ℝ=>p) t 1)))=0
  simp [mfderiv_const]

theorem actualPhysicalConnectorLength_tendsto_zero
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (α : W → ℝ → M)
    (cv : Continuous (fun z : W × ℝ=>ambientVelocity I (α z.1) z.2))
    (w₀ : W) (p : M) (constant : α w₀ = fun _ : ℝ=>p) :
    Tendsto (fun w : W=>∫ t in (0:ℝ)..1,ambientSpeed I G (α w) t) (𝓝 w₀) (𝓝 (0:ℝ)) := by
  have h := (actualPhysicalLength_continuous I G cg α cv).continuousAt (x:=w₀)
  change Tendsto (fun w : W=>∫ t in (0:ℝ)..1,ambientSpeed I G (α w) t) (𝓝 w₀)
    (𝓝 (∫ t in (0:ℝ)..1,ambientSpeed I G (α w₀) t)) at h
  rw [constant,actualConstantPhysicalLength_zero I G p] at h
  exact h
#print axioms actualPhysicalLength_continuous
#print axioms actualConstantPhysicalLength_zero
#print axioms actualPhysicalConnectorLength_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
