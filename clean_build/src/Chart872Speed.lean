import Gate872V2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
def chart872Tensor
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (j : OpenPartialHomeomorph (Coord 4) M) (y : Coord 4) :
    Coord 4 →L[ℝ] Coord 4 →L[ℝ] ℝ :=
  let J := mfderiv 𝓘(ℝ,Coord 4) I j y
  (J.precomp ℝ).comp ((G (j y)).comp J)
theorem chart872_curve_speed
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (j : OpenPartialHomeomorph (Coord 4) M)
    (hj : ContMDiffOn 𝓘(ℝ,Coord 4) I 1 j j.source)
    (X : ℝ → Coord 4) (t : ℝ) (reg : DifferentiableAt ℝ X t) (mem : X t ∈ j.source) :
    ambientSpeed I G (j ∘ X) t =
      Real.sqrt (metricSquare (fun y => tensorMatrix (chart872Tensor I G j y)) (X t) (deriv X t)) := by
  have dj := (hj.contMDiffAt (j.open_source.mem_nhds mem)).mdifferentiableAt (by simp)
  have h := congrArg (fun L => L 1) (mfderiv_comp t dj reg.mdifferentiableAt)
  have hv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Coord 4) X t 1 = deriv X t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ X t 1 = deriv X t
    exact fderiv_apply_one_eq_deriv
  change mfderiv 𝓘(ℝ,ℝ) I (j ∘ X) t 1 =
    mfderiv 𝓘(ℝ,Coord 4) I j (X t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Coord 4) X t 1) at h
  rw [hv] at h
  rw [matrix867_metricSquare_exact]
  change Real.sqrt (G _ (mfderiv 𝓘(ℝ,ℝ) I (j ∘ X) t 1)
    (mfderiv 𝓘(ℝ,ℝ) I (j ∘ X) t 1)) = _
  rw [h]
  rfl
#print axioms chart872_curve_speed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
