import FrameDiagonal
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {T M t : ℝ}

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ)
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {j : P.H →ₗᵢ[ℝ] Lp ℝ 2 μ} {k : P.Y →ₗᵢ[ℝ] Lp ℝ 2 ν}
  {ρ ψ I : Type*} {l : Filter I} {t : I → ℝ}

theorem frame_index [Countable ι] [Countable κ]
    (e : HilbertBasis ι ℝ P.H) (f : HilbertBasis κ ℝ P.Y)
    (z : HilbertBasis ρ ℝ (Lp ℝ 2 μ)) (w : HilbertBasis ψ ℝ (Lp ℝ 2 ν))
    {A : OuterPath j} {B : OuterPath k} (G : GraphLifts P.J P.D A.innerPath B.innerPath)
    (hT : 0 < T)
    (ha : A.Estimates e T M) (hb : B.Estimates f T M) (hp : CrossBounds G.pair e T M)
    (C : ChartColumns μ A T) (F : ChartColumns ν B T)
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    P.D.IsFredholm ∧ IsCompactOperator P.J ∧ Function.Injective P.J ∧
    Tendsto (fun i => (∫ p, C.d (2*t i) p ∂μ) - ∫ q, F.d (2*t i) q ∂ν) l (𝓝 (P.D.index : ℝ)) := by
  have hJ := G.injective P.control
  have hD := G.fredholm P.control hT ha.bounds hb.bounds hp
  have hK := heat_compact_embedding P.J P.D G.pair ha.bounds hp.source hT (fun s h => G.first s h.1)
  have hi := approximate_index P.J hJ P.D hD e f G.pair ha.bounds hb.bounds hp G.a
    (fun s hs => ContinuousLinearMap.ext (G.source s hs.1))
    (fun _ _ => rfl) (fun s hs => G.second s hs.1) ht hlim
  have hr := (hi.sub (C.diagonal_limit z ha ht hlim)).add (F.diagonal_limit w hb ht hlim)
  rw [sub_zero,add_zero] at hr
  refine ⟨hD,hK,hJ,hr.congr' (Eventually.of_forall fun i => ?_)⟩
  ring

#print axioms frame_index
end Knot036.ShortIndex
end
