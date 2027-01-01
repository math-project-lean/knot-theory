import GreenSplit
import TraceBalance

/-! The Fredholm index from a short-scale family. W describes the graph
domain and J its inclusion into H. No equality between high and low operator
graphs or compact resolvent is assumed. Only A needs to land in the domain.
The hypotheses do not involve a spectrum, eigenfunctions, or a heat flow. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]


variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {I : Type*} {l : Filter I}

theorem modes_limit {p : ℕ} {A : I → H →L[ℝ] H}
    (h : ∀ x, Tendsto (fun t => A t (A t x)) l (𝓝 x))
    (v : Fin p → H) (hv : Orthonormal ℝ v) :
    Tendsto (fun t => modes v (A t)) l (𝓝 (p : ℝ)) := by
  have hi (i : Fin p) :
      Tendsto (fun t => ⟪v i, A t (A t (v i))⟫_ℝ) l (𝓝 (1:ℝ)) := by
    have h' : Tendsto (fun t => ⟪v i, A t (A t (v i))⟫_ℝ) l (𝓝 ⟪v i, v i⟫_ℝ) :=
      tendsto_const_nhds.inner (𝕜:=ℝ) (h (v i))
    simpa only [real_inner_self_eq_norm_sq, hv.norm_eq_one,one_pow] using h'
  simpa [modes] using tendsto_finset_sum Finset.univ (fun i _ => hi i)

theorem short_time_index
    (J : W →L[ℝ] H) (hJ : Function.Injective J)
    (D : W →L[ℝ] K) (hD : D.IsFredholm)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    (A₀ : I → H →L[ℝ] W) (B : I → K →L[ℝ] K) (C : I → H →L[ℝ] K)
    (a b c : I → ℝ)
    (hA : ∀ t, HSBound e (J.comp (A₀ t)) (a t))
    (hB : ∀ t, HSBound f (B t) (b t))
    (hX : ∀ t, ∃ r, HSBound e (D.comp (A₀ t)) r)
    (hC : ∀ t, HSBound e (C t) (c t))
    (hcomm : ∀ t w, D (A₀ t (J w)) = B t (D w) + C t (J w))
    (hsmall : Tendsto (fun t => c t * (a t + b t)) l (𝓝 0))
    (hsrc : ∀ x, Tendsto (fun t => J (A₀ t (J (A₀ t x)))) l (𝓝 x))
    (htgt : ∀ y, Tendsto (fun t => B t (B t y)) l (𝓝 y)) :
    Tendsto (fun t =>
      tr e ((J.comp (A₀ t)).comp (J.comp (A₀ t))) - tr f ((B t).comp (B t)))
      l (𝓝 (D.index : ℝ)) := by
  obtain ⟨p,q,v,w,G₀,hv,hw,hind,hl,hr⟩ := exists_green J hJ D hD
  let G := J.comp G₀
  let A := fun t => J.comp (A₀ t)
  let X := fun t => D.comp (A₀ t)
  let Z := fun t => tr e ((A t).comp (A t)) - tr f ((B t).comp (B t))
  let M := fun t => modes v (A t) - modes w (B t)
  have hM : Tendsto M l (𝓝 (D.index : ℝ)) := by
    rw [hind,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact (modes_limit (A:=A) hsrc v hv).sub (modes_limit htgt w hw)
  have hbound (t : I) : |Z t - M t| ≤ ‖G‖ * (c t * (a t + b t)) := by
    obtain ⟨r,hx⟩ := hX t
    refine trace_error e f v w G (A t) (B t) (X t) (C t) (hA t) (hB t) hx (hC t)
      (fun z => hl (A₀ t z)) ?_ (fun z => hcomm t (A₀ t z))
    intro y
    have h := hcomm t (G₀ y)
    rw [hr] at h
    exact h
  have hm : Tendsto (fun t => Z t - M t) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hsmall.const_mul ‖G‖
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by
      rw [Real.norm_eq_abs]; exact hbound t) hh
  have hz := hm.add hM
  simpa only [sub_add_cancel,zero_add] using hz

#print axioms modes_limit
#print axioms short_time_index
end Knot036.ShortIndex
end
