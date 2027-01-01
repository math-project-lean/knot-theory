import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02CollarTensorBlend
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]

private theorem parametricTensorCoordinates_smoothAt
    (f : M → B) (a : B) (p : M) (hp : f p ∈ (chartAt K a).source)
    (X : (q : M) → TangentSpace J (f q))
    (hX : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J B)) p) :
    ContMDiffAt I 𝓘(ℝ,F) ∞ (fun q => (trivializationAt F (TangentSpace J) a).continuousLinearMapAt ℝ (f q) (X q)) p := by
  let e := trivializationAt F (TangentSpace J) a
  have hbase : f p ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet] using hp
  have h := ((e.contMDiffAt_iff (IM := I) (IB := J) (n := ∞)
    (f := fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J B)) (x₀ := p)
    (e.mem_source.mpr hbase)).mp hX)
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with q hq
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq _

private theorem chartConstSmooth_generic (a q : M) (hq : q ∈ (chartAt H a).source)
    (u : E) :
    ContMDiffAt I I.tangent ∞ (fun p => (TotalSpace.mk' E p
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p u) :
      TangentBundle I M)) q := by
  let τ := trivializationAt E (TangentSpace I) a
  have hb : q ∈ τ.baseSet := by simpa only [τ,TangentBundle.trivializationAt_baseSet] using hq
  have he := ((τ.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
    (τ.open_target.mem_nhds (τ.mem_target.mpr hb))).comp q
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := u)))
  apply he.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hb] with p hp
  rw [τ.symmL_apply hp]
  exact τ.mk_symm hp u

private theorem mfderiv_along_constFrame {F_t K_t N_t : Type*}
    [NormedAddCommGroup F_t] [NormedSpace ℝ F_t] [TopologicalSpace K_t]
    (J_t : ModelWithCorners ℝ F_t K_t) [TopologicalSpace N_t] [ChartedSpace K_t N_t] [IsManifold J_t ∞ N_t]
    (f : M → N_t) (U : Set M) (hU : IsOpen U) (hf : ContMDiffOn I J_t ∞ f U)
    (a q : M) (hq : q ∈ U) (ha : q ∈ (chartAt H a).source) (u : E) :
    ContMDiffAt I J_t.tangent ∞ (fun p => (TotalSpace.mk' F_t (f p)
      (mfderiv I J_t f p ((trivializationAt E
        (TangentSpace I) a).symmL ℝ p u)) : TangentBundle J_t N_t)) q := by
  let X := fun p => (TotalSpace.mk' E p
    ((trivializationAt E (TangentSpace I) a).symmL ℝ p u) :
      TangentBundle I M)
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hT : ContMDiffOn I.tangent J_t.tangent ∞ (tangentMap I J_t f)
      (Bundle.TotalSpace.proj ⁻¹' U) := by
    apply ht.congr
    intro p hp
    unfold tangentMap tangentMapWithin
    rw [mfderivWithin_of_isOpen hU hp]
  have hh := (hT (X q) hq).comp q (chartConstSmooth_generic I a q ha u).contMDiffWithinAt
    (show MapsTo X U (Bundle.TotalSpace.proj ⁻¹' U) from fun _ h => h)
  exact hh.contMDiffAt (hU.mem_nhds hq)


/-- Evaluate any intrinsic chart-smooth tensor on smooth parametrised tangent
vectors along an arbitrary map, without changing the target chart or section. -/
theorem chartSmoothTensor_eval_along
    (g : FibreTensor (M := B) J) (hg : ChartSmoothTensorOn J g univ)
    (f : M → B) (p : M) (hf : ContMDiffAt I J ∞ f p)
    (X Y : (q : M) → TangentSpace J (f q))
    (hX : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (X q) : TangentBundle J B)) p)
    (hY : ContMDiffAt I J.tangent ∞ (fun q => (TotalSpace.mk' F (f q) (Y q) : TangentBundle J B)) p) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun q => g (f q) (X q) (Y q)) p := by
  let a := f p
  let τ := trivializationAt F (TangentSpace J) a
  have hp : f p ∈ (chartAt K a).source := mem_chart_source _ _
  have hb : f p ∈ τ.baseSet := by simpa only [τ,TangentBundle.trivializationAt_baseSet] using hp
  have hr := (hg a).contMDiffAt ((((chartAt K a).open_source).inter isOpen_univ).mem_nhds
    ⟨hp, mem_univ _⟩)
  have H := ((hr.comp p hf).clm_apply (parametricTensorCoordinates_smoothAt I J f a p hp X hX)).clm_apply
    (parametricTensorCoordinates_smoothAt I J f a p hp Y hY)
  apply H.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (τ.open_baseSet.mem_nhds hb)] with q hq
  change g (f q) (X q) (Y q) = g (f q)
    (τ.symmL ℝ (f q) (τ.continuousLinearMapAt ℝ (f q) (X q)))
    (τ.symmL ℝ (f q) (τ.continuousLinearMapAt ℝ (f q) (Y q)))
  rw [τ.symmL_continuousLinearMapAt hq, τ.symmL_continuousLinearMapAt hq]

/-- Pullback of the full tensor by the genuine manifold derivative. -/
def tangentTensorPullback (f : M → B) (g : FibreTensor (M := B) J) :
    FibreTensor (M := M) I :=
  fun p =>
    let L := mfderiv I J f p
    (L.precomp ℝ).comp ((g (f p)).comp L)

theorem tangentTensorPullback_chartSmooth (U : Set M) (hU : IsOpen U)
    (f : M → B) (hf : ContMDiffOn I J ∞ f U)
    (g : FibreTensor (M := B) J) (hg : ChartSmoothTensorOn J g univ) :
    ChartSmoothTensorOn I (tangentTensorPullback I J f g) U := by
  intro a q hq
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply contDiffWithinAt_clm_apply.mpr
  intro u
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  have hX := mfderiv_along_constFrame I J f U hU hf a q hq.2 hq.1 u
  have hY := mfderiv_along_constFrame I J f U hU hf a q hq.2 hq.1 v
  have H := chartSmoothTensor_eval_along I J g hg f q (hf.contMDiffAt (hU.mem_nhds hq.2)) _ _ hX hY
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at H
  exact H

#print axioms chartSmoothTensor_eval_along
#print axioms tangentTensorPullback_chartSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
