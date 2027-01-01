import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]


variable (seed : E →L[ℝ] E →L[ℝ] ℝ)

def finiteSeedGram {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (p : M) (u v : TangentSpace I p) : ℝ :=
  ∑ i : t, w i p * seed
    ((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p u)
    ((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p v)

theorem finiteSeedGram_pos {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < seed v v)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source))
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) : 0 < finiteSeedGram I seed w p v v := by
  classical
  obtain ⟨i,hi⟩ := w.exists_pos_of_mem (Set.mem_univ p)
  have hs := hw i (subset_closure (ne_of_gt hi))
  let e := trivializationAt E (TangentSpace I) i.val
  have hb : p ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet] using hs
  have hn : e.continuousLinearMapAt ℝ p v ≠ 0 := by
    intro h
    apply hv
    have hh := congrArg (e.symmL ℝ p) h
    simpa only [e.symmL_continuousLinearMapAt hb, map_zero] using hh
  apply Finset.sum_pos' (fun j _ => mul_nonneg (w.nonneg j p) (by
    let y := (trivializationAt E (TangentSpace I) j.val).continuousLinearMapAt ℝ p v
    change 0 ≤ seed y y
    by_cases hy : y = 0
    · simp [hy]
    · exact (hpos y hy).le))
  exact ⟨i,Finset.mem_univ _,mul_pos hi (hpos _ hn)⟩

private theorem seedChartCoordinates_smoothAt (a p : M) (hp : p ∈ (chartAt H a).source)
    (X : (q : M) → TangentSpace I q)
    (hX : ContMDiffAt I I.tangent ∞ (fun q => (TotalSpace.mk' E q (X q) : TangentBundle I M)) p) :
    ContMDiffAt I 𝓘(ℝ,E) ∞ (fun q => (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ q (X q)) p := by
  let e := trivializationAt E (TangentSpace I) a
  have hbase : p ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet] using hp
  have h := ((e.contMDiffAt_iff (IM := I) (IB := I) (n := ∞)
    (f := fun q => (TotalSpace.mk' E q (X q) : TangentBundle I M)) (x₀ := p)
    (e.mem_source.mpr hbase)).mp hX).2
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hbase] with q hq
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq _

/-- In particular taking locally constant chart-frame sections tests all tensor coefficients. -/
theorem finiteSeedGram_smoothAt_apply {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source))
    (p : M) (X Y : (q : M) → TangentSpace I q)
    (hX : ContMDiffAt I I.tangent ∞ (fun q => (TotalSpace.mk' E q (X q) : TangentBundle I M)) p)
    (hY : ContMDiffAt I I.tangent ∞ (fun q => (TotalSpace.mk' E q (Y q) : TangentBundle I M)) p) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun q => finiteSeedGram I seed w q (X q) (Y q)) p := by
  classical
  apply ContMDiffAt.sum
  intro i _
  by_cases hp : p ∈ (chartAt H i.val).source
  · apply (w i).contMDiff.contMDiffAt.mul
    exact ((seed.contDiff.contMDiff.contMDiffAt.comp p
      (seedChartCoordinates_smoothAt I i.val p hp X hX)).clm_apply (seedChartCoordinates_smoothAt I i.val p hp Y hY))
  · have hn : p ∉ tsupport (w i) := fun h => hp (hw i h)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (w i)).isOpen_compl.mem_nhds hn] with q hq
    have hz : w i q = 0 := by
      by_contra hh
      exact hq (subset_closure hh)
    simp [hz]
private theorem seedChartConstSection_smoothAt (a p : M) (hp : p ∈ (chartAt H a).source) (u : E) :
    ContMDiffAt I I.tangent ∞ (fun q => (TotalSpace.mk' E q
      ((trivializationAt E (TangentSpace I) a).symmL ℝ q u) : TangentBundle I M)) p := by
  let τ := trivializationAt E (TangentSpace I) a
  have hb : p ∈ τ.baseSet := by simpa only [τ,TangentBundle.trivializationAt_baseSet] using hp
  have he := ((τ.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
    (τ.open_target.mem_nhds (τ.mem_target.mpr hb))).comp p
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := u)))
  apply he.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hb] with q hq
  rw [τ.symmL_apply hq]
  exact τ.mk_symm hq u


/-- The finite tensor written as a normed bilinear map in the fixed chart frame. -/
def finiteSeedFrameTensor {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (a p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i : t, w i p • seed.bilinearComp
    (((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p).comp
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p))
    (((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p).comp
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p))

theorem finiteSeedFrameTensor_apply {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (a p : M) (u v : E) :
    finiteSeedFrameTensor I seed w a p u v = finiteSeedGram I seed w p
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p u)
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p v) := by
  simp [finiteSeedFrameTensor, finiteSeedGram, ContinuousLinearMap.bilinearComp_apply]

theorem finiteSeedFrameTensor_smooth {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source)) (a : M) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (finiteSeedFrameTensor I seed w a)
      (chartAt H a).source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply contDiffWithinAt_clm_apply.mpr
  intro u
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  have hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q => finiteSeedFrameTensor I seed w a q u v) p := by
    simpa only [finiteSeedFrameTensor_apply] using
      (finiteSeedGram_smoothAt_apply I seed w hw p _ _ (seedChartConstSection_smoothAt I a p hp u)
        (seedChartConstSection_smoothAt I a p hp v))
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hh
  exact hh


/-- Intrinsic continuous bilinear form on the actual tangent fibre. The two
precompositions are defined without a choice of a norm on that fibre. -/
def finiteSeedTensor {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  ∑ i : t, w i p • (
    let τ := (trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p
    (τ.precomp ℝ).comp (seed.comp τ))

theorem finiteSeedTensor_apply {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (p : M) (u v : TangentSpace I p) :
    finiteSeedTensor I seed w p u v = finiteSeedGram I seed w p u v := by
  simp [finiteSeedTensor, finiteSeedGram, ContinuousLinearMap.precomp]
  rfl

theorem finiteSeedTensor_symm {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hs : ∀ u v : E, seed u v = seed v u) (p : M) (u v : TangentSpace I p) :
    finiteSeedTensor I seed w p u v = finiteSeedTensor I seed w p v u := by
  simp only [finiteSeedTensor_apply,finiteSeedGram]
  exact Finset.sum_congr rfl (fun j _ => congrArg _ (hs _ _))

theorem finiteSeedTensor_pos {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < seed v v)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source))
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) :
    0 < finiteSeedTensor I seed w p v v := by
  rw [finiteSeedTensor_apply]
  exact finiteSeedGram_pos I seed w hpos hw p v hv

theorem finiteSeedTensor_chart_smooth {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source)) (a : M) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun p =>
        let σ := (trivializationAt E (TangentSpace I) a).symmL ℝ p
        (σ.precomp ℝ).comp ((finiteSeedTensor I seed w p).comp σ)) (chartAt H a).source := by
  convert finiteSeedFrameTensor_smooth I seed w hw a using 1
  funext p
  ext u v
  rw [finiteSeedFrameTensor_apply]
  change finiteSeedTensor I seed w p _ _ = finiteSeedGram I seed w p _ _
  exact finiteSeedTensor_apply I seed w p _ _

#print axioms finiteSeedTensor_pos
#print axioms finiteSeedTensor_symm
#print axioms finiteSeedTensor_chart_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
