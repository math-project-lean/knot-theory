import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCollarSlabCutoff
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

abbrev FibreTensor := (q : M) → TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ

def chartTensorRepr (g : FibreTensor (M := M) I) (a q : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  let σ := (trivializationAt E (TangentSpace I) a).symmL ℝ q
  (σ.precomp ℝ).comp ((g q).comp σ)

def ChartSmoothTensorOn (g : FibreTensor (M := M) I) (U : Set M) : Prop :=
  ∀ a : M, ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (chartTensorRepr I g a) ((chartAt H a).source ∩ U)

def collarBlend (χ : M → ℝ) (g h : FibreTensor (M := M) I) : FibreTensor (M := M) I :=
  fun q => (1 - χ q) • g q + χ q • h q

theorem collarBlend_chart (χ : M → ℝ) (g h : FibreTensor (M := M) I) (a q : M) :
    chartTensorRepr I (collarBlend I χ g h) a q =
      (1 - χ q) • chartTensorRepr I g a q + χ q • chartTensorRepr I h a q := by
  ext u v
  rfl

theorem collarBlend_pos (χ : M → ℝ) (g h : FibreTensor (M := M) I)
    (p : M) (hc : χ p ∈ Icc 0 1) (v : TangentSpace I p) (hv : v ≠ 0)
    (hg : 0 < g p v v) (hh : χ p ≠ 0 → 0 < h p v v) :
    0 < collarBlend I χ g h p v v := by
  by_cases h0 : χ p = 0
  · simpa [collarBlend,h0] using hg
  simp [collarBlend]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hc.2) hg.le) (mul_pos (lt_of_le_of_ne hc.1 (Ne.symm h0)) (hh h0))

/-- The product tensor need only be smooth on U. A cutoff which is identically
zero near the exterior makes the convex blend smooth across the entire edge. -/
theorem collarBlend_chartSmooth (U : Set M) (hU : IsOpen U) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hz : ∀ᶠ p in nhdsSet Uᶜ, χ p = 0)
    (g h : FibreTensor (M := M) I) (hg : ChartSmoothTensorOn I g univ)
    (hh : ChartSmoothTensorOn I h U) :
    ChartSmoothTensorOn I (collarBlend I χ g h) univ := by
  intro a p hp
  have hp' : p ∈ (chartAt H a).source := hp.1
  have hgo : IsOpen ((chartAt H a).source ∩ (univ : Set M)) := (chartAt H a).open_source.inter isOpen_univ
  have hg' := (hg a).contMDiffAt (hgo.mem_nhds hp)
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hpU : p ∈ U
  · have hy := (hh a).contMDiffAt (((chartAt H a).open_source.inter hU).mem_nhds ⟨hp',hpU⟩)
    have hcomp : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun q => 1 - χ q) p :=
      (contMDiffAt_const (c := (1 : ℝ))).sub hχ.contMDiffAt
    have H : chartTensorRepr I (collarBlend I χ g h) a =
        fun q => (1 - χ q) • chartTensorRepr I g a q + χ q • chartTensorRepr I h a q :=
      funext (collarBlend_chart I χ g h a)
    rw [H]
    exact (hcomp.smul hg').add (hχ.contMDiffAt.smul hy)
  · apply hg'.congr_of_eventuallyEq
    filter_upwards [Filter.Eventually.filter_mono (nhds_le_nhdsSet hpU) hz] with q hq
    rw [collarBlend_chart]
    ext u v
    simp [hq]

theorem collarBlend_eq_left (χ : M → ℝ) (g h : FibreTensor (M := M) I) (p : M)
    (hp : χ p = 0) : collarBlend I χ g h p = g p := by
  ext u v
  simp [collarBlend,hp]

theorem collarBlend_eq_right (χ : M → ℝ) (g h : FibreTensor (M := M) I) (p : M)
    (hp : χ p = 1) : collarBlend I χ g h p = h p := by
  ext u v
  simp [collarBlend,hp]

#print axioms collarBlend_pos
#print axioms collarBlend_chartSmooth
#print axioms collarBlend_eq_left
#print axioms collarBlend_eq_right
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
