import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceAxisCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverCoefficients

/-! Actual compact punctured-source tests obtained from smooth full-source
tests by the genuine logarithmic axis cutoffs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm

/-- The literal cutoff product restricted to the genuine punctured open source. -/
def regularCutoffTest (K : Representative) (L : ℝ) (F : Source → RealForm)
    (x : nativeTubeSourceOpen K) : RealForm := regularSourceCutoff L (x : Source) • F (x : Source)

theorem regularCutoffTest_contMDiff (K : Representative) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularCutoffTest K L F) :=
  ((regularSourceCutoff_contMDiff hL).smul hF).comp contMDiff_subtype_val

/-- The full-source cutoff support stays a strictly positive distance from the actual axis. -/
theorem regularSourceCutoff_tsupport {L : ℝ} (hL : 0 < L) :
    tsupport (regularSourceCutoff L) ⊆ {x : Source | Real.exp (-2*L) ≤ ‖x.2‖} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_snd.norm)
  intro x hx
  by_contra hn
  exact hx (regularSourceCutoff_eq_zero hL x (le_of_lt (lt_of_not_ge hn)))

/-- The actual topological support of the restricted product is controlled by
the literal full-source test support. -/
theorem regularCutoffTest_tsupport (K : Representative) (L : ℝ) (F : Source → RealForm) :
    tsupport (regularCutoffTest K L F) ⊆
      (fun x : nativeTubeSourceOpen K => (x : Source)) ⁻¹' tsupport F := by
  have he : regularCutoffTest K L F = (fun y : Source => regularSourceCutoff L y • F y) ∘
      (fun x : nativeTubeSourceOpen K => (x : Source)) := rfl
  rw [he]
  exact (tsupport_comp_subset_preimage _ continuous_subtype_val).trans
    (preimage_mono (tsupport_smul_subset_right (regularSourceCutoff L) F))

/-- Compactness on the punctured carrier is proved from a closed positive
normal collar inside the genuine source, rather than inferred from restriction. -/
theorem regularCutoffTest_hasCompactSupport (K : Representative) {L R : ℝ} (hL : 0 < L)
    (hR : R ≤ innerRadius K) (F : Source → RealForm) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) : HasCompactSupport (regularCutoffTest K L F) := by
  let S : Set Source := tsupport F ∩ {x : Source | Real.exp (-2*L) ≤ ‖x.2‖}
  have hS : IsCompact S := hc.inter_right (isClosed_le continuous_const continuous_snd.norm)
  have hsub : S ⊆ range (fun x : nativeTubeSourceOpen K => (x : Source)) := by
    intro x hx
    have hxR := hs hx.1
    refine ⟨⟨x, ?_⟩,rfl⟩
    constructor
    · exact hxR.trans_le (hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le)
    · intro hz
      have hp : Real.exp (-2*L) ≤ ‖x.2‖ := hx.2
      rw [hz,norm_zero] at hp
      exact (not_le_of_gt (Real.exp_pos (-2*L))) hp
  have hpre : IsCompact ((fun x : nativeTubeSourceOpen K => (x : Source)) ⁻¹' S) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hsub).mpr hS
  apply HasCompactSupport.of_support_subset_isCompact hpre
  intro x hx
  have hp : (x : Source) ∈ tsupport (fun y : Source => regularSourceCutoff L y • F y) :=
    (tsupport_comp_subset_preimage _ continuous_subtype_val) (subset_tsupport _ hx)
  exact ⟨(tsupport_smul_subset_right (regularSourceCutoff L) F) hp,
    (regularSourceCutoff_tsupport hL) ((tsupport_smul_subset_left (regularSourceCutoff L) F) hp)⟩

/-- The same literal smaller-radius condition required by the unrestricted weak theorem. -/
theorem regularCutoffTest_tsupport_radius (K : Representative) (L : ℝ) (F : Source → RealForm)
    {R : ℝ} (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) :
    tsupport (regularCutoffTest K L F) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} :=
  fun _ hx => hs (regularCutoffTest_tsupport K L F hx)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
