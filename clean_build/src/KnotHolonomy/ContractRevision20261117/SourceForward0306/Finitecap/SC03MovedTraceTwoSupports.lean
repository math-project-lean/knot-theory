import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03MovedChartTraces
noncomputable section
set_option autoImplicit false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry SC02
variable {X : Type*} [TopologicalSpace X]

theorem movedTrace_support_match
    (e f : OpenPartialHomeomorph X E4) (σ : X ≃ₜ X) (u v : X → ℝ)
    (A B : E4 → ℂ) (s t : E4 → ℝ) (L N : Set X)
    (hN : IsCompact (σ ⁻¹' N)) (hL : L ⊆ σ ⁻¹' N)
    (hu : tsupport u ⊆ e.source) (hv : tsupport v ⊆ f.source)
    (hzA : ∀ z ∈ e.target, e.symm z ∉ L → s z • A z = 0)
    (hzB : ∀ z ∈ f.target, f.symm z ∉ N → t z • B z = 0)
    (hD : ∀ z ∈ (e.symm.trans (σ.toOpenPartialHomeomorph.trans f)).source,
      HasFDerivAt (e.symm.trans (σ.toOpenPartialHomeomorph.trans f))
        (fderiv ℝ (e.symm.trans (σ.toOpenPartialHomeomorph.trans f)) z) z)
    (hss : ∀ z, s z ^ 2 = 1) (htt : ∀ z, t z ^ 2 = 1)
    (hsgn : let T := e.symm.trans (σ.toOpenPartialHomeomorph.trans f)
      ∀ z ∈ T.source, 0 < t (T z) * (fderiv ℝ T z).det * s z)
    (hcoef : let T := e.symm.trans (σ.toOpenPartialHomeomorph.trans f)
      ∀ z ∈ T.source, A z = (fderiv ℝ T z).det • B (T z)) :
    chartTrace e (u * (v ∘ σ)) (fun z => s z • A z) =
      chartTrace f (v * (u ∘ σ.symm)) (fun z => t z • B z) := by
  let g := σ.toOpenPartialHomeomorph.trans f
  let w := u * (v ∘ σ)
  let K := ((σ ⁻¹' N) ∩ tsupport u) ∩ (σ ⁻¹' tsupport v)
  have hK : IsCompact K :=
    (hN.inter_right (isClosed_tsupport u)).inter_right ((isClosed_tsupport v).preimage σ.continuous)
  have hKe : K ⊆ e.source := fun _ h => hu h.1.2
  have hKg : K ⊆ g.source := fun z hz => ⟨Set.mem_univ z,hv hz.2⟩
  have he (z : E4) (hz : z ∈ e.target) (hKz : e.symm z ∉ K) :
      w (e.symm z) • (s z • A z) = 0 := by
    by_cases hU : u (e.symm z) = 0
    · simp [w,hU]
    by_cases hV : v (σ (e.symm z)) = 0
    · simp [w,hV]
    have hZ : e.symm z ∉ L :=
      fun h => hKz ⟨⟨hL h,subset_tsupport _ hU⟩,subset_tsupport _ hV⟩
    rw [hzA z hz hZ,smul_zero]
  have hg (z : E4) (hz : z ∈ g.target) (hKz : g.symm z ∉ K) :
      w (g.symm z) • (t z • B z) = 0 := by
    have hfg : f.symm z = σ (g.symm z) := (σ.apply_symm_apply (f.symm z)).symm
    by_cases hU : u (g.symm z) = 0
    · simp [w,hU]
    by_cases hV : v (σ (g.symm z)) = 0
    · simp [w,hV]
    have hZ : f.symm z ∉ N := by
      intro hs
      apply hKz
      refine ⟨⟨?_,subset_tsupport _ hU⟩,subset_tsupport _ hV⟩
      change σ (g.symm z) ∈ N
      rwa [←hfg]
    rw [hzB z hz.1 hZ,smul_zero]
  exact (chartTrace_calibrated_overlap e g w A B s t K hK hKe hKg he hg hD
    hss htt hsgn hcoef).trans (movedChart_trace f σ u v _)

#print axioms movedTrace_support_match
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
