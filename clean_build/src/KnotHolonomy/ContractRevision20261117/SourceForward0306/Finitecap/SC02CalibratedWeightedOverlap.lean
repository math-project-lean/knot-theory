import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02DoubleRefinementSummation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02OrientedCompactChartTransfer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {X : Type*} [TopologicalSpace X]

theorem chartTrace_eq_integral_image (e : OpenPartialHomeomorph X E)
    (χ : X → ℝ) (a : E → ℂ) (K : Set X) (hK : IsCompact K) (hKe : K ⊆ e.source)
    (hz : ∀ y ∈ e.target, e.symm y ∉ K → χ (e.symm y) • a y = 0) :
    chartTrace e χ a = ∫ y in e '' K, χ (e.symm y) • a y ∂volume := by
  have hi : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have h : chartSupportedCoefficient e χ a = (e '' K).indicator (fun y => χ (e.symm y) • a y) := by
    funext y
    by_cases hy : y ∈ e '' K
    · obtain ⟨p,hp,rfl⟩ := hy
      rw [chartSupportedCoefficient,indicator_of_mem (e.map_source (hKe hp)),indicator_of_mem]
      exact ⟨p,hp,rfl⟩
    · rw [indicator_of_notMem hy]
      exact image_eq_zero_of_notMem_tsupport
        (fun hs => hy (chartSupportedCoefficient_support e χ a K hK hKe hz hs))
  rw [chartTrace,h,integral_indicator hi.measurableSet]

theorem chartImage_transition (e f : OpenPartialHomeomorph X E)
    (K : Set X) (hKe : K ⊆ e.source) (hKf : K ⊆ f.source) :
    ((e.symm.trans f) '' (e '' K)) = f '' K := by
  ext y
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,by rw [OpenPartialHomeomorph.trans_apply,e.left_inv (hKe hp)]⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨e p,⟨p,hp,rfl⟩,by rw [OpenPartialHomeomorph.trans_apply,e.left_inv (hKe hp)]⟩

theorem chartImage_transition_source (e f : OpenPartialHomeomorph X E)
    (K : Set X) (hKe : K ⊆ e.source) (hKf : K ⊆ f.source) :
    e '' K ⊆ (e.symm.trans f).source := by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨e.map_source (hKe hp),?_⟩
  change e.symm (e p) ∈ f.source
  rw [e.left_inv (hKe hp)]
  exact hKf hp

theorem chartTrace_calibrated_overlap (e f : OpenPartialHomeomorph X E) (χ : X → ℝ)
    (a b : E → ℂ) (s t : E → ℝ) (K : Set X) (hK : IsCompact K)
    (hKe : K ⊆ e.source) (hKf : K ⊆ f.source)
    (hz₁ : ∀ y ∈ e.target, e.symm y ∉ K → χ (e.symm y) • (s y • a y) = 0)
    (hz₂ : ∀ y ∈ f.target, f.symm y ∉ K → χ (f.symm y) • (t y • b y) = 0)
    (hD : ∀ y ∈ (e.symm.trans f).source, HasFDerivAt (e.symm.trans f)
      (fderiv ℝ (e.symm.trans f) y) y)
    (hss : ∀ y, s y ^ 2 = 1) (htt : ∀ y, t y ^ 2 = 1)
    (hsgn : ∀ y ∈ (e.symm.trans f).source,
      0 < t ((e.symm.trans f) y) * (fderiv ℝ (e.symm.trans f) y).det * s y)
    (hcoef : ∀ y ∈ (e.symm.trans f).source,
      a y = (fderiv ℝ (e.symm.trans f) y).det • b ((e.symm.trans f) y)) :
    chartTrace e χ (fun y => s y • a y) = chartTrace f χ (fun y => t y • b y) := by
  let T := e.symm.trans f
  let A : E → ℂ := fun y => χ (e.symm y) • a y
  let B : E → ℂ := fun y => χ (f.symm y) • b y
  have hI := chartImage_transition_source e f K hKe hKf
  have hIcomp : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hAB (y : E) (hy : y ∈ e '' K) : A y = (fderiv ℝ T y).det • B (T y) := by
    have ht : f.symm (T y) = e.symm y := f.left_inv (hI hy).2
    change χ (e.symm y) • a y = (fderiv ℝ T y).det • (χ (f.symm (T y)) • b (T y))
    rw [ht,hcoef y (hI hy)]
    exact smul_comm _ _ _
  rw [chartTrace_eq_integral_image e χ _ K hK hKe hz₁,
    chartTrace_eq_integral_image f χ _ K hK hKf hz₂,
    ←chartImage_transition e f K hKe hKf]
  have H := calibratedCompactChart_integral T (e '' K) hIcomp hI
    (fderiv ℝ T) (fun y hy => hD y (hI hy)) s t A B
    (fun y _ => hss y) (fun y _ => htt _) (fun y hy => hsgn y (hI hy)) hAB
  have He : (fun y => χ (e.symm y) • (s y • a y)) = fun y => s y • A y :=
    funext (fun _ => smul_comm _ _ _)
  have Hf : (fun y => χ (f.symm y) • (t y • b y)) = fun y => t y • B y :=
    funext (fun _ => smul_comm _ _ _)
  rw [He,Hf]
  exact H.symm

#print axioms chartTrace_calibrated_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
