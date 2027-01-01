import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03MovedTraceDoubleRefinement
noncomputable section
set_option autoImplicit false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry SC02

theorem traceWeightSupport_left {X : Type*} [TopologicalSpace X] (f g : X → ℝ) :
    tsupport (f*g) ⊆ tsupport f := by
  apply closure_mono
  intro p hp hz
  apply hp
  change f p * g p = 0
  change f p = 0 at hz
  rw [hz,zero_mul]

/-- Actual trace can be consumed through its checked supported-partition
readback. A deck lift is specified by the true weighted comparison. -/
theorem supportedAtlasTrace_moved {X A : Type} [TopologicalSpace X] [AddCommMonoid A] [Module ℂ A]
    (c : X → OpenPartialHomeomorph X E4) (coeff : A → X → E4 → ℂ) (K : A → Set X)
    (T : SupportedAtlasTraceData c coeff K) (σ : X ≃ₜ X) (a b : A)
    (hS : K b ⊆ σ ⁻¹' K a)
    (hP : ∃ ι : Finset X, Nonempty (FiniteChartTracePartition c (σ ⁻¹' K a) ι))
    (hNZ : ∀ (u : A) (p : X) (z : E4), coeff u p z ≠ 0 → (c p).symm z ∈ K u)
    (hI : ∀ (u : A) (p : X) (w : X → ℝ), Continuous w → tsupport w ⊆ (c p).source →
      Integrable (chartSupportedCoefficient (c p) w (coeff u p)) volume)
    (hW : ∀ (p q : X) (u v : X → ℝ),
      tsupport u ⊆ (c p).source → tsupport v ⊆ (c q).source →
      chartTrace (c p) (u * (v ∘ σ)) (coeff b p) =
      chartTrace (c q) (v * (u ∘ σ.symm)) (coeff a q)) :
    T.Tplus b = T.Tplus a := by
  obtain ⟨ι,⟨P⟩⟩ := hP
  obtain ⟨κ,⟨Q⟩⟩ := T.finiteSupport a
  refine (T.trace_readback (↥ι) _ P b hS).trans ?_
  refine Eq.trans ?_ (T.trace_readback (↥κ) _ Q a Subset.rfl).symm
  refine movedTrace_double_refinement σ (fun i : ι => c (P.center i))
    (fun j : κ => c (Q.center j)) P.weights Q.weights
    (fun i => coeff b (P.center i)) (fun j => coeff a (Q.center j)) ?_ ?_ ?_ ?_ ?_
  · intro i z _ hz
    have hp : σ ((c (P.center i)).symm z) ∈ K a := hS (hNZ b (P.center i) z hz)
    simpa only [finsum_eq_sum_of_fintype] using Q.sumsToOne _ hp
  · intro j z _ hz
    have hp : (c (Q.center j)).symm z ∈ K a := hNZ a (Q.center j) z hz
    have hr : σ.symm ((c (Q.center j)).symm z) ∈ σ ⁻¹' K a := by
      change σ (σ.symm ((c (Q.center j)).symm z)) ∈ K a
      simpa only [σ.apply_symm_apply] using hp
    simpa only [finsum_eq_sum_of_fintype] using P.sumsToOne _ hr
  · intro i j
    exact hI b (P.center i) (P.weights i * (Q.weights j ∘ σ))
      ((P.continuous i).mul ((Q.continuous j).comp σ.continuous))
      ((traceWeightSupport_left _ _).trans (P.subordinate i))
  · intro j i
    exact hI a (Q.center j) (Q.weights j * (P.weights i ∘ σ.symm))
      ((Q.continuous j).mul ((P.continuous i).comp σ.symm.continuous))
      ((traceWeightSupport_left _ _).trans (Q.subordinate j))
  · exact fun i j => hW (P.center i) (Q.center j) (P.weights i) (Q.weights j) (P.subordinate i) (Q.subordinate j)

#print axioms supportedAtlasTrace_moved
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
