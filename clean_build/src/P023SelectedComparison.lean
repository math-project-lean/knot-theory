import P023SelectedIntegrationNaturality
import P023SelectedCohomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedComparison
open DR01 GC01 SC20Actual SC22 P013Actual P023PairTransport P023Selected
open P023LocalCochains P023SelectedIntegration P023SelectedCohomology
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

/-- The absolute ordinary comparison is the same original pair map after
transport, in every cochain degree. -/
theorem absolute_comparison_pullback (k : ℕ)
    (u : Cochain (ordinarySimplicial (Open x d n hn S a hS J hJa)) k) :
    P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa k
      ((P013Local.absoluteInclusion x d n hn
        (P023OriginalLocalIntegration.inclusion x d n (Open x d n hn S a hS J hJa))).f k ≫ u) =
    (SSet.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J).right rationalCoeff).f k ≫
      P023SelectedCochains.ordinaryAbsolute x d n hn S a hS J hJa k u :=
  P023SelectedCochains.cochainIso_naturality _ _ _ _
    (P023Results.absolute_chain_square
      (inverse_inclusion_naturality x d n hn S a hS J hJa)) k u

/-- The literal selected SC22 integral, restricted to degree-zero kernels. -/
def integrationH0 : P023Comparison.FormsH0 x d n hn (Open x d n hn S a hS J hJa) →
    P023Comparison.CochainH0 (selectedAdmissiblePair x d n hn S a J).right :=
  fun f => ⟨absolute x d n hn S a hS J hJa 0 f.val, by
    rw [absolute_stokes,f.property]
    exact (absoluteLinear x d n hn S a hS J hJa 1).map_zero⟩

/-- The literal contravariant original comparison, restricted to H⁰. -/
def ordinaryComparisonH0 : P023Comparison.CochainH0 (selectedOrdinaryPair x d n hn S a J).right →
    P023Comparison.CochainH0 (selectedAdmissiblePair x d n hn S a J).right :=
  fun u => ⟨cochainPullback (selectedAdmissibleInclusion x d n hn S a J).right 0 u.val, by
    rw [← cochainPullback_d,u.property]
    exact comp_zero⟩

variable (b : Open x d n hn S a hS J hJa)
    (P : ℝ × (Open x d n hn S a hS J hJa) → (Open x d n hn S a hS J hJa))
    (A : P023Forms.AbsoluteData x d n hn (Open x d n hn S a hS J hJa) b P)
    (E : Set (Open x d n hn S a hS J hJa))
    (H : (ContinuousMap.id (Open x d n hn S a hS J hJa)).Homotopy (ContinuousMap.const _ b))
    (hE : ∀ (t : unitInterval) (y : Open x d n hn S a hS J hJa), y ∈ E → H (t,y) ∈ E)
    (cert : P013Local.Certificate x d n hn E
      (P023OriginalLocalIntegration.inclusion x d n (Open x d n hn S a hS J hJa)) b H hE)

/-- This equivalence has the actual selected integral as its value. -/
def integrationH0Equiv : P023Comparison.FormsH0 x d n hn (Open x d n hn S a hS J hJa) ≃
    P023Comparison.CochainH0 (selectedAdmissiblePair x d n hn S a J).right :=
  (P023Comparison.integrationH0Equiv x d n hn (Open x d n hn S a hS J hJa)
    b P A E H hE cert).trans (chainH0Iso (admissibleAbsoluteIso x d n hn S a hS J hJa))

theorem integrationH0Equiv_value
    (f : P023Comparison.FormsH0 x d n hn (Open x d n hn S a hS J hJa)) :
    (integrationH0Equiv x d n hn S a hS J hJa b P A E H hE cert f).val =
      absolute x d n hn S a hS J hJa 0 f.val := by
  change P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa 0
    ((P023Comparison.integrationH0Equiv x d n hn (Open x d n hn S a hS J hJa)
      b P A E H hE cert f).val) = _
  rw [P023Comparison.integrationH0Equiv_value]
  rfl

/-- This equivalence has the original selected comparison as its value. -/
def ordinaryComparisonH0Equiv :
    P023Comparison.CochainH0 (selectedOrdinaryPair x d n hn S a J).right ≃
    P023Comparison.CochainH0 (selectedAdmissiblePair x d n hn S a J).right :=
  (chainH0Iso (ordinaryAbsoluteIso x d n hn S a hS J hJa)).symm.trans
    ((P023Comparison.ordinaryComparisonH0Equiv x d n hn (Open x d n hn S a hS J hJa)
      b E H hE cert).trans (chainH0Iso (admissibleAbsoluteIso x d n hn S a hS J hJa)))

theorem ordinaryComparisonH0Equiv_value
    (u : P023Comparison.CochainH0 (selectedOrdinaryPair x d n hn S a J).right) :
    (ordinaryComparisonH0Equiv x d n hn S a hS J hJa b E H hE cert u).val =
      cochainPullback (selectedAdmissibleInclusion x d n hn S a J).right 0 u.val := by
  change P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa 0
    ((P023Comparison.ordinaryComparisonH0Equiv x d n hn (Open x d n hn S a hS J hJa)
      b E H hE cert ((chainH0Iso (ordinaryAbsoluteIso x d n hn S a hS J hJa)).symm u)).val) = _
  rw [P023Comparison.ordinaryComparisonH0Equiv_value]
  rw [absolute_comparison_pullback]
  change _ ≫ (P023SelectedCochains.ordinaryAbsolute x d n hn S a hS J hJa 0)
    ((P023SelectedCochains.ordinaryAbsolute x d n hn S a hS J hJa 0).symm u.val) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include A E H hE cert in
theorem integrationH0_bijective : Function.Bijective (integrationH0 x d n hn S a hS J hJa) := by
  have he : integrationH0 x d n hn S a hS J hJa =
      (integrationH0Equiv x d n hn S a hS J hJa b P A E H hE cert : _ → _) := by
    funext f
    apply Subtype.ext
    exact (integrationH0Equiv_value x d n hn S a hS J hJa b P A E H hE cert f).symm
  rw [he]
  exact (integrationH0Equiv x d n hn S a hS J hJa b P A E H hE cert).bijective

include E H hE cert in
theorem ordinaryComparisonH0_bijective : Function.Bijective (ordinaryComparisonH0 x d n hn S a J) := by
  have he : ordinaryComparisonH0 x d n hn S a J =
      (ordinaryComparisonH0Equiv x d n hn S a hS J hJa b E H hE cert : _ → _) := by
    funext u
    apply Subtype.ext
    exact (ordinaryComparisonH0Equiv_value x d n hn S a hS J hJa b E H hE cert u).symm
  rw [he]
  exact (ordinaryComparisonH0Equiv x d n hn S a hS J hJa b E H hE cert).bijective

include A E H hE cert in
/-- Positive exactness on all three original local complexes, now literally
on the selected P013 ordinary/admissible chain carriers. -/
theorem positive_exact (k : ℕ) :
    (∀ f : localForms x d n hn (Open x d n hn S a hS J hJa) (k+1),
      localD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
      ∃ eta, localD x d n hn (Open x d n hn S a hS J hJa) k eta = f) ∧
    (∀ u : Cochain (selectedOrdinaryPair x d n hn S a J).right (k+1),
      cochainD (selectedOrdinaryPair x d n hn S a J).right (k+1) u = 0 →
      ∃ eta, cochainD (selectedOrdinaryPair x d n hn S a J).right k eta = u) ∧
    (∀ u : Cochain (selectedAdmissiblePair x d n hn S a J).right (k+1),
      cochainD (selectedAdmissiblePair x d n hn S a J).right (k+1) u = 0 →
      ∃ eta, cochainD (selectedAdmissiblePair x d n hn S a J).right k eta = u) := by
  have hs := P023Comparison.absolute_positive_exact x d n hn (Open x d n hn S a hS J hJa)
    b P A E H hE cert k
  exact ⟨hs.1,positive_exact_of_iso (ordinaryAbsoluteIso x d n hn S a hS J hJa) k hs.2.1,
    positive_exact_of_iso (admissibleAbsoluteIso x d n hn S a hS J hJa) k hs.2.2⟩

/-- The selected primitive is the image of the same actual DR01 integral. -/
theorem integral_primitive (k : ℕ)
    (f : localForms x d n hn (Open x d n hn S a hS J hJa) (k+1))
    (hf : localD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0) :
    localD x d n hn (Open x d n hn S a hS J hJa) k (A.K k f) = f ∧
    cochainD (selectedAdmissiblePair x d n hn S a J).right k
      (absolute x d n hn S a hS J hJa k (A.K k f)) =
      absolute x d n hn S a hS J hJa (k+1) f := by
  have he := P023Forms.positive_primitive A k f hf
  exact ⟨he,(absolute_stokes x d n hn S a hS J hJa k (A.K k f)).trans
    (congrArg (absolute x d n hn S a hS J hJa (k+1)) he)⟩

section Boundary
local instance : ∀ k, AddCommGroup (localForms x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (localForms x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, AddCommGroup (localRelative x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (localRelative x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
variable (L : ActualLocalDR01Data x d n hn (Open x d n hn S a hS J hJa))
    (certB : P023Comparison.BoundaryCertificate x d n hn (Open x d n hn S a hS J hJa) L)

include certB in
theorem boundary_positive_exact (k : ℕ) :
    (∀ f : localRelative x d n hn (Open x d n hn S a hS J hJa) (k+1),
      localRelativeD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
      ∃ eta, localRelativeD x d n hn (Open x d n hn S a hS J hJa) k eta = f) ∧
    (∀ u : RelativeCochain (selectedOrdinaryPair x d n hn S a J) (k+1),
      relativeCochainD (selectedOrdinaryPair x d n hn S a J) (k+1) u = 0 →
      ∃ eta, relativeCochainD (selectedOrdinaryPair x d n hn S a J) k eta = u) ∧
    (∀ u : RelativeCochain (selectedAdmissiblePair x d n hn S a J) (k+1),
      relativeCochainD (selectedAdmissiblePair x d n hn S a J) (k+1) u = 0 →
      ∃ eta, relativeCochainD (selectedAdmissiblePair x d n hn S a J) k eta = u) := by
  have hs := P023Comparison.boundary_positive_exact x d n hn (Open x d n hn S a hS J hJa) L certB k
  exact ⟨hs.1,positive_exact_of_iso (ordinaryRelativeIso x d n hn S a hS J hJa) k hs.2.1,
    positive_exact_of_iso (admissibleRelativeIso x d n hn S a hS J hJa) k hs.2.2⟩

include certB in
theorem boundary_closed_zero :
    (∀ f : localRelative x d n hn (Open x d n hn S a hS J hJa) 0,
      localRelativeD x d n hn (Open x d n hn S a hS J hJa) 0 f = 0 → f = 0) ∧
    (∀ u : RelativeCochain (selectedOrdinaryPair x d n hn S a J) 0,
      relativeCochainD (selectedOrdinaryPair x d n hn S a J) 0 u = 0 → u = 0) ∧
    (∀ u : RelativeCochain (selectedAdmissiblePair x d n hn S a J) 0,
      relativeCochainD (selectedAdmissiblePair x d n hn S a J) 0 u = 0 → u = 0) := by
  have hs := P023Comparison.boundary_closed_zero x d n hn (Open x d n hn S a hS J hJa) L certB
  exact ⟨hs.1,closed_zero_of_iso (ordinaryRelativeIso x d n hn S a hS J hJa) hs.2.1,
    closed_zero_of_iso (admissibleRelativeIso x d n hn S a hS J hJa) hs.2.2⟩

theorem relative_integral_primitive (k : ℕ)
    (f : localRelative x d n hn (Open x d n hn S a hS J hJa) (k+1))
    (hf : localRelativeD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0) :
    localRelativeD x d n hn (Open x d n hn S a hS J hJa) k (L.Krel k f) = f ∧
    relativeCochainD (selectedAdmissiblePair x d n hn S a J) k
      (relative x d n hn S a hS J hJa k (L.Krel k f)) =
      relative x d n hn S a hS J hJa (k+1) f := by
  have he := P023Forms.relative_primitive (Open x d n hn S a hS J hJa) L k f hf
  exact ⟨he,(relative_stokes x d n hn S a hS J hJa k (L.Krel k f)).trans
    (congrArg (relative x d n hn S a hS J hJa (k+1)) he)⟩
end Boundary

#print axioms absolute_comparison_pullback
#print axioms integrationH0Equiv_value
#print axioms ordinaryComparisonH0Equiv_value
#print axioms integrationH0_bijective
#print axioms ordinaryComparisonH0_bijective
#print axioms positive_exact
#print axioms integral_primitive
#print axioms boundary_positive_exact
#print axioms boundary_closed_zero
#print axioms relative_integral_primitive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedComparison
