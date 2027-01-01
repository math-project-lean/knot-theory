import P023SelectedComparison
import P023SelectedIntegrationGlobal
import P023SelectedCoefficients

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
open DR01 GC01 SC20Actual SC22 P013Actual P023PairTransport P023Selected
open P023SelectedIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

/-- Original selected integration, including its actual maps, original
quotient and restriction maps, global SC22 readback, and rational unit. -/
structure SelectedIntegrationResults : Prop where
  absolute_linear : ∀ (k : ℕ) (f : localForms x d n hn (Open x d n hn S a hS J hJa) k),
    absoluteLinear x d n hn S a hS J hJa k f = absolute x d n hn S a hS J hJa k f
  relative_linear : ∀ (k : ℕ) (f : localRelative x d n hn (Open x d n hn S a hS J hJa) k),
    relativeLinear x d n hn S a hS J hJa k f = relative x d n hn S a hS J hJa k f
  absolute_stokes : ∀ (k : ℕ) (f : localForms x d n hn (Open x d n hn S a hS J hJa) k),
    cochainD (selectedAdmissiblePair x d n hn S a J).right k (absolute x d n hn S a hS J hJa k f) =
      absolute x d n hn S a hS J hJa (k+1) (localD x d n hn (Open x d n hn S a hS J hJa) k f)
  relative_stokes : ∀ (k : ℕ) (f : localRelative x d n hn (Open x d n hn S a hS J hJa) k),
    relativeCochainD (selectedAdmissiblePair x d n hn S a J) k (relative x d n hn S a hS J hJa k f) =
      relative x d n hn S a hS J hJa (k+1) (localRelativeD x d n hn (Open x d n hn S a hS J hJa) k f)
  quotient_descent : ∀ (k : ℕ) (f : localRelative x d n hn (Open x d n hn S a hS J hJa) k),
    ((selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff).f k ≫
      relative x d n hn S a hS J hJa k f = absolute x d n hn S a hS J hJa k f.val
  zero_value : ∀ (f : localForms x d n hn (Open x d n hn S a hS J hJa) 0)
      (b : Open x d n hn S a hS J hJa),
    (absolute x d n hn S a hS J hJa 0 f).hom
      (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)) =
      f.val b (fun i => Fin.elim0 i)
  constant_value : ∀ (c : ℂ) (b : Open x d n hn S a hS J hJa),
    (absolute x d n hn S a hS J hJa 0
      (localConstantZeroForm x d n hn (Open x d n hn S a hS J hJa) c)).hom
      (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)) = c
  constant_cochain : ∀ c : ℂ,
    absolute x d n hn S a hS J hJa 0 (localConstantZeroForm x d n hn (Open x d n hn S a hS J hJa) c) =
      P023Cochain.constantCochain (selectedAdmissiblePair x d n hn S a J).right 0 c
  absolute_global : ∀ (k : ℕ) (f : SC01.OmegaF x d n hn k),
    cochainPullback (selectedIntoCapAdmissible x d n hn S a J).right k
      ((actualSC22Data x d n hn).absolute k f) =
      absolute x d n hn S a hS J hJa k (restrictFilled x d n hn (Open x d n hn S a hS J hJa) k f)
  relative_global : ∀ (k : ℕ) (f : SC01.Erel x d n hn k),
    (SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff).f k ≫
      ((actualSC22Data x d n hn).relative k f) =
      relative x d n hn S a hS J hJa k (restrictRelative x d n hn (Open x d n hn S a hS J hJa) k f)
  absolute_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true)))
      (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K)
      (k : ℕ) (f : localForms x d n hn (Open x d n hn S a hS J hJa) k),
    cochainPullback (selectedRestrictionAdmissible x d n hn S a hJK).right k
      (absolute x d n hn S a hS J hJa k f) = absolute x d n hn S a hS K hKa k
        (P023Forms.restriction x d n hn (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
          (open_antitone x d n hn S a hS J K hJa hKa hJK) k f)
  relative_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true)))
      (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K)
      (k : ℕ) (f : localRelative x d n hn (Open x d n hn S a hS J hJa) k),
    (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff).f k ≫
      relative x d n hn S a hS J hJa k f = relative x d n hn S a hS K hKa k
        (P023Forms.relativeRestriction x d n hn (Open x d n hn S a hS J hJa) (Open x d n hn S a hS K hKa)
          (open_antitone x d n hn S a hS J K hJa hKa hJK) k f)

/-- No geometric or cohomological conclusion is a constructor premise. -/
def actualSelectedIntegrationResults : SelectedIntegrationResults x d n hn S a hS J hJa where
  absolute_linear := fun _ _ => rfl
  relative_linear := fun _ _ => rfl
  absolute_stokes := P023SelectedIntegration.absolute_stokes x d n hn S a hS J hJa
  relative_stokes := P023SelectedIntegration.relative_stokes x d n hn S a hS J hJa
  quotient_descent := P023SelectedIntegration.relative_forget x d n hn S a hS J hJa
  zero_value := P023SelectedIntegration.zero_value x d n hn S a hS J hJa
  constant_value := P023SelectedIntegration.constant_value x d n hn S a hS J hJa
  constant_cochain := P023SelectedIntegration.constant_cochain x d n hn S a hS J hJa
  absolute_global := P023SelectedIntegration.absolute_global x d n hn S a hS J hJa
  relative_global := P023SelectedIntegration.relative_global x d n hn S a hS J hJa
  absolute_restriction := fun K hKa hJK => P023SelectedIntegration.absolute_natural x d n hn S a hS J K hJa hKa hJK
  relative_restriction := fun K hKa hJK => P023SelectedIntegration.relative_natural x d n hn S a hS J K hJa hKa hJK

variable (b : Open x d n hn S a hS J hJa)
    (P : ℝ × (Open x d n hn S a hS J hJa) → (Open x d n hn S a hS J hJa))
    (A : P023Forms.AbsoluteData x d n hn (Open x d n hn S a hS J hJa) b P)
    (E : Set (Open x d n hn S a hS J hJa))
    (H : (ContinuousMap.id (Open x d n hn S a hS J hJa)).Homotopy (ContinuousMap.const _ b))
    (hE : ∀ (t : unitInterval) (y : Open x d n hn S a hS J hJa), y ∈ E → H (t,y) ∈ E)

/-- Cohomological comparison on the literal selected ordinary/admissible
carriers, with the same point, homotopy and DR01 integral. -/
structure SelectedAbsoluteResults : Prop where
  certificate : P013Local.Certificate x d n hn E
    (P023OriginalLocalIntegration.inclusion x d n (Open x d n hn S a hS J hJa)) b H hE
  ordinary_closed_zero : ∀ u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0,
    cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0 →
    u = P023Cochain.constantCochain (selectedOrdinaryPair x d n hn S a J).right 0
      (u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b))))
  admissible_closed_zero : ∀ u : Cochain (selectedAdmissiblePair x d n hn S a J).right 0,
    cochainD (selectedAdmissiblePair x d n hn S a J).right 0 u = 0 →
    u = P023Cochain.constantCochain (selectedAdmissiblePair x d n hn S a J).right 0
      (u.hom (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)))
  ordinary_closed_zero_unique : ∀ u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0,
    cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0 →
    ∃! c : ℂ, u = P023Cochain.constantCochain (selectedOrdinaryPair x d n hn S a J).right 0 c
  admissible_closed_zero_unique : ∀ u : Cochain (selectedAdmissiblePair x d n hn S a J).right 0,
    cochainD (selectedAdmissiblePair x d n hn S a J).right 0 u = 0 →
    ∃! c : ℂ, u = P023Cochain.constantCochain (selectedAdmissiblePair x d n hn S a J).right 0 c
  ordinary_integral : ∀ (f : localForms x d n hn (Open x d n hn S a hS J hJa) 0),
    localD x d n hn (Open x d n hn S a hS J hJa) 0 f = 0 →
    ∀ (u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0),
      cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0 →
      u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b))) = f.val b (fun i => Fin.elim0 i) →
      cochainPullback (selectedAdmissibleInclusion x d n hn S a J).right 0 u =
        absolute x d n hn S a hS J hJa 0 f
  ordinary_coefficient_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true)))
      (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
      (hJK : J ⊆ K) (bK : Open x d n hn S a hS K hKa)
      (u : Cochain (selectedOrdinaryPair x d n hn S a J).right 0),
    cochainD (selectedOrdinaryPair x d n hn S a J).right 0 u = 0 →
    (cochainPullback (selectedRestrictionOrdinary x d n hn S a hJK).right 0 u).hom
      (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a K))
        (openToSelected x d n hn S a hS K hKa bK))) =
      u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b)))
  admissible_coefficient_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true)))
      (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
      (hJK : J ⊆ K) (bK : Open x d n hn S a hS K hKa)
      (u : Cochain (selectedAdmissiblePair x d n hn S a J).right 0),
    cochainD (selectedAdmissiblePair x d n hn S a J).right 0 u = 0 →
    (cochainPullback (selectedRestrictionAdmissible x d n hn S a hJK).right 0 u).hom
      (P013PointReceiver.localUnit0 x d n hn S a K (openToSelected x d n hn S a hS K hKa bK)) =
      u.hom (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b))
  integration_H0_bijective : Function.Bijective (P023SelectedComparison.integrationH0 x d n hn S a hS J hJa)
  comparison_H0_bijective : Function.Bijective (P023SelectedComparison.ordinaryComparisonH0 x d n hn S a J)
  integral_closed_zero : ∀ f : localForms x d n hn (Open x d n hn S a hS J hJa) 0,
    localD x d n hn (Open x d n hn S a hS J hJa) 0 f = 0 →
    absolute x d n hn S a hS J hJa 0 f =
      P023Cochain.constantCochain (selectedAdmissiblePair x d n hn S a J).right 0
        (f.val b (fun i => Fin.elim0 i))
  positive_exact : ∀ k : ℕ,
    (∀ f : localForms x d n hn (Open x d n hn S a hS J hJa) (k+1),
      localD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
      ∃ eta, localD x d n hn (Open x d n hn S a hS J hJa) k eta = f) ∧
    (∀ u : Cochain (selectedOrdinaryPair x d n hn S a J).right (k+1),
      cochainD (selectedOrdinaryPair x d n hn S a J).right (k+1) u = 0 →
      ∃ eta, cochainD (selectedOrdinaryPair x d n hn S a J).right k eta = u) ∧
    (∀ u : Cochain (selectedAdmissiblePair x d n hn S a J).right (k+1),
      cochainD (selectedAdmissiblePair x d n hn S a J).right (k+1) u = 0 →
      ∃ eta, cochainD (selectedAdmissiblePair x d n hn S a J).right k eta = u)
  integral_primitive : ∀ (k : ℕ) (f : localForms x d n hn (Open x d n hn S a hS J hJa) (k+1)),
    localD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
    localD x d n hn (Open x d n hn S a hS J hJa) k (A.K k f) = f ∧
    cochainD (selectedAdmissiblePair x d n hn S a J).right k (absolute x d n hn S a hS J hJa k (A.K k f)) =
      absolute x d n hn S a hS J hJa (k+1) f

def actualSelectedAbsoluteResults
    (cert : P013Local.Certificate x d n hn E
      (P023OriginalLocalIntegration.inclusion x d n (Open x d n hn S a hS J hJa)) b H hE) :
    SelectedAbsoluteResults x d n hn S a hS J hJa b P A E H hE where
  certificate := cert
  ordinary_closed_zero := P023SelectedCoefficients.ordinary_closed_zero_constant x d n hn S a hS J hJa E b H hE
  admissible_closed_zero := P023SelectedCoefficients.admissible_closed_zero_constant x d n hn S a hS J hJa E b H hE cert
  ordinary_closed_zero_unique := by
    intro u hu
    refine ⟨u.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
      (openToSelected x d n hn S a hS J hJa b))),
      P023SelectedCoefficients.ordinary_closed_zero_constant x d n hn S a hS J hJa E b H hE u hu,?_⟩
    intro c hc
    have hv := congrArg (fun z : Cochain (selectedOrdinaryPair x d n hn S a J).right 0 =>
      z.hom (DR03.unit0 _ (DR03.point0 (TopCat.of (DR03.selectedLocal x d n hn S a J))
        (openToSelected x d n hn S a hS J hJa b)))) hc
    rw [P023SelectedCoefficients.ordinary_constant_unit] at hv
    exact hv.symm
  admissible_closed_zero_unique := by
    intro u hu
    refine ⟨u.hom (P013PointReceiver.localUnit0 x d n hn S a J
      (openToSelected x d n hn S a hS J hJa b)),
      P023SelectedCoefficients.admissible_closed_zero_constant x d n hn S a hS J hJa E b H hE cert u hu,?_⟩
    intro c hc
    have hv := congrArg (fun z : Cochain (selectedAdmissiblePair x d n hn S a J).right 0 =>
      z.hom (P013PointReceiver.localUnit0 x d n hn S a J
        (openToSelected x d n hn S a hS J hJa b))) hc
    rw [P023SelectedCoefficients.admissible_constant_unit] at hv
    exact hv.symm
  ordinary_integral := by
    intro f hf u hu hc
    rw [P023SelectedCoefficients.ordinary_closed_zero_constant x d n hn S a hS J hJa E b H hE u hu,
      P023Comparison.constant_pullback,hc]
    rw [P023Forms.closed_eq_constant A f hf]
    exact (P023SelectedIntegration.constant_cochain x d n hn S a hS J hJa _).symm
  ordinary_coefficient_restriction := P023SelectedCoefficients.ordinary_coefficient_restriction x d n hn S a hS J hJa E b H hE
  admissible_coefficient_restriction := P023SelectedCoefficients.admissible_coefficient_restriction x d n hn S a hS J hJa E b H hE cert
  integration_H0_bijective := P023SelectedComparison.integrationH0_bijective x d n hn S a hS J hJa b P A E H hE cert
  comparison_H0_bijective := P023SelectedComparison.ordinaryComparisonH0_bijective x d n hn S a hS J hJa b E H hE cert
  integral_closed_zero := by
    intro f hf
    rw [P023Forms.closed_eq_constant A f hf]
    exact P023SelectedIntegration.constant_cochain x d n hn S a hS J hJa _
  positive_exact := P023SelectedComparison.positive_exact x d n hn S a hS J hJa b P A E H hE cert
  integral_primitive := P023SelectedComparison.integral_primitive x d n hn S a hS J hJa b P A

section Boundary
local instance : ∀ k, AddCommGroup (localForms x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (localForms x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, AddCommGroup (localRelative x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
local instance : ∀ k, Module ℂ (localRelative x d n hn (Open x d n hn S a hS J hJa) k) := fun _ => inferInstance
variable (L : ActualLocalDR01Data x d n hn (Open x d n hn S a hS J hJa))

/-- Actual boundary-relative acyclicity on each original selected quotient;
the primitive is the retained DR01 Krel. -/
structure SelectedBoundaryResults : Prop where
  certificate : P023Comparison.BoundaryCertificate x d n hn (Open x d n hn S a hS J hJa) L
  positive_exact : ∀ k : ℕ,
    (∀ f : localRelative x d n hn (Open x d n hn S a hS J hJa) (k+1),
      localRelativeD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
      ∃ eta, localRelativeD x d n hn (Open x d n hn S a hS J hJa) k eta = f) ∧
    (∀ u : RelativeCochain (selectedOrdinaryPair x d n hn S a J) (k+1),
      relativeCochainD (selectedOrdinaryPair x d n hn S a J) (k+1) u = 0 →
      ∃ eta, relativeCochainD (selectedOrdinaryPair x d n hn S a J) k eta = u) ∧
    (∀ u : RelativeCochain (selectedAdmissiblePair x d n hn S a J) (k+1),
      relativeCochainD (selectedAdmissiblePair x d n hn S a J) (k+1) u = 0 →
      ∃ eta, relativeCochainD (selectedAdmissiblePair x d n hn S a J) k eta = u)
  closed_zero :
    (∀ f : localRelative x d n hn (Open x d n hn S a hS J hJa) 0,
      localRelativeD x d n hn (Open x d n hn S a hS J hJa) 0 f = 0 → f = 0) ∧
    (∀ u : RelativeCochain (selectedOrdinaryPair x d n hn S a J) 0,
      relativeCochainD (selectedOrdinaryPair x d n hn S a J) 0 u = 0 → u = 0) ∧
    (∀ u : RelativeCochain (selectedAdmissiblePair x d n hn S a J) 0,
      relativeCochainD (selectedAdmissiblePair x d n hn S a J) 0 u = 0 → u = 0)
  integral_primitive : ∀ (k : ℕ) (f : localRelative x d n hn (Open x d n hn S a hS J hJa) (k+1)),
    localRelativeD x d n hn (Open x d n hn S a hS J hJa) (k+1) f = 0 →
    localRelativeD x d n hn (Open x d n hn S a hS J hJa) k (L.Krel k f) = f ∧
    relativeCochainD (selectedAdmissiblePair x d n hn S a J) k (relative x d n hn S a hS J hJa k (L.Krel k f)) =
      relative x d n hn S a hS J hJa (k+1) f
  zero_integral : ∀ f : localRelative x d n hn (Open x d n hn S a hS J hJa) 0,
    localRelativeD x d n hn (Open x d n hn S a hS J hJa) 0 f = 0 →
    f = 0 ∧ relative x d n hn S a hS J hJa 0 f = 0

def actualSelectedBoundaryResults
    (certB : P023Comparison.BoundaryCertificate x d n hn (Open x d n hn S a hS J hJa) L) :
    SelectedBoundaryResults x d n hn S a hS J hJa L where
  certificate := certB
  positive_exact := P023SelectedComparison.boundary_positive_exact x d n hn S a hS J hJa L certB
  closed_zero := P023SelectedComparison.boundary_closed_zero x d n hn S a hS J hJa L certB
  integral_primitive := P023SelectedComparison.relative_integral_primitive x d n hn S a hS J hJa L
  zero_integral := by
    intro f hf
    have he := P023Forms.relative_zero (Open x d n hn S a hS J hJa) L f hf
    refine ⟨he,?_⟩
    rw [he]
    exact (relativeLinear x d n hn S a hS J hJa 0).map_zero
end Boundary

#print axioms actualSelectedIntegrationResults
#print axioms actualSelectedAbsoluteResults
#print axioms actualSelectedBoundaryResults
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
