import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntegerSiteIsomorphism
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarEnds

/-! Arbitrary topological relative complex line bundles and genuine candidate bridges.
All four complete propositions below passed their original type gate before the
three routine bridge proofs were authored. The all-class surjectivity statement
remains only a target and is not proved by the candidate bridges.
The family E is unrestricted; no integer tuple or classification witness is a field.
The framing is supplied on the actual retained collars. Relative isomorphisms
preserve its restriction at actual collar time zero. A future smooth analytic
admissibility carrier must retain its own full boundary/asymptotic requirements;
this topological auxiliary carrier makes no assertion about that analytic class.
Development compilation is recorded separately from the fresh final type/axiom audit. -/
noncomputable section
open Set Function Bundle
open scoped Topology
set_option autoImplicit false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
universe u v
variable {K : Representative}

structure GlobalTopologicalRelativeLineFraming (d : ImmersedDisk K)
    (E : GlobalBlowup d → Type u)
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
    [∀ q, TopologicalSpace (E q)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] where
  outer : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → GlobalBlowup d)
  inner : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → GlobalBlowup d)
  outer_linear : outer.IsLinear ℂ
  inner_linear : inner.IsLinear ℂ
  outer_collar : range (globalOuterCollar d) ⊆ outer.baseSet
  inner_collar : range (globalInnerCollar d) ⊆ inner.baseSet

attribute [instance] GlobalTopologicalRelativeLineFraming.outer_linear
  GlobalTopologicalRelativeLineFraming.inner_linear

structure GlobalTopologicalLineBundleIso (d : ImmersedDisk K)
    (E : GlobalBlowup d → Type u) (F : GlobalBlowup d → Type v)
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
    [∀ q, TopologicalSpace (E q)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [∀ q, AddCommGroup (F q)] [∀ q, Module ℂ (F q)]
    [∀ q, TopologicalSpace (F q)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] where
  fiberEquiv : ∀ q : GlobalBlowup d, E q ≃L[ℂ] F q
  continuous_total : Continuous
    (fun p : TotalSpace ℂ E => (⟨p.proj, fiberEquiv p.proj p.2⟩ : TotalSpace ℂ F))
  continuous_total_inverse : Continuous
    (fun p : TotalSpace ℂ F => (⟨p.proj, (fiberEquiv p.proj).symm p.2⟩ : TotalSpace ℂ E))

structure GlobalTopologicalRelativeLineIso (d : ImmersedDisk K)
    (E : GlobalBlowup d → Type u) (F : GlobalBlowup d → Type v)
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
    [∀ q, TopologicalSpace (E q)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [∀ q, AddCommGroup (F q)] [∀ q, Module ℂ (F q)]
    [∀ q, TopologicalSpace (F q)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    (τE : GlobalTopologicalRelativeLineFraming d E)
    (τF : GlobalTopologicalRelativeLineFraming d F)
    extends GlobalTopologicalLineBundleIso d E F where
  outer_boundary : ∀ s : UnitS3,
    fiberEquiv (globalOuterCollar d (s, globalCollarTimeZero d))
      (τE.outer.symmL ℂ (globalOuterCollar d (s, globalCollarTimeZero d)) 1) =
    τF.outer.symmL ℂ (globalOuterCollar d (s, globalCollarTimeZero d)) 1
  inner_boundary : ∀ s : UnitS3,
    fiberEquiv (globalInnerCollar d (s, globalCollarTimeZero d))
      (τE.inner.symmL ℂ (globalInnerCollar d (s, globalCollarTimeZero d)) 1) =
    τF.inner.symmL ℂ (globalInnerCollar d (s, globalCollarTimeZero d)) 1

/- Candidate membership: its actual all-exterior chart frames both entire collars. -/
#check ∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ),
  ∃ τ : GlobalTopologicalRelativeLineFraming d (GlobalIntegerSiteFiber d n),
    τ.outer = globalIntegerSiteTrivialization d n (fun _ => none) ∧
    τ.inner = globalIntegerSiteTrivialization d n (fun _ => none)

/- Exact agreement of the unrestricted iso notion with the existing candidate iso. -/
#check ∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ),
  Nonempty (GlobalTopologicalLineBundleIso d (GlobalIntegerSiteFiber d n)
    (GlobalIntegerSiteFiber d m)) ↔ Nonempty (GlobalIntegerSiteBundleIso d n m)

/- Injectivity for arbitrary genuine isomorphisms between actual candidates. -/
#check ∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ),
  Nonempty (GlobalTopologicalLineBundleIso d (GlobalIntegerSiteFiber d n)
    (GlobalIntegerSiteFiber d m)) ↔ n = m

/- The still-unproved all-bundle relative classification target, with explicit
actual boundary frame equality. This #check asserts no existence theorem. -/
#check ∀ (d : ImmersedDisk K) (E : GlobalBlowup d → Type u)
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
    [∀ q, TopologicalSpace (E q)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (τ : GlobalTopologicalRelativeLineFraming d E),
  ∃ (n : ActualDoublePoint d → ℤ)
    (e : GlobalTopologicalLineBundleIso d E (GlobalIntegerSiteFiber d n)),
    (∀ s : UnitS3,
      e.fiberEquiv (globalOuterCollar d (s, globalCollarTimeZero d))
        (τ.outer.symmL ℂ (globalOuterCollar d (s, globalCollarTimeZero d)) 1) =
      globalIntegerSiteUnitFrame d n (fun _ => none)
        (globalOuterCollar d (s, globalCollarTimeZero d))) ∧
    (∀ s : UnitS3,
      e.fiberEquiv (globalInnerCollar d (s, globalCollarTimeZero d))
        (τ.inner.symmL ℂ (globalInnerCollar d (s, globalCollarTimeZero d)) 1) =
      globalIntegerSiteUnitFrame d n (fun _ => none)
        (globalInnerCollar d (s, globalCollarTimeZero d)))

/-- The actual all-exterior product chart supplies a genuine complex-linear
framing over both complete retained collars of each integer candidate. -/
theorem globalIntegerSite_exists_topological_relative_framing :
    ∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ),
      ∃ τ : GlobalTopologicalRelativeLineFraming d (GlobalIntegerSiteFiber d n),
        τ.outer = globalIntegerSiteTrivialization d n (fun _ => none) ∧
        τ.inner = globalIntegerSiteTrivialization d n (fun _ => none) := by
  intro d n
  refine ⟨{
    outer := globalIntegerSiteTrivialization d n (fun _ => none)
    inner := globalIntegerSiteTrivialization d n (fun _ => none)
    outer_linear := inferInstance
    inner_linear := inferInstance
    outer_collar := ?_
    inner_collar := ?_ }, rfl, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact globalIntegerSiteExterior_outer_collar d p
  · rintro _ ⟨p, rfl⟩
    exact globalIntegerSiteExterior_inner_collar d p

/-- The arbitrary-line iso carrier specializes exactly to the already proved
candidate iso carrier, with both actual total-space continuity requirements. -/
theorem globalTopologicalLineBundleIso_candidate_iff :
    ∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ),
      Nonempty (GlobalTopologicalLineBundleIso d (GlobalIntegerSiteFiber d n)
        (GlobalIntegerSiteFiber d m)) ↔ Nonempty (GlobalIntegerSiteBundleIso d n m) := by
  intro d n m
  constructor
  · rintro ⟨e⟩
    exact ⟨{
      fiberEquiv := e.fiberEquiv
      continuous_total := e.continuous_total
      continuous_total_inverse := e.continuous_total_inverse }⟩
  · rintro ⟨e⟩
    exact ⟨{
      fiberEquiv := e.fiberEquiv
      continuous_total := e.continuous_total
      continuous_total_inverse := e.continuous_total_inverse }⟩

/-- Genuine complex-linear isomorphisms between the actual candidates force the
same integer tuple. This establishes injection, not surjection onto all bundles. -/
theorem globalTopologicalLineBundleIso_candidate_indices_iff :
    ∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ),
      Nonempty (GlobalTopologicalLineBundleIso d (GlobalIntegerSiteFiber d n)
        (GlobalIntegerSiteFiber d m)) ↔ n = m := by
  intro d n m
  rw [globalTopologicalLineBundleIso_candidate_iff, globalIntegerSiteBundleIso_nonempty_iff]

end KnotHolonomy.Dots.Development.ImmersedCobordism
