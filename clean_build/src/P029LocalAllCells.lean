import P029LocalComparison
import P029ComparisonTransport

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Local
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 SC01 SC20Actual DR01 P023DR04 P023OriginalLocalIntegration
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open P029FiniteFiltration

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (s : Finset (P023DR04Labels.Label x d n hn raw))
local notation "U" => W x d n hn raw s

local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) :
    ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) :
    ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) :
    ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) :
    ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

/-- On interior cells, transport through the original trace-kernel inclusion
and original chain quotient, whose inverses exist because that face is empty. -/
theorem interior_relative_comparison (hs : s.Nonempty) (hW : Nonempty U)
    (hEmpty : openFace x d n hn U = ∅) : RelWitness x d n hn U :=
  comparison_transport
    (fun q => localRelative x d n hn U q)
    (fun q => RelativeCochain (pair x d n hn U) q)
    (fun q => localForms x d n hn U q)
    (fun q => Cochain (species x d n hn U) q)
    (fun q => (localRelativeD x d n hn U q).toAddMonoidHom)
    (relativeDAdd (pair x d n hn U))
    (fun q => (localD x d n hn U q).toAddMonoidHom)
    (cochainDAdd (species x d n hn U))
    (fun q => (relativeLinear x d n hn U q).toAddMonoidHom)
    (fun q => (absoluteLinear x d n hn U q).toAddMonoidHom)
    (fun q => (interiorFormEquiv x d n hn U hEmpty q).toAddEquiv)
    (fun q => (interiorCochainEquiv x d n hn U hEmpty q).toAddEquiv)
    (fun q a => interiorFormEquiv_d x d n hn U hEmpty q a)
    (fun q a => interiorCochainEquiv_d x d n hn U hEmpty q a)
    (fun q a => interior_integral_equiv x d n hn U hEmpty q a)
    (absolute_comparison x d n hn raw s hs hW)

/-- The dichotomy is on the actual original Raw labels, with no assumption
that every nonempty intersection touches the boundary. -/
theorem nonempty_relative_comparison (hs : s.Nonempty) (hW : Nonempty U) :
    RelWitness x d n hn U := by
  classical
  by_cases hb : ∀ i : P023DR04Labels.Label x d n hn raw, i ∈ s →
      (((rawSelected x d n hn raw).partition.index i).val).val ∉
        Set.range (actualInteriorInclusion x d n hn)
  · exact boundary_relative_comparison x d n hn raw s hs hW hb
  · push_neg at hb
    obtain ⟨i,hi,hint⟩ := hb
    exact interior_relative_comparison x d n hn raw s hs hW
      (actual_interior_face x d n hn raw s hs hW i hi hint)

variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

/-- An empty original open has no differential forms. -/
theorem empty_form_zero [IsEmpty O] (q : ℕ) (a : localForms x d n hn O q) : a = 0 := by
  apply Subtype.ext
  funext p
  exact isEmptyElim p

/-- The admissible simplices on an empty original open have no vertices. -/
theorem empty_cochain_zero [IsEmpty O] (q : ℕ)
    (a : Cochain (species x d n hn O) q) : a = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  exact isEmptyElim ((TopCat.toSSetObjEquiv (TopCat.of O) _ σ.val)
    (Classical.choice (inferInstance : Nonempty (Convexity.StdSimplex ℝ (Fin (q+1))))))

theorem empty_relative_form_zero [IsEmpty O] (q : ℕ)
    (a : localRelative x d n hn O q) : a = 0 :=
  Subtype.ext (empty_form_zero x d n hn O q a.val)

/-- The same original quotient projection detects the zero relative cochain. -/
theorem empty_relative_cochain_zero [IsEmpty O] (q : ℕ)
    (a : RelativeCochain (pair x d n hn O) q) : a = 0 := by
  apply (cancel_epi (((pair x d n hn O).chainComplexπ rationalCoeff).f q)).mp
  rw [comp_zero]
  exact empty_cochain_zero x d n hn O q (relativeForget (pair x d n hn O) q a)

theorem empty_absolute_comparison [IsEmpty O] : AbsWitness x d n hn O := by
  apply comparison_of_h0_and_positive
  · intro b _
    exact ⟨0,map_zero _,(absolute_zero x d n hn O 0).trans (empty_cochain_zero x d n hn O 0 b).symm⟩
  · intro a _ _
    exact empty_form_zero x d n hn O 0 a
  · intro q a _
    exact ⟨0,(map_zero _).trans (empty_form_zero x d n hn O (q+1) a).symm⟩
  · intro q b _
    exact ⟨0,(map_zero _).trans (empty_cochain_zero x d n hn O (q+1) b).symm⟩

theorem empty_relative_comparison [IsEmpty O] : RelWitness x d n hn O := by
  apply comparison_of_h0_and_positive
  · intro b _
    exact ⟨0,map_zero _,(relative_zero x d n hn O 0).trans (empty_relative_cochain_zero x d n hn O 0 b).symm⟩
  · intro a _ _
    exact empty_relative_form_zero x d n hn O 0 a
  · intro q a _
    exact ⟨0,(map_zero _).trans (empty_relative_form_zero x d n hn O (q+1) a).symm⟩
  · intro q b _
    exact ⟨0,(map_zero _).trans (empty_relative_cochain_zero x d n hn O (q+1) b).symm⟩

/-- Absolute comparison for every nonempty finite label set, including
geometrically empty intersections. -/
theorem all_absolute_comparison (hs : s.Nonempty) : AbsWitness x d n hn U := by
  classical
  by_cases hW : Nonempty U
  · exact absolute_comparison x d n hn raw s hs hW
  · letI : IsEmpty U := not_nonempty_iff.mp hW
    exact empty_absolute_comparison x d n hn U

/-- Relative comparison for every original Čech cell, with the fixed actual
boundary in all three cases: empty, interior, and boundary. -/
theorem all_relative_comparison (hs : s.Nonempty) : RelWitness x d n hn U := by
  classical
  by_cases hW : Nonempty U
  · exact nonempty_relative_comparison x d n hn raw s hs hW
  · letI : IsEmpty U := not_nonempty_iff.mp hW
    exact empty_relative_comparison x d n hn U

#print axioms all_absolute_comparison
#print axioms all_relative_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Local
