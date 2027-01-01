import P022DR04ActualGlobalConsumer
import P029FiniteFiltration

universe uRaw36

/-! Local integration comparison on every original DR02 selected cell.
The absolute, interior-relative, and boundary-relative cases retain the
original integral, differential, trace kernel and degree-zero generator. -/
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

/-- Original cochain differential, with its additive structure exposed. -/
def cochainDAdd (S : SSet.{0}) (q : ℕ) : Cochain S q →+ Cochain S (q+1) where
  toFun := cochainD S q
  map_zero' := comp_zero
  map_add' _ _ := by apply Preadditive.comp_add

def relativeDAdd (P : SSetPair.{0}) (q : ℕ) :
    RelativeCochain P q →+ RelativeCochain P (q+1) where
  toFun := relativeCochainD P q
  map_zero' := comp_zero
  map_add' _ _ := by apply Preadditive.comp_add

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

abbrev AbsWitness (V : TopologicalSpace.Opens (SC01.Filled x d n)) :=
  ComparisonWitness
    (fun q => localForms x d n hn V q)
    (fun q => Cochain (species x d n hn V) q)
    (fun q => (localD x d n hn V q).toAddMonoidHom)
    (cochainDAdd (species x d n hn V))
    (fun q => (absoluteLinear x d n hn V q).toAddMonoidHom)

abbrev RelWitness (V : TopologicalSpace.Opens (SC01.Filled x d n)) :=
  ComparisonWitness
    (fun q => localRelative x d n hn V q)
    (fun q => RelativeCochain (pair x d n hn V) q)
    (fun q => (localRelativeD x d n hn V q).toAddMonoidHom)
    (relativeDAdd (pair x d n hn V))
    (fun q => (relativeLinear x d n hn V q).toAddMonoidHom)

/-- The genuine absolute local comparison, including its literal H⁰ map. -/
theorem absolute_comparison (hs : s.Nonempty) (hW : Nonempty U) :
    AbsWitness x d n hn U := by
  apply comparison_of_h0_and_positive
  · intro b hb
    obtain ⟨a,ha⟩ := (actual_H0_comparison x d n hn raw s hs hW).1.2 ⟨b,hb⟩
    exact ⟨a.val,a.property,congrArg Subtype.val ha⟩
  · intro a ha hfa
    have he : P023Results.integrationH0 x d n hn U ⟨a,ha⟩ =
        P023Results.integrationH0 x d n hn U ⟨0,map_zero _⟩ := by
      apply Subtype.ext
      exact hfa.trans (absolute_zero x d n hn U 0).symm
    exact congrArg Subtype.val ((actual_H0_comparison x d n hn raw s hs hW).1.1 he)
  · intro q a ha
    exact (actual_positive_exact x d n hn raw s hs hW q).1 a ha
  · intro q b hb
    exact (actual_positive_exact x d n hn raw s hs hW q).2.2 b hb

/-- Genuine boundary cells have an acyclic original relative complex. -/
theorem boundary_relative_comparison (hs : s.Nonempty) (hW : Nonempty U)
    (hb : ∀ i : P023DR04Labels.Label x d n hn raw, i ∈ s →
      (((rawSelected x d n hn raw).partition.index i).val).val ∉
        Set.range (actualInteriorInclusion x d n hn)) :
    RelWitness x d n hn U := by
  apply comparison_of_h0_and_positive
  · intro b hb'
    refine ⟨0,map_zero _,?_⟩
    exact (relative_zero x d n hn U 0).trans
      ((actual_boundary_zero x d n hn raw s hs hW hb).2.2 b hb').symm
  · intro a ha _
    exact (actual_boundary_zero x d n hn raw s hs hW hb).1 a ha
  · intro q a ha
    exact (actual_boundary_positive_exact x d n hn raw s hs hW hb q).1 a ha
  · intro q b hb'
    exact (actual_boundary_positive_exact x d n hn raw s hs hW hb q).2.2 b hb'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Local
