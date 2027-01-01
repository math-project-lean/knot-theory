import P029LocalComplex
import P029OrderedFormDifferential

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029LocalComplex
open SC01 DR01 SC20Actual SC22
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02ActualOrdinaryWeighted
open DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02ActualOrdinaryHorizontal DR02ActualRelativeHorizontal
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

/-- The two fixed local relative restriction definitions have the identical
underlying pullback and the identical trace kernel. -/
theorem relPull_restriction {U V : TopologicalSpace.Opens (SC01.Filled x d n)}
    (h : V ≤ U) (q : ℕ) :
    relPull x d n hn h q = P023Forms.relativeRestriction x d n hn U V h q := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

theorem absolute_natural (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) (q : ℕ) (a : localForms x d n hn U q) :
    (SSet.chainComplexMap
      (P023OriginalLocalIntegration.restrictionPair x d n hn U V h).right rationalCoeff).f q ≫
      absolute x d n hn U q a =
      absolute x d n hn V q (ordinaryPull x d n hn h q a) :=
  P023OriginalLocalIntegration.absolute_natural x d n hn U V h q a

theorem relative_natural (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) (q : ℕ) (a : localRelative x d n hn U q) :
    (SSetPair.chainComplexMap
      (P023OriginalLocalIntegration.restrictionPair x d n hn U V h) rationalCoeff).f q ≫
      relative x d n hn U q a =
      relative x d n hn V q (relPull x d n hn h q a) := by
  rw [relPull_restriction]
  exact P023OriginalLocalIntegration.relative_natural x d n hn U V h q a

variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Labels" => Fin (P022SelectedOrdered.count x d n hn raw)
open P022SelectedOrdered AD05H1051

theorem absolute_horizontal (p q : ℕ) (a : AbsFamily x d n hn raw q)
    (l : actualOrderedLabels (ι:=Labels) (p+2)) :
    absolute x d n hn (W x d n hn raw (indexSet x d n hn raw l)) q
      (absDelta x d n hn raw q a (indexSet x d n hn raw l)) =
    ∑ j : Fin (p+2), ((-1 : ℤ)^j.val) •
      ((SSet.chainComplexMap
        (P023OriginalLocalIntegration.restrictionPair x d n hn
          (W x d n hn raw (indexSet x d n hn raw (actualDeleteLabel l j)))
          (W x d n hn raw (indexSet x d n hn raw l))
          (face_open_readback x d n hn raw l j)).right rationalCoeff).f q ≫
        absolute x d n hn
          (W x d n hn raw (indexSet x d n hn raw (actualDeleteLabel l j))) q
          (a (indexSet x d n hn raw (actualDeleteLabel l j)))) := by
  rw [P029OrderedForms.absolute_ordered, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ← absolute_natural, ← Int.cast_pow, Int.cast_smul_eq_zsmul ℂ]

theorem relative_horizontal (p q : ℕ) (a : Family x d n hn raw q)
    (l : actualOrderedLabels (ι:=Labels) (p+2)) :
    relative x d n hn (W x d n hn raw (indexSet x d n hn raw l)) q
      (delta x d n hn raw q a (indexSet x d n hn raw l)) =
    ∑ j : Fin (p+2), ((-1 : ℤ)^j.val) •
      ((SSetPair.chainComplexMap
        (P023OriginalLocalIntegration.restrictionPair x d n hn
          (W x d n hn raw (indexSet x d n hn raw (actualDeleteLabel l j)))
          (W x d n hn raw (indexSet x d n hn raw l))
          (face_open_readback x d n hn raw l j)) rationalCoeff).f q ≫
        relative x d n hn
          (W x d n hn raw (indexSet x d n hn raw (actualDeleteLabel l j))) q
          (a (indexSet x d n hn raw (actualDeleteLabel l j)))) := by
  rw [P029OrderedForms.relative_ordered, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ← relative_natural, ← Int.cast_pow, Int.cast_smul_eq_zsmul ℂ]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029LocalComplex
