import P023LocalResults
import P023SelectedCochains

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedIntegration
open DR01 GC01 SC20Actual SC22 P013Actual P023PairTransport P023Selected P023LocalCochains
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

/-- The exact original DR01 local carrier, before its subtype transport. -/
abbrev Open := DR01.actualIntersectionOpen x d n hn S a hS J hJa

/-- The local integral on the literal original P013 selected admissible
species, transported by the fixed inverse of the actual chain isomorphism. -/
def absolute (k : ℕ) (f : DR01.localForms x d n hn (Open x d n hn S a hS J hJa) k) :
    Cochain (selectedAdmissiblePair x d n hn S a J).right k :=
  P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa k
    (P023OriginalLocalIntegration.absolute x d n hn (Open x d n hn S a hS J hJa) k f)

def relative (k : ℕ) (f : DR01.localRelative x d n hn (Open x d n hn S a hS J hJa) k) :
    RelativeCochain (selectedAdmissiblePair x d n hn S a J) k :=
  P023SelectedCochains.admissibleRelative x d n hn S a hS J hJa k
    (P023OriginalLocalIntegration.relative x d n hn (Open x d n hn S a hS J hJa) k f)

def absoluteLinear (k : ℕ) :
    DR01.localForms x d n hn (Open x d n hn S a hS J hJa) k →ₗ[ℚ]
      Cochain (selectedAdmissiblePair x d n hn S a J).right k :=
  (P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa k).toLinearMap.comp
    (P023OriginalLocalIntegration.absoluteLinear x d n hn (Open x d n hn S a hS J hJa) k)

def relativeLinear (k : ℕ) :
    DR01.localRelative x d n hn (Open x d n hn S a hS J hJa) k →ₗ[ℚ]
      RelativeCochain (selectedAdmissiblePair x d n hn S a J) k :=
  (P023SelectedCochains.admissibleRelative x d n hn S a hS J hJa k).toLinearMap.comp
    (P023OriginalLocalIntegration.relativeLinear x d n hn (Open x d n hn S a hS J hJa) k)

theorem absolute_stokes (k : ℕ) (f : DR01.localForms x d n hn (Open x d n hn S a hS J hJa) k) :
    cochainD (selectedAdmissiblePair x d n hn S a J).right k (absolute x d n hn S a hS J hJa k f) =
      absolute x d n hn S a hS J hJa (k+1)
        (DR01.localD x d n hn (Open x d n hn S a hS J hJa) k f) := by
  exact (P023SelectedCochains.cochainIso_d (admissibleAbsoluteIso x d n hn S a hS J hJa)
    (k+1) k (P023OriginalLocalIntegration.absolute x d n hn (Open x d n hn S a hS J hJa) k f)).symm.trans
      (congrArg (P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa (k+1))
        (P023OriginalLocalIntegration.absolute_stokes x d n hn (Open x d n hn S a hS J hJa) k f))

theorem relative_stokes (k : ℕ) (f : DR01.localRelative x d n hn (Open x d n hn S a hS J hJa) k) :
    relativeCochainD (selectedAdmissiblePair x d n hn S a J) k (relative x d n hn S a hS J hJa k f) =
      relative x d n hn S a hS J hJa (k+1)
        (DR01.localRelativeD x d n hn (Open x d n hn S a hS J hJa) k f) := by
  exact (P023SelectedCochains.cochainIso_d (admissibleRelativeIso x d n hn S a hS J hJa)
    (k+1) k (P023OriginalLocalIntegration.relative x d n hn (Open x d n hn S a hS J hJa) k f)).symm.trans
      (congrArg (P023SelectedCochains.admissibleRelative x d n hn S a hS J hJa (k+1))
        (P023OriginalLocalIntegration.relative_stokes x d n hn (Open x d n hn S a hS J hJa) k f))

theorem relative_forget (k : ℕ) (f : DR01.localRelative x d n hn (Open x d n hn S a hS J hJa) k) :
    relativeForget (selectedAdmissiblePair x d n hn S a J) k (relative x d n hn S a hS J hJa k f) =
      absolute x d n hn S a hS J hJa k f.val := by
  exact (P023SelectedCochains.admissible_quotient_pullback x d n hn S a hS J hJa k
    (P023OriginalLocalIntegration.relative x d n hn (Open x d n hn S a hS J hJa) k f)).symm.trans
      (congrArg (P023SelectedCochains.admissibleAbsolute x d n hn S a hS J hJa k)
        (P023OriginalLocalIntegration.relative_forget x d n hn (Open x d n hn S a hS J hJa) k f))

/-- Exact evaluation at P013's original selected admissible rational unit. -/
theorem zero_value (f : DR01.localForms x d n hn (Open x d n hn S a hS J hJa) 0)
    (b : Open x d n hn S a hS J hJa) :
    (absolute x d n hn S a hS J hJa 0 f).hom
      (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)) =
      f.val b (fun i => Fin.elim0 i) :=
  (P023SelectedCochains.admissible_unit0_evaluation x d n hn S a hS J hJa b
    (P023OriginalLocalIntegration.absolute x d n hn (Open x d n hn S a hS J hJa) 0 f)).trans
      (P023OriginalLocalIntegration.absolute_zero_value x d n hn (Open x d n hn S a hS J hJa) f b)

theorem constant_value (c : ℂ) (b : Open x d n hn S a hS J hJa) :
    (absolute x d n hn S a hS J hJa 0
      (DR01.localConstantZeroForm x d n hn (Open x d n hn S a hS J hJa) c)).hom
      (P013PointReceiver.localUnit0 x d n hn S a J (openToSelected x d n hn S a hS J hJa b)) = c := by
  rw [zero_value]
  rfl

theorem constant_cochain (c : ℂ) :
    absolute x d n hn S a hS J hJa 0
      (DR01.localConstantZeroForm x d n hn (Open x d n hn S a hS J hJa) c) =
      P023Cochain.constantCochain (selectedAdmissiblePair x d n hn S a J).right 0 c := by
  unfold absolute
  rw [P023OriginalLocalIntegration.absolute_constant_cochain]
  change cochainPullback (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv.right 0
    (P023Cochain.constantCochain _ 0 c) = _
  exact P023Comparison.constant_pullback _ 0 c

#print axioms absoluteLinear
#print axioms relativeLinear
#print axioms absolute_stokes
#print axioms relative_stokes
#print axioms relative_forget
#print axioms zero_value
#print axioms constant_value
#print axioms constant_cochain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedIntegration
