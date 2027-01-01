import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR01
import SC01ActualLocalEndpointValues

universe uRaw36

/-!
Independent actual consumer. It constructs DR01Data from the original
SC01.actualSC01Data and GC12Data.actual, then produces actual relative
primitives on their selected boundary intersections and proves that every
closed relative zero-form there is zero. No DR01Data or homotopy identity is
assumed as a theorem parameter.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01ActualConsumer

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01

/-- The consumer fixes the actual adopted parents internally. Positive
degrees use eta = K omega; degree zero uses K(d f)=f and d f=0. -/
theorem actual_relative_primitives_and_zero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let D := actualDR01Data x d n hn gphysical (actualSC01Data x d n hn)
      (GC12Data.actual x d n hn gphysical)
    ∀ J : Set (range (inclusion (actualBoundary x d n hn) true)),
      J.Nonempty →
      ∀ hJ : J ⊆ (↑D.labels : Set (range (inclusion (actualBoundary x d n hn) true))),
      (∀ p ∈ J, p.val ∉ range (actualInteriorInclusion x d n hn)) →
      ((⋂ p ∈ J, D.S p) ∩ range (inclusion (actualBoundary x d n hn) true)).Nonempty →
      let V := actualIntersectionOpen x d n hn D.S D.labels D.open_sets J hJ
      (∀ k (a : localRelative x d n hn V (k + 1)),
        localRelativeD x d n hn V (k + 1) a = 0 →
        ∃ eta : localRelative x d n hn V k, localRelativeD x d n hn V k eta = a) ∧
      (∀ f : localRelative x d n hn V 0,
        localRelativeD x d n hn V 0 f = 0 → f = 0) := by
  dsimp only
  intro J hJ hJa hboundary hnonempty
  let D := actualDR01Data x d n hn gphysical (actualSC01Data x d n hn)
    (GC12Data.actual x d n hn gphysical)
  let V := actualIntersectionOpen x d n hn D.S D.labels D.open_sets J hJa
  let : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
  let : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
  let : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
  let : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
  let L := D.localData J hJ hJa hboundary hnonempty
  constructor
  · intro k a ha
    refine ⟨L.Krel k a, ?_⟩
    have hz : L.Krel (k + 1) (localRelativeD x d n hn V (k + 1) a) = 0 :=
      (congrArg (L.Krel (k + 1)) ha).trans (L.Krel (k + 1)).map_zero
    calc
      localRelativeD x d n hn V k (L.Krel k a) =
          localRelativeD x d n hn V k (L.Krel k a) + 0 := (add_zero _).symm
      _ = localRelativeD x d n hn V k (L.Krel k a) +
          L.Krel (k + 1) (localRelativeD x d n hn V (k + 1) a) :=
        congrArg (fun z => localRelativeD x d n hn V k (L.Krel k a) + z) hz.symm
      _ = a := L.relative_positive k a
  · intro f hf
    exact (L.relative_zero f).symm.trans
      ((congrArg (L.Krel 0) hf).trans (L.Krel 0).map_zero)

#print axioms actual_relative_primitives_and_zero

/-- The same actual construction has the correct absolute degree-zero
formula, and its constant endpoint preserves genuine constant functions. -/
theorem actual_absolute_zero_and_constants
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let D := actualDR01Data x d n hn gphysical (actualSC01Data x d n hn)
      (GC12Data.actual x d n hn gphysical)
    ∀ J : Set (range (inclusion (actualBoundary x d n hn) true)),
      ∀ hJ : J.Nonempty,
      ∀ hJa : J ⊆ (↑D.labels : Set (range (inclusion (actualBoundary x d n hn) true))),
      ∀ hboundary : ∀ p ∈ J, p.val ∉ range (actualInteriorInclusion x d n hn),
      ∀ hnonempty : ((⋂ p ∈ J, D.S p) ∩ range (inclusion (actualBoundary x d n hn) true)).Nonempty,
      let V := actualIntersectionOpen x d n hn D.S D.labels D.open_sets J hJa
      letI : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
      let L := D.localData J hJ hJa hboundary hnonempty
      (∀ f : localForms x d n hn V 0,
        L.K 0 (localD x d n hn V 0 f) = f - localConstantZeroForm x d n hn V
          (f.val L.geometry.point (fun i => Fin.elim0 i))) ∧
      (∀ c : ℂ, localConstantPullback x d n hn V L.geometry.point 0
        (localConstantZeroForm x d n hn V c) = localConstantZeroForm x d n hn V c) := by
  dsimp only
  intro J hJ hJa hboundary hnonempty
  let D := actualDR01Data x d n hn gphysical (actualSC01Data x d n hn)
    (GC12Data.actual x d n hn gphysical)
  let V := actualIntersectionOpen x d n hn D.S D.labels D.open_sets J hJa
  let : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
  let : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
  let : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
  let : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
  let L := D.localData J hJ hJa hboundary hnonempty
  constructor
  · intro f
    exact (L.absolute_zero f).trans
      (localAbsolute_zero_endpoint_difference x d n hn V L.geometry.point f)
  · intro c
    exact localConstantPullback_preserves_constants x d n hn V L.geometry.point c

#print axioms actual_absolute_zero_and_constants

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01ActualConsumer
