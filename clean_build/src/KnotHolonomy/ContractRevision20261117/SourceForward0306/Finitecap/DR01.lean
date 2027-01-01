import DR01LocalConstruction
import DR01ActualGC12Selection

universe uRaw36

/-!
# finitecap:DR01 / C0306-265

The original SC01 differential and relative condition on the SAME nonempty
boundary intersections of the original GC12 finite cover. No new de Rham,
derivative/integral, or primitive-existence assumption is used.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01

/-- The actual DR01 constructor from the original adopted SC01 and GC12
inputs. Each integral uses the original GC12 same-witness homotopy. -/
def actualDR01Data
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (SC : SC01Data x d n hn) (GC : GC12Data x d n hn gphysical) :
    DR01Data x d n hn gphysical := by
  classical
  let G := actualGC12Selection x d n hn gphysical GC
  refine {
    sc01 := SC
    gc12 := GC
    S := G.S
    labels := G.labels
    open_sets := G.open_sets
    cover := G.cover
    localData := ?_
  }
  intro J hJ hJa hboundary hnonempty
  exact actualLocalDR01Data x d n hn
    (actualIntersectionOpen x d n hn G.S G.labels G.open_sets J hJa)
    (G.localGeometry J hJ hJa hboundary hnonempty)

/-- The DR01 cover is definitionally the cover selected from the entire
original GC12 certificate, without a second choice of a weaker cover. -/
theorem actualDR01Data_cover_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (SC : SC01Data x d n hn) (GC : GC12Data x d n hn gphysical) :
    (actualDR01Data x d n hn gphysical SC GC).S =
      (actualGC12Selection x d n hn gphysical GC).S ∧
    (actualDR01Data x d n hn gphysical SC GC).labels =
      (actualGC12Selection x d n hn gphysical GC).labels := ⟨rfl, rfl⟩

/-- On each specified actual intersection the full geometry, and therefore
the original point, H and integral map, is the directly selected GC12 one. -/
theorem actualDR01Data_local_geometry_readback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (SC : SC01Data x d n hn) (GC : GC12Data x d n hn gphysical) :
    let G := actualGC12Selection x d n hn gphysical GC
    let D := actualDR01Data x d n hn gphysical SC GC
    ∀ J : Set (range (inclusion (actualBoundary x d n hn) true)),
      ∀ hJ : J.Nonempty,
      ∀ hJa : J ⊆ (↑G.labels : Set (range (inclusion (actualBoundary x d n hn) true))),
      ∀ hboundary : ∀ p ∈ J, p.val ∉ range (actualInteriorInclusion x d n hn),
      ∀ hnonempty : ((⋂ p ∈ J, G.S p) ∩ range (inclusion (actualBoundary x d n hn) true)).Nonempty,
      let V := actualIntersectionOpen x d n hn D.S D.labels D.open_sets J hJa
      letI : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
      letI : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance
      (D.localData J hJ hJa hboundary hnonempty).geometry =
        G.localGeometry J hJ hJa hboundary hnonempty := by
  intros
  rfl

theorem actualDR01Data_exists
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (SC : SC01Data x d n hn) (GC : GC12Data x d n hn gphysical) :
    Nonempty (DR01Data x d n hn gphysical) :=
  ⟨actualDR01Data x d n hn gphysical SC GC⟩

#print axioms actualDR01Data
#print axioms actualDR01Data_exists
#print axioms actualDR01Data_cover_readback
#print axioms actualDR01Data_local_geometry_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306
