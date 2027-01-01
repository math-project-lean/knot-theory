import DR02ActualDR01SupplierOpenGeometry
import Lean.Elab.Tactic.Basic

universe uRaw36

/- Source only. This supplier does not claim that all GC10 slots qualify. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Finset
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "copy₁" => inclusion (actualBoundary x d n hn) true
local notation "DF" => range copy₁
local notation "P" => (rawSelected x d n hn raw)

local notation "DD" => (originalDR01 x d n hn raw)

/- Partial DR02 kernel-checked leaf: selection-to-DR01 membership is separately required. -/
def selectedLocalOfCentersSubset (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s)) :
    ActualLocalDR01Data x d n hn (LocalOpenOfCentersSubset x d n hn raw s hcenters) :=
  (DD).localData (geometricCenters x d n hn raw s) (centers_nonempty x d n hn raw s hs)
    hcenters
    (qualifying_boundary x d n hn raw s hboundary)
    (qualifying_intersection_of_centers_subset x d n hn raw s hcenters hW)

private def localOnWOfCentersSubset (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s)) :
    ActualLocalDR01Data x d n hn (W x d n hn raw s) :=
  Eq.ndrec (motive := fun U => ActualLocalDR01Data x d n hn U)
    (selectedLocalOfCentersSubset x d n hn raw s hs hboundary hcenters hW)
    (localOpen_eq_W_of_centers_subset x d n hn raw s hcenters)

-- Supply the two nested scalar structures using an already typed carrier.
@[instance_reducible] private def moduleOfSubmodule
    {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) : Module ℂ S :=
  inferInstance

@[instance_reducible] private def relativeModuleAt
    (U : TopologicalSpace.Opens F) (k : ℕ) : Module ℂ (localRelative x d n hn U k) := by
  letI : AddCommGroup (localForms x d n hn U k) :=
    Submodule.addCommGroup (localForms x d n hn U k)
  letI : Module ℂ (localForms x d n hn U k) :=
    moduleOfSubmodule (localForms x d n hn U k)
  exact moduleOfSubmodule (localRelative x d n hn U k)

-- Use the exact canonical instance arguments in the type of the pinned
-- data; do not synthesize or compare a second tower of instances.
private def storageKrel {U : TopologicalSpace.Opens F}
    (data : ActualLocalDR01Data x d n hn U) (q : ℕ) :
    localRelative x d n hn U (q+1) →ₗ[ℂ] localRelative x d n hn U q := by
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let lctx ← Lean.getLCtx
      let some dat := lctx.findFromUserName? `data
        | throwError "DR01_STORAGE_KREL: missing data binder"
      let some deg := lctx.findFromUserName? `q
        | throwError "DR01_STORAGE_KREL: missing degree binder"
      let ty ← Lean.Meta.inferType dat.toExpr
      unless ty.getAppFn.isConstOf ``ActualLocalDR01Data do
        throwError "DR01_STORAGE_KREL: unexpected data type head"
      let some unfolded ← Lean.Meta.unfoldDefinition? ty
        | throwError "DR01_STORAGE_KREL: canonical abbreviation did not unfold"
      let head := unfolded.getAppFn
      let args := unfolded.getAppArgs
      let .const name levels := head
        | throwError "DR01_STORAGE_KREL: storage head is not a constant"
      unless name == ``LocalDR01Storage && args.size == 12 do
        throwError "DR01_STORAGE_KREL: unexpected canonical storage spine"
      let proof := Lean.mkAppN (Lean.mkConst ``LocalDR01Storage.Krel levels)
        (args.push dat.toExpr |>.push deg.toExpr)
      goal.assign proof
      pure []

/-- The original integral DR01 Krel on the literal W, using the unchanged
membership premise of the native local API. -/
def KrelOnWOfCentersSubset (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s)) (q : ℕ) :
    localRelative x d n hn (W x d n hn raw s) (q+1) →ₗ[ℂ]
      localRelative x d n hn (W x d n hn raw s) q :=
  storageKrel x d n hn (localOnWOfCentersSubset x d n hn raw s hs hboundary hcenters hW) q

private def applyNativeStorageLaw (field : Lean.Name) (binders : Array Lean.Name)
    (goal : Lean.MVarId) : Lean.MetaM (List Lean.MVarId) :=
  goal.withContext do
    let lctx ← Lean.getLCtx
    let some dat := lctx.findFromUserName? `data
      | throwError "DR01_STORAGE_LAW: missing data binder"
    let ty ← Lean.Meta.inferType dat.toExpr
    let some unfolded ← Lean.Meta.unfoldDefinition? ty
      | throwError "DR01_STORAGE_LAW: canonical abbreviation did not unfold"
    let .const name levels := unfolded.getAppFn
      | throwError "DR01_STORAGE_LAW: storage head is not a constant"
    let args := unfolded.getAppArgs
    unless name == ``LocalDR01Storage && args.size == 12 do
      throwError "DR01_STORAGE_LAW: unexpected canonical storage spine"
    let more ← binders.mapM fun binder => do
      let some declaration := lctx.findFromUserName? binder
        | throwError "DR01_STORAGE_LAW: missing law binder"
      pure declaration.toExpr
    goal.assign (Lean.mkAppN (Lean.mkConst field levels) ((args.push dat.toExpr) ++ more))
    pure []

private theorem storagePositive {U : TopologicalSpace.Opens F}
    (data : ActualLocalDR01Data x d n hn U) (q : ℕ)
    (a : localRelative x d n hn U (q+1)) :
    localRelativeD x d n hn U q (storageKrel x d n hn data q a) +
      storageKrel x d n hn data (q+1) (localRelativeD x d n hn U (q+1) a) = a := by
  run_tac
    Lean.Elab.Tactic.liftMetaTactic
      (applyNativeStorageLaw ``LocalDR01Storage.relative_positive #[`q,`a])

private theorem storageZero {U : TopologicalSpace.Opens F}
    (data : ActualLocalDR01Data x d n hn U) (a : localRelative x d n hn U 0) :
    storageKrel x d n hn data 0 (localRelativeD x d n hn U 0 a) = a := by
  run_tac
    Lean.Elab.Tactic.liftMetaTactic
      (applyNativeStorageLaw ``LocalDR01Storage.relative_zero #[`a])

private theorem storageClosedPositive {U : TopologicalSpace.Opens F}
    (data : ActualLocalDR01Data x d n hn U) (q : ℕ)
    (a : localRelative x d n hn U (q+1)) (ha : localRelativeD x d n hn U (q+1) a = 0) :
    localRelativeD x d n hn U q (storageKrel x d n hn data q a) = a := by
  simpa only [ha, map_zero, add_zero] using storagePositive x d n hn data q a

private theorem storageClosedZero {U : TopologicalSpace.Opens F}
    (data : ActualLocalDR01Data x d n hn U)
    (a : localRelative x d n hn U 0) (ha : localRelativeD x d n hn U 0 a = 0) :
    a = 0 := by
  simpa only [ha, map_zero] using (storageZero x d n hn data a).symm

theorem actual_closed_local_primitive_of_centers_subset
    (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s))
    (q : ℕ)
    (a : localRelative x d n hn (W x d n hn raw s) (q+1))
    (ha : localRelativeD x d n hn (W x d n hn raw s) (q+1) a = 0) :
    let U := W x d n hn raw s
    let K : localRelative x d n hn U (q+1) →ₗ[ℂ] localRelative x d n hn U q :=
      KrelOnWOfCentersSubset x d n hn raw s hs hboundary hcenters hW q
    localRelativeD x d n hn U q (K a) = a := by
  exact storageClosedPositive x d n hn
    (localOnWOfCentersSubset x d n hn raw s hs hboundary hcenters hW) q a ha

theorem actual_closed_local_zero_of_centers_subset
    (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s))
    (a : localRelative x d n hn (W x d n hn raw s) 0)
    (ha : localRelativeD x d n hn (W x d n hn raw s) 0 a = 0) :
    a = 0 := by
  exact storageClosedZero x d n hn
    (localOnWOfCentersSubset x d n hn raw s hs hboundary hcenters hW) a ha

#print axioms localOpen_eq_W_of_centers_subset
#print axioms KrelOnWOfCentersSubset
#print axioms actual_closed_local_primitive_of_centers_subset
#print axioms actual_closed_local_zero_of_centers_subset

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
