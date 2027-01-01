import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02OriginalCapTraceIndependence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SC02

section
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "Ksupport" => actualTopFormSupport x d n hn

namespace SC02

def selectNativeTracePartition (K : Set M) (hc : IsCompact K) (hCl : IsClosed K) :
    Σ t : Finset M, NativeTracePartition x d n hn K t := by
  let h := exists_nativeTracePartition x d n hn K hc hCl
  exact ⟨Classical.choose h,(Classical.choose_spec h).some⟩

def actualTrace (a : Top) : ℂ :=
  actualPartitionTrace x d n hn
    (selectNativeTracePartition x d n hn (Ksupport a.val) a.property isClosed_closure).2 a

theorem actualTrace_eval {ι : Type*} [Fintype ι] {K : Set M}
    (P : NativeTracePartition x d n hn K ι) (a : Top) (h : Ksupport a.val ⊆ K) :
    actualTrace x d n hn a = actualPartitionTrace x d n hn P a := by
  unfold actualTrace
  exact actualPartitionTrace_independent x d n hn _ P a Subset.rfl h

def actualTrace_linear : Top →ₗ[ℂ] ℂ where
  toFun := actualTrace x d n hn
  map_add' a b := by
    let K : Set M := Ksupport a.val ∪ Ksupport b.val
    have hc : IsCompact K := a.property.union b.property
    have hCl : IsClosed K := isClosed_closure.union isClosed_closure
    let P := (selectNativeTracePartition x d n hn K hc hCl).2
    change actualTrace x d n hn (a+b) = _
    have hp : Ksupport (a+b).val ⊆ K := actualTopFormSupport_add x d n hn a.val b.val
    rw [actualTrace_eval x d n hn P (a+b) hp,
      actualTrace_eval x d n hn P a subset_union_left,
      actualTrace_eval x d n hn P b subset_union_right]
    exact actualPartitionTrace_add x d n hn P a b
  map_smul' c a := by
    let P := (selectNativeTracePartition x d n hn (Ksupport a.val) a.property isClosed_closure).2
    change actualTrace x d n hn (c • a) = c • actualTrace x d n hn a
    have hp : Ksupport (c • a).val ⊆ Ksupport a.val := actualTopFormSupport_smul x d n hn c a.val
    rw [actualTrace_eval x d n hn P (c • a) hp, actualTrace_eval x d n hn P a Subset.rfl]
    exact actualPartitionTrace_smul x d n hn P c a

end SC02

/-- A returned finite-supported trace whose value is independent of the
choice of atlas partition. The exact original carrier is bound below. -/
structure SupportedAtlasTraceData {X A : Type*} [TopologicalSpace X]
    [AddCommMonoid A] [Module ℂ A]
    (chart : X → OpenPartialHomeomorph X E4)
    (coeff : A → X → E4 → ℂ) (supports : A → Set X) where
  Tplus : A →ₗ[ℂ] ℂ
  finiteSupport (a : A) :
      ∃ t : Finset X, Nonempty (FiniteChartTracePartition chart (supports a) t)
  trace_readback (ι : Type) [Fintype ι] (K : Set X)
    (P : FiniteChartTracePartition chart K ι) (a : A) (h : supports a ⊆ K) :
    Tplus a = ∑ i, chartTrace (chart (P.center i)) (P.weights i) (coeff a (P.center i))

/-- Native compact global integration of the literal original 030 complex
four-forms. No quotient degree or replacement carrier appears. -/
abbrev SC02Data :=
  SupportedAtlasTraceData (sc02Chart x d n hn)
    (fun a : Top => signedTopCoefficient x d n hn a.val) (fun a : Top => Ksupport a.val)

def actualSC02 : SC02Data x d n hn where
  Tplus := actualTrace_linear x d n hn
  finiteSupport a := exists_nativeTracePartition x d n hn _ a.property isClosed_closure
  trace_readback _ _ _ P a h := actualTrace_eval x d n hn P a h

#print axioms actualSC02
end
end KnotHolonomy.ContractRevision20261117.SourceForward0306
