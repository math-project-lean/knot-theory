import KnotHolonomy.ContractRevision20261021.CoreSubtraction
import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261021.ASDClosedGraph

/-!
SOURCE ONLY. A genuine alternating two-form and one actual NEW orbifold
core element are tied by literal equality of their underlying tensors.
The finite jet image of these pairs is an exact submodule, and its closure
is a closed subspace of the already prescribed NEW rank-two Sobolev space.

This does not identify that subspace with every arbitrary rank-two tensor,
or with a maximal weak domain. The core sequence used below comes only
from this literal closure, with all finite jets in the same sequence.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreSubmodules

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)

local instance twoFormCoreMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev TwoFormCoreBase (k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k

/-- One literal alternating physical form attached to the same NEW core
tensor. The form is neither selected independently at each jet nor merely
identified with that tensor almost everywhere. -/
structure TwoFormCore (k : ℕ) where
  core : TwoFormCoreBase S k
  form : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm S.bundle
  tensor_eq : core.val.val = fun q => (form q).toContinuousMultilinearMap

abbrev twoFormCoreJet (k : ℕ) (a : TwoFormCore S k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k a.core

def twoFormCoreZero (k : ℕ) : TwoFormCore S k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨revisedOrbifoldCoreZero S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k, (fun _ => 0), ?_⟩
  rfl

def twoFormCoreAdd (k : ℕ) (a b : TwoFormCore S k) : TwoFormCore S k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨revisedOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k a.core b.core,
    (fun q => a.form q + b.form q), ?_⟩
  rw [revisedOrbifoldCoreAdd_value, a.tensor_eq, b.tensor_eq]
  funext q
  exact (ContinuousAlternatingMap.toContinuousMultilinearMap_add _ _).symm

def twoFormCoreSmul (k : ℕ) (c : ℝ) (a : TwoFormCore S k) : TwoFormCore S k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨revisedOrbifoldCoreSmul S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k c a.core,
    (fun q => c • a.form q), ?_⟩
  rw [revisedOrbifoldCoreSmul_value, a.tensor_eq]
  funext q
  exact (ContinuousAlternatingMap.toContinuousMultilinearMap_smul _ _).symm

def twoFormCoreSub (k : ℕ) (a b : TwoFormCore S k) : TwoFormCore S k :=
  twoFormCoreAdd S k a (twoFormCoreSmul S k (-1) b)

theorem twoFormCoreJet_zero (k : ℕ) :
    twoFormCoreJet S k (twoFormCoreZero S k) = 0 :=
  revisedJetMap_zero S.bundle S.atlas S.adjoint S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k

theorem twoFormCoreJet_add (k : ℕ) (a b : TwoFormCore S k) :
    twoFormCoreJet S k (twoFormCoreAdd S k a b) =
      twoFormCoreJet S k a + twoFormCoreJet S k b :=
  revisedJetMap_add S.bundle S.atlas S.adjoint S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k a.core b.core

theorem twoFormCoreJet_smul (k : ℕ) (c : ℝ) (a : TwoFormCore S k) :
    twoFormCoreJet S k (twoFormCoreSmul S k c a) = c • twoFormCoreJet S k a :=
  revisedJetMap_smul S.bundle S.atlas S.adjoint S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k c a.core

theorem twoFormCoreJet_sub (k : ℕ) (a b : TwoFormCore S k) :
    twoFormCoreJet S k (twoFormCoreSub S k a b) =
      twoFormCoreJet S k a - twoFormCoreJet S k b := by
  rw [twoFormCoreSub, twoFormCoreJet_add, twoFormCoreJet_smul,
    neg_one_smul, sub_eq_add_neg]

/-- Exact image, rather than its linear span. Each algebra law is
witnessed by the same physical zero, sum or scalar multiple above. -/
def twoFormCoreJetSubmodule (k : ℕ) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k) where
  carrier := Set.range (twoFormCoreJet S k)
  zero_mem' := ⟨twoFormCoreZero S k, twoFormCoreJet_zero S k⟩
  add_mem' := by
    rintro v w ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨twoFormCoreAdd S k a b, twoFormCoreJet_add S k a b⟩
  smul_mem' := by
    rintro c v ⟨a, rfl⟩
    exact ⟨twoFormCoreSmul S k c a, twoFormCoreJet_smul S k c a⟩

def twoFormSobolevSubmodule (k : ℕ) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k) :=
  (twoFormCoreJetSubmodule S k).topologicalClosure

abbrev TwoFormSobolev (k : ℕ) := ↥(twoFormSobolevSubmodule S k)

theorem twoFormSobolevSubmodule_carrier (k : ℕ) :
    (twoFormSobolevSubmodule S k :
      Set (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k)) =
      closure (Set.range (twoFormCoreJet S k)) := rfl

theorem twoFormSobolevSubmodule_le_original (k : ℕ) :
    twoFormSobolevSubmodule S k ≤
      revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 k := by
  change closure (Set.range (twoFormCoreJet S k)) ⊆
    closure (Set.range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k))
  apply closure_mono
  rintro v ⟨a, rfl⟩
  exact ⟨a.core, rfl⟩

/-- Inclusion into the already prescribed rank-two Sobolev carrier; the
whole jet array and its norm are unchanged. -/
def twoFormSobolevOriginal (k : ℕ) (u : TwoFormSobolev S k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k :=
  ⟨u.val, twoFormSobolevSubmodule_le_original S k u.property⟩

def twoFormCoreInclusion (k : ℕ) (a : TwoFormCore S k) : TwoFormSobolev S k :=
  ⟨twoFormCoreJet S k a, subset_closure (mem_range_self a)⟩

/-- One actual alternating-core sequence is chosen before all finite
jet components. This is the forward approximation furnished by the
definition of this closure, with no reverse density assertion. -/
theorem twoFormSobolev_core_sequence (k : ℕ) (u : TwoFormSobolev S k) :
    ∃ a : ℕ → TwoFormCore S k,
      Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u.val) := by
  classical
  obtain ⟨v, hv, hconv⟩ := mem_closure_iff_seq_limit.mp u.property
  choose a ha using hv
  refine ⟨a, ?_⟩
  rw [show (fun n => twoFormCoreJet S k (a n)) = v from funext ha]
  exact hconv

#print axioms twoFormCoreJet_zero
#print axioms twoFormCoreJet_add
#print axioms twoFormCoreJet_smul
#print axioms twoFormCoreJet_sub
#print axioms twoFormSobolevSubmodule_carrier
#print axioms twoFormSobolevSubmodule_le_original
#print axioms twoFormSobolev_core_sequence
end KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
