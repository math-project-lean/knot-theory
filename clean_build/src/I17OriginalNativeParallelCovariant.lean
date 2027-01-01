import I17SameFlatCovariantSquare
import P026NativeExteriorOperator

/-! Actual zero-colour specialisation of the original coefficient-valued
native exterior operator. The original GG43 must identify its fixed flat
connection with this operator in its own parallel atlas, and establish the
transition hypothesis; a curved theta source is not substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal
open P026NativeExteriorOperator
universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
variable (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V}
variable (R : ∀ k : ℕ, NativeAlternatingTensorData A V B k)

def IsParallelArrow (B : NativeAdjointData A V) : Prop :=
  ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z = 0

private def parallelLocal (k : ℕ) (s : EntireDegreeCore A V R k)
    (i : A.Chart) (z : A.Model) : NativeAlternating A.dimension (k+1) (V i) :=
  haveI := Classical.propDecidable
  if z ∈ A.domain i then operator A V (fun _ => 0) i (s.val i) z else 0

private theorem parallelLocal_operator (k : ℕ) (s : EntireDegreeCore A V R k)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    parallelLocal A V R k s i z = operator A V (fun _ => 0) i (s.val i) z := by
  classical
  simp [parallelLocal, hz]

private theorem parallelLocal_exterior (k : ℕ) (s : EntireDegreeCore A V R k)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    parallelLocal A V R k s i z = extDeriv (s.val i) z := by
  rw [parallelLocal_operator A V R k s i z hz,
    operator_cap_literal_d A V (fun _ => 0) i rfl]

private theorem parallelLocal_smooth (k : ℕ) (s : EntireDegreeCore A V R k) :
    NativeCompactCore.Smooth A (fun i => NativeAlternating A.dimension (k+1) (V i))
      (parallelLocal A V R k s) := by
  intro i
  exact (operator_smooth A V (fun _ => 0) i contDiffOn_const _ (s.property.1 i)).congr
    (fun z hz => parallelLocal_operator A V R k s i z hz)

private theorem parallelLocal_compatible (hB : IsParallelArrow A V B)
    (k : ℕ) (s : EntireDegreeCore A V R k) :
    NativeCompactCore.Compatible A (fun i => NativeAlternating A.dimension (k+1) (V i))
      (R (k+1)).toNativeLinearTransport (parallelLocal A V R k s) := by
  constructor
  · intro i g z hz
    rw [parallelLocal_operator A V R k s i _ (A.deck_mem i g z hz),
      parallelLocal_operator A V R k s i z hz]
    exact operator_preserves_deck A V B (fun _ => 0) (R k) (R (k+1)) i g z hz
      (s.val i) (s.property.1 i) (s.property.2.1.1 i g) (by simp)
  · intro a z hz
    rw [parallelLocal_operator A V R k s _ _ (A.arrow_mem a z hz),
      parallelLocal_operator A V R k s _ z (A.arrowDomain_subset a hz)]
    exact operator_preserves_arrow A V B (fun _ => 0) (R k) (R (k+1)) a z hz
      (s.val (A.sourceChart a)) (s.val (A.targetChart a))
      (s.property.1 _) (s.property.1 _) (s.property.2.1.2 a) (by
        intro w v
        simp [hB a z hz])

private theorem parallelLocal_compact (k : ℕ) (s : EntireDegreeCore A V R k) :
    NativeCompactCore.CompactlySupported A
      (fun i => NativeAlternating A.dimension (k+1) (V i)) (parallelLocal A V R k s) := by
  obtain ⟨K,hK,hs⟩ := s.property.2.2.1
  refine ⟨K,hK,?_⟩
  intro i z hz hzK
  have hp : ContinuousAt (A.projection i) z :=
    (A.projection_continuous i z hz).continuousAt ((A.domain_open i).mem_nhds hz)
  have he : ∀ᶠ y in 𝓝 z, A.projection i y ∈ Kᶜ :=
    hp.eventually (hK.isClosed.isOpen_compl.eventually_mem hzK)
  have ho : s.val i =ᶠ[𝓝 z] (fun _ : A.Model => (0 : NativeAlternating A.dimension k (V i))) := by
    filter_upwards [(A.domain_open i).eventually_mem hz, he] with y hy hyK
    exact hs i y hy hyK
  rw [parallelLocal_exterior A V R k s i z hz, ho.extDeriv_eq, extDeriv]
  change alternatizeUncurryFin
    (fderiv ℝ (Function.const A.Model (0 : NativeAlternating A.dimension k (V i))) z) = 0
  rw [fderiv_const, ← alternatizeUncurryFinCLM_apply]
  change (alternatizeUncurryFinCLM (n := k) ℝ A.Model (V i)) 0 = 0
  exact _root_.map_zero _

private def parallelOnSection (hB : IsParallelArrow A V B)
    (k : ℕ) (s : EntireDegreeCore A V R k) : EntireDegreeCore A V R (k+1) := by
  refine ⟨parallelLocal A V R k s, parallelLocal_smooth A V R k s,
    parallelLocal_compatible A V R hB k s, parallelLocal_compact A V R k s, ?_⟩
  intro i z hz
  classical
  simp [parallelLocal, hz]

/-- Literal P026 exterior in the supplied native parallel charts, on
the original I01 coefficient-valued alternating cores. -/
def parallelCovariantCore (hB : IsParallelArrow A V B) :
    NativeCovariantD A V R := fun k =>
  { toFun := parallelOnSection A V R hB k
    map_add' := by
      intro s t
      apply NativeCompactCore.ext_on
      intro i z hz
      change parallelLocal A V R k (s+t) i z =
        parallelLocal A V R k s i z + parallelLocal A V R k t i z
      rw [parallelLocal_exterior A V R k (s+t) i z hz,
        parallelLocal_exterior A V R k s i z hz,
        parallelLocal_exterior A V R k t i z hz]
      exact extDeriv_fun_add
        (((s.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
        (((t.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
    map_smul' := by
      intro c s
      apply NativeCompactCore.ext_on
      intro i z hz
      change parallelLocal A V R k (c • s) i z = c • parallelLocal A V R k s i z
      rw [parallelLocal_exterior A V R k (c • s) i z hz,
        parallelLocal_exterior A V R k s i z hz]
      exact extDeriv_fun_smul c (s.val i) }

theorem parallelCovariantCore_literal (hB : IsParallelArrow A V B)
    (k : ℕ) (s : EntireDegreeCore A V R k) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    (parallelCovariantCore A V R hB k s).val i z =
      operator A V (fun _ => 0) i (s.val i) z :=
  parallelLocal_operator A V R k s i z hz

theorem parallelCovariantCore_readback (hB : IsParallelArrow A V B) :
    InActualParallelGauge A V R (parallelCovariantCore A V R hB) :=
  parallelLocal_exterior A V R

theorem parallelCovariantCore_square (hB : IsParallelArrow A V B) (k : ℕ) :
    (parallelCovariantCore A V R hB (k+1)).comp (parallelCovariantCore A V R hB k) = 0 :=
  suppliedCovariantD_comp_zero_of_parallelReadback A V R _ (parallelCovariantCore_readback A V R hB) k

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.IsParallelArrow
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.parallelCovariantCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.parallelCovariantCore_literal
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.parallelCovariantCore_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.I17FlatCapCoreInternal.parallelCovariantCore_square
