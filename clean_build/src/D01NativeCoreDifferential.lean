import P026GG31Whole
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! Full-native compact-core differentiation for the original GG31 connection.
This file supplies the literal same-atlas core differential and the I02
first-jet identity. It does not substitute the retained S completion for the
whole two-cap theta completion and does not assert completed faithfulness. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.D01NativeCore
open NativeCompactCore NativeFiniteJets P026TensorAllSlots
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (g : NativeMetricData A)
variable (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V)
variable (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
variable (D : NativeCovariantOutputShape A g V B C)

abbrev CoreAt (r : ℕ) :=
  NativeCompactCore.Core A (fun i => NativeOrdered A.dimension r (V i))
    (GG29Construction.orderedData A V B r).toNativeLinearTransport

/-- The original GG31 coefficient connection and the Levi-Civita connection
of the SAME native metric, packaged in the original I02 input type. -/
def originalCoefficients : LocalConnectionCoefficients A V where
  coefficient := C
  christoffel := P026LC.nativeLC A g

/-- Literal equality of GG31's full all-slot derivative and I02's first jet;
all fibre and covariant tangent correction terms are retained. -/
theorem ordered_eq_I02 {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (V i)) (z : A.Model) :
    D.ordered i s z = orderedCovariantTensor (originalCoefficients A g V C) i s z := by
  ext b
  rw [D.ordered_prescribed]
  change derivative (P026LC.nativeLC A g i) (C i) s z b = _
  rw [derivative_apply, orderedCovariantTensor_apply, tangentSlotDifferential_apply]
  rfl

/-- A local zero germ has zero actual covariant derivative. This derives
support preservation from the differential, rather than taking it as input. -/
theorem ordered_eq_zero_of_eventually_zero {r : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension r (V i)) (z : A.Model)
    (hs : s =ᶠ[𝓝 z] fun _ => 0) : D.ordered i s z = 0 := by
  have hv : s z = 0 := hs.self_of_nhds
  have hd : fderiv ℝ s z = 0 := by
    rw [hs.fderiv_eq]
    exact fderiv_const_apply (0 : NativeOrdered A.dimension r (V i))
  ext b
  rw [D.ordered_prescribed]
  change derivative (P026LC.nativeLC A g i) (C i) s z b = 0
  rw [derivative_apply, hd, hv]
  simp

/-- Canonical zero extension outside the actual chart domain. Smoothness is
required on the entire original open uniformizer, including the axis. -/
def derivativeFamily {r : ℕ} (s : CoreAt A V B r) :
    ∀ i, A.Model → NativeOrdered A.dimension (r+1) (V i) := by
  classical
  exact fun i z => if z ∈ A.domain i then D.ordered i (s.val i) z else 0

theorem derivativeFamily_smooth {r : ℕ} (s : CoreAt A V B r) :
    NativeCompactCore.Smooth A (fun i => NativeOrdered A.dimension (r+1) (V i))
      (derivativeFamily A g V B C D s) := by
  intro i
  apply (D.ordered_smooth i (s.val i) (s.property.1 i)).congr
  intro z hz
  simp [derivativeFamily, hz]

theorem derivativeFamily_compatible {r : ℕ} (s : CoreAt A V B r) :
    NativeCompactCore.Compatible A (fun i => NativeOrdered A.dimension (r+1) (V i))
      (GG29Construction.orderedData A V B (r+1)).toNativeLinearTransport
      (derivativeFamily A g V B C D s) := by
  constructor
  · intro i k z hz
    simp only [derivativeFamily, if_pos hz, if_pos (A.deck_mem i k z hz)]
    exact D.ordered_deck i k z hz (s.val i) (s.property.1 i)
      (fun y hy => s.property.2.1.1 i k y hy)
  · intro a z hz
    simp only [derivativeFamily, if_pos (A.arrowDomain_subset a hz),
      if_pos (A.arrow_mem a z hz)]
    exact D.ordered_arrow a z hz (s.val (A.sourceChart a)) (s.val (A.targetChart a))
      (s.property.1 _) (s.property.1 _)
      (fun y hy => s.property.2.1.2 a y hy)

theorem derivativeFamily_support {r : ℕ} (s : CoreAt A V B r) :
    NativeCompactCore.CompactlySupported A (fun i => NativeOrdered A.dimension (r+1) (V i))
      (derivativeFamily A g V B C D s) := by
  obtain ⟨K,hK,hsK⟩ := s.property.2.2.1
  refine ⟨K,hK,?_⟩
  intro i z hz hzK
  simp only [derivativeFamily, if_pos hz]
  apply ordered_eq_zero_of_eventually_zero A g V B C D i (s.val i) z
  have hp : ContinuousAt (A.projection i) z :=
    (A.projection_continuous i z hz).continuousAt ((A.domain_open i).mem_nhds hz)
  have hKnhds : ∀ᶠ y in 𝓝 z, A.projection i y ∉ K :=
    hp.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)
  filter_upwards [(A.domain_open i).mem_nhds hz, hKnhds] with y hy hyK
  exact hsK i y hy hyK

/-- The actual GG31 derivative on the same I01 compact core. Its support,
axis smoothness and every deck/arrow equation are proved above. -/
def derivativeCore {r : ℕ} (s : CoreAt A V B r) : CoreAt A V B (r+1) :=
  ⟨derivativeFamily A g V B C D s,
    derivativeFamily_smooth A g V B C D s,
    derivativeFamily_compatible A g V B C D s,
    derivativeFamily_support A g V B C D s,
    by intro i z hz; simp [derivativeFamily, hz]⟩

@[simp] theorem derivativeCore_apply {r : ℕ} (s : CoreAt A V B r)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    (derivativeCore A g V B C D s).val i z = D.ordered i (s.val i) z := by
  simp [derivativeCore, derivativeFamily, hz]

/-- Real linearity follows from the original full GG31 differential formula. -/
def derivativeLinear (r : ℕ) : CoreAt A V B r →ₗ[ℝ] CoreAt A V B (r+1) where
  toFun := derivativeCore A g V B C D
  map_add' := by
    intro s t
    apply NativeCompactCore.ext_on
    intro i z hz
    rw [NativeCompactCore.add_apply, derivativeCore_apply A g V B C D _ i z hz,
      derivativeCore_apply A g V B C D _ i z hz,
      derivativeCore_apply A g V B C D _ i z hz]
    simp only [D.ordered_prescribed, P026NativeTensorOperator.operator]
    apply derivative_add
    · exact ((s.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
    · exact ((t.property.1 i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  map_smul' := by
    intro c s
    apply NativeCompactCore.ext_on
    intro i z hz
    rw [NativeCompactCore.smul_apply, derivativeCore_apply A g V B C D _ i z hz,
      derivativeCore_apply A g V B C D _ i z hz]
    simp only [D.ordered_prescribed, P026NativeTensorOperator.operator]
    exact derivative_const_smul _ _ c (s.val i) z

/-- The constructed core output is exactly the I02 first covariant tensor on
all slots of every full native chart, with the same coefficients and metric. -/
theorem derivativeLinear_I02 (r : ℕ) (s : CoreAt A V B r)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    (derivativeLinear A g V B C D r s).val i z =
      orderedCovariantTensor (originalCoefficients A g V C) i (s.val i) z := by
  rw [show derivativeLinear A g V B C D r s = derivativeCore A g V B C D s from rfl,
    derivativeCore_apply A g V B C D s i z hz]
  exact ordered_eq_I02 A g V B C D i (s.val i) z

#print axioms ordered_eq_I02
#print axioms derivativeFamily_support
#print axioms derivativeLinear
#print axioms derivativeLinear_I02
end KnotHolonomy.ContractRevision20261117.SourceForward0306.D01NativeCore
end
