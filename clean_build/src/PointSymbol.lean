import K036OutgoingMixed
import NativeGradient
import PhysicalQuadrant
import PhysicalEnergyLaw
import ProjectionMove
import CapSupport
import PointGap

noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 10800
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "A" => D.atlas
local notation "CoreW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight

def PositiveStar : Prop := ∀ i z, EnergyLaw (A).dimension (D.metric.tensor i z) (D.hodge.star i z)
def slope (f : D.Base → ℝ) (i : (A).Chart) (z : (A).Model) :=
  fderiv ℝ (fun y => f ((A).projection i y)) z
def SlopeBound (f k : D.Base → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ i z, z ∈ (A).domain i →
    density D i z (slope D f i z) ≤ c * k ((A).projection i z)

/-- Evaluation in one actual chart of the normalized principal symbol. -/
def SymbolAt (t : D.TargetCore) (f : D.Base → ℝ) (p : D.Base) (m : ℝ) : Prop :=
  ∃ (i : (A).Chart) (z : (A).Model) (a : NativeOrdered (A).dimension 1 (D.colour i)),
    z ∈ (A).domain i ∧ (A).projection i z = p ∧
    observe D i z t = sym D.metric D.hodge i z (slope D f i z) a ∧
    valueSq D i z a = m

theorem slope_pair (f g : D.Base → ℝ)
    (hfg : ∀ p, f p ∈ Icc (0:ℝ) 1 ∧ g p ∈ Icc (0:ℝ) 1)
    (hb : ∃ c : ℝ, 0 ≤ c ∧ ∀ i z, z ∈ (A).domain i →
      (∑ j : Fin (A).dimension,
        (((slope D f i z) (Geometry.GG37.nativeMetricFrame (A) D.metric i z j)) ^ 2 +
         ((slope D g i z) (Geometry.GG37.nativeMetricFrame (A) D.metric i z j)) ^ 2)) ≤
        c * f ((A).projection i z) * g ((A).projection i z)) :
    SlopeBound D f f ∧ SlopeBound D f g ∧ SlopeBound D g f ∧ SlopeBound D g g := by
  obtain ⟨c,hc,h⟩ := hb
  have H (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
      let p := (A).projection i z
      let s := density D i z (slope D f i z)
      let t := density D i z (slope D g i z)
      (s ≤ c * f p) ∧ (s ≤ c * g p) ∧ (t ≤ c * f p) ∧ (t ≤ c * g p) := by
    let p := (A).projection i z
    have h₀ := h i z hz
    rw [Finset.sum_add_distrib] at h₀
    have hf := (hfg p).1
    have hg := (hfg p).2
    have h₁ : c * f p * g p ≤ c * f p :=
      mul_le_of_le_one_right (mul_nonneg hc hf.1) hg.2
    have h₂ : c * f p * g p ≤ c * g p := by
      rw [mul_right_comm]
      exact mul_le_of_le_one_right (mul_nonneg hc hg.1) hf.2
    have hs : density D i z (slope D f i z) ≤ c * f p * g p :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)) h₀
    have ht : density D i z (slope D g i z) ≤ c * f p * g p :=
      le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)) h₀
    exact ⟨hs.trans h₁, hs.trans h₂, ht.trans h₁, ht.trans h₂⟩
  exact ⟨⟨c,hc,fun i z hz => (H i z hz).1⟩,⟨c,hc,fun i z hz => (H i z hz).2.1⟩,
    ⟨c,hc,fun i z hz => (H i z hz).2.2.1⟩,⟨c,hc,fun i z hz => (H i z hz).2.2.2⟩⟩

theorem bound_symbol (hlaw : PositiveStar D) (f k : D.Base → ℝ) (hb : SlopeBound D f k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t p m, SymbolAt D t f p m →
      targetEnergy D 0 t p ≤ c * (k p * m) := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨c,hc,?_⟩
  rintro t p m ⟨i,z,a,hz,rfl,hv,rfl⟩
  rw [pair_energy D i z t hz,hv]
  have he := symbol_energy D.metric D.hodge i z hz (hlaw i z) (slope D f i z) a
  refine le_trans (le_of_eq he) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i z hz) (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem at_copy (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (s : D.SourceCore) (t : D.TargetCore) (f : D.Base → ℝ) (m : ℝ)
    (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i)
    (hf : DifferentiableAt ℝ (fun y => f ((A).projection i y)) z)
    (b : (A).Model → NativeOrdered (A).dimension 1 (D.colour i))
    (hd : DifferentiableAt ℝ b z)
    (a : NativeOrdered (A).dimension 1 (D.colour i))
    (ha : b z = D.weight.val ((A).projection i z) • a)
    (hs : ((CoreW) s).val i =ᶠ[𝓝 z] fun y => f ((A).projection i y) • b y)
    (ht : observe D i z t =
      f ((A).projection i z) • project D.metric D.hodge i z
        ((D.weight.val ((A).projection i z))⁻¹ • orderedCovariantTensor D.connection i b z))
    (hv : valueSq D i z a = m) :
    SymbolAt D (nativeCore D BL s - t) f ((A).projection i z) m :=
  ⟨i,z,a,hz,rfl,native_gap D BL i z s t hz _ hf b hd a ha hs ht,hv⟩

#print axioms PositiveStar
#print axioms SlopeBound
#print axioms slope
#print axioms SymbolAt
#print axioms slope_pair
#print axioms bound_symbol
#print axioms at_copy
end Knot036.Cutoff
end
