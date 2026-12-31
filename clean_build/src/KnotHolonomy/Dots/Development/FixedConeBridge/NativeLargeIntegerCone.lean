import KnotHolonomy.Dots.Development.FixedConeBridge.NativeFixedConeMinMaxAndCommonDomain
import Mathlib.Algebra.Order.Floor.Ring

/-! A direct numerical sufficient threshold for every integer cone. The
compatible rational reference is constructed inside the real interval for
each fixed cone, before the target real residue is used. This only concerns
the original first domain; no higher-order or index statement is made. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

/-- Any integer cone whose scaled interval has length greater than one has
an actual compatible rational reference strictly inside that interval. -/
theorem integer_interval_compatible_point {n : ℕ} (hn : 0 < (n : ℝ))
    {a b : ℝ} (ha : 0 < a) (hwidth : 1 < (n : ℝ) * (b-a)) :
    ∃ (q : ℚ) (ell : ℕ), (q : ℝ) ∈ Ioo a b ∧ (n : ℝ) * (q : ℝ) = (ell : ℝ) := by
  let ell : ℕ := Nat.floor ((n : ℝ) * a) + 1
  let q : ℚ := (ell : ℚ) / (n : ℚ)
  have hq : (q : ℝ) = (ell : ℝ) / (n : ℝ) := by
    simp only [q,Rat.cast_div,Rat.cast_natCast]
  have hleft : (n : ℝ) * a < (ell : ℝ) := by
    simpa only [ell,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) * a)
  have hright : (ell : ℝ) < (n : ℝ) * b := by
    have hf := Nat.floor_le (mul_nonneg hn.le ha.le)
    dsimp only [ell]
    push_cast
    nlinarith
  refine ⟨q,ell,?_,?_⟩
  · rw [hq]
    exact ⟨(lt_div_iff₀ hn).mpr (by simpa only [mul_comm] using hleft),
      (div_lt_iff₀ hn).mpr (by simpa only [mul_comm] using hright)⟩
  · rw [hq]
    field_simp [hn.ne']

/-- Literal original maximal=minimal for every fixed integer cone above an
explicit numerical threshold. The first term supplies an internal compatible
reference; the second is the proved native root-absorption threshold. -/
theorem native_collared_maximal_eq_minimal_of_integer_threshold
    (K : Representative) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    {a b omega : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hlarge : max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    maximalHessian K hnu z₀ A hA hreg = minimalHessian K hnu z₀ A hA hreg := by
  have hn : n ≠ 0 := by exact_mod_cast hnu.ne'
  have hw : 1 < (n : ℝ) * (b-a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp
    ((le_max_left _ _).trans_lt hlarge)
  have hg : 1 < (n : ℝ) * boundaryGap a b := (div_lt_iff₀ (boundaryGap_pos ha hb)).mp
    ((le_max_right _ _).trans_lt hlarge)
  obtain ⟨q,ell,hq,he⟩ := integer_interval_compatible_point hnu ha hw
  exact (native_fixed_integer_cone_collared_minimal_eq_maximal K hn hnu z₀ q ell ha hb hg
    ⟨hq.1.le,hq.2.le⟩ he A hA hreg homega beta hbeta R hR hcollar).symm

/-- The required reverse inclusion for the literal original operators under
the same explicit sufficient cone threshold. -/
theorem native_collared_maximal_le_minimal_of_integer_threshold
    (K : Representative) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    {a b omega : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hlarge : max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    maximalHessian K hnu z₀ A hA hreg ≤ minimalHessian K hnu z₀ A hA hreg :=
  le_of_eq (native_collared_maximal_eq_minimal_of_integer_threshold K hnu z₀
    ha hab hb hlarge A hA hreg homega beta hbeta R hR hcollar)

end KnotHolonomy.Dots.Development.FixedConeBridge
