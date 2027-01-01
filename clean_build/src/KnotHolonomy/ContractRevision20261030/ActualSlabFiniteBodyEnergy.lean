import KnotHolonomy.ContractRevision20261020.NativeUniformTailSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
SOURCE_ONLY: no native elaboration or recursive axiom receipt yet.

The actual first two time slabs may have their own finite bounds A0,A1.
Only the infinitely many tail slabs consume the SAME restricted source
energy, with the already proved actual overlap-four estimate. This is
the weaker intermediate estimate needed when the compact-body estimate
is controlled by (norm x + norm y)^2, without forcing that quantity below
the global restricted source density. The original physical space, time
cover, end cover and all final contract inputs are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualSlabFiniteBodyEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCountableSobolevGluing NativeTimeSlabCover
open NativeUniformTailSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

private theorem actualSlab_finite_body_energy_of_tail
    (f e : ASDGeometry.Complement S.completion → ℝ≥0∞)
    (hf : AEMeasurable f S.measure) (he : AEMeasurable e S.measure)
    (A0 A1 Ct : ℝ≥0∞)
    (h0 : (∫⁻ q in actualTimeSlab S.completion 0, f q ∂S.measure) ≤
      A0)
    (h1 : (∫⁻ q in actualTimeSlab S.completion 1, f q ∂S.measure) ≤
      A1)
    (ht : ∀ n, 2 ≤ n →
      (∫⁻ q in actualTimeSlab S.completion n, f q ∂S.measure) ≤
        Ct * ∫⁻ q in actualExpandedTimeSlab S.completion n, e q ∂S.measure) :
    (∫⁻ q, f q ∂S.measure) ≤ A0+A1+Ct*4*(∫⁻ q, e q ∂S.measure) := by
  classical
  let E : ℝ≥0∞ := ∫⁻ q, e q ∂S.measure
  let I (n : ℕ) : ℝ≥0∞ := ∫⁻ q in actualTimeSlab S.completion n, f q ∂S.measure
  let J (n : ℕ) : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n, e q ∂S.measure
  have hlocal (n : ℕ) : I n ≤
      (if n=0 then A0 else 0)+(if n=1 then A1 else 0)+Ct*J n := by
    by_cases hn0 : n=0
    · subst n
      simpa only [ite_true,show ¬(0 : ℕ)=1 by decide,ite_false,add_zero] using
        (h0.trans (show A0 ≤ A0+Ct*J 0 from le_self_add))
    · by_cases hn1 : n=1
      · subst n
        simpa only [show ¬(1 : ℕ)=0 by decide,ite_false,ite_true,zero_add] using
          (h1.trans (show A1 ≤ A1+Ct*J 1 from le_self_add))
      · simpa only [hn0,hn1,ite_false,zero_add] using ht n (by omega)
  have hsum : (∑' n, I n) ≤ A0+A1+Ct*(∑' n, J n) := by
    calc
      _ ≤ ∑' n, ((if n=0 then A0 else 0)+(if n=1 then A1 else 0)+Ct*J n) :=
        ENNReal.tsum_le_tsum hlocal
      _ = _ := by
        rw [ENNReal.tsum_add,ENNReal.tsum_add,ENNReal.tsum_mul_left]
        simp
  have henergy : (∑' n, J n) ≤ 4*E :=
    nativePatchEnergy_tsum_le_of_overlap S.measure
      (actualExpandedTimeSlab S.completion) (actualExpandedTimeSlab_measurable S.completion)
      e he 4 (Filter.Eventually.of_forall (actualExpandedTimeSlab_overlap_le_four S.completion))
  calc
    _ ≤ ∑' n, I n := nativeLIntegral_le_patch_tsum S.measure
      (actualTimeSlab S.completion) (actualTimeSlab_measurable S.completion)
      (actualTimeSlab_cover S.completion) f hf
    _ ≤ A0+A1+Ct*(∑' n, J n) := hsum
    _ ≤ A0+A1+Ct*(4*E) :=
      add_le_add le_rfl (_root_.mul_le_mul_right henergy Ct)
    _ = _ := by simp only [E,add_mul,mul_assoc]

/-- Finite actual body bounds plus the literal two-end, overlap-four
restricted energy sum. No comparison of A0 or A1 with the global source
energy is needed. -/
theorem actualSlab_finite_body_energy_global
    (f e : ASDGeometry.Complement S.completion → ℝ≥0∞)
    (hf : AEMeasurable f S.measure) (he : AEMeasurable e S.measure)
    (A0 A1 : ℝ≥0∞) (Ce : Bool → ℝ≥0∞)
    (h0 : (∫⁻ q in actualTimeSlab S.completion 0, f q ∂S.measure) ≤
      A0)
    (h1 : (∫⁻ q in actualTimeSlab S.completion 1, f q ∂S.measure) ≤
      A1)
    (hend : ∀ side n, 2 ≤ n →
      (∫⁻ q in {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
        f q ∂S.measure) ≤
      Ce side * ∫⁻ q in actualExpandedTimeSlab S.completion n, e q ∂S.measure) :
    (∫⁻ q, f q ∂S.measure) ≤
      A0+A1+(Ce false+Ce true)*4*(∫⁻ q, e q ∂S.measure) := by
  apply actualSlab_finite_body_energy_of_tail S f e hf he A0 A1 (Ce false+Ce true) h0 h1
  intro n hn
  let Uf := {q : ASDGeometry.Complement S.completion |
    q.val ∈ actualEndOpen S.completion false ∧ q ∈ actualTimeSlab S.completion n}
  let Ut := {q : ASDGeometry.Complement S.completion |
    q.val ∈ actualEndOpen S.completion true ∧ q ∈ actualTimeSlab S.completion n}
  let E : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n, e q ∂S.measure
  calc
    _ ≤ ∫⁻ q in Uf ∪ Ut, f q ∂S.measure :=
      lintegral_mono_set (nativeActualTimeSlab_tail_cover S n hn)
    _ ≤ (∫⁻ q in Uf, f q ∂S.measure)+(∫⁻ q in Ut, f q ∂S.measure) :=
      lintegral_union_le f Uf Ut
    _ ≤ Ce false*E+Ce true*E := add_le_add (hend false n hn) (hend true n hn)
    _ = _ := (add_mul _ _ _).symm

/-- Apply only the preceding actual-slab estimate to the square norm
of the unchanged physical finite-jet function. Its measurable and local
analytic assertions remain explicit intermediate caller obligations. -/
theorem actualSlab_memLp_two_of_finite_body_energy
    {V : Type*} [NormedAddCommGroup V]
    (v : ASDGeometry.Complement S.completion → V)
    (hv : AEStronglyMeasurable v S.measure)
    (e : ASDGeometry.Complement S.completion → ℝ≥0∞)
    (he : AEMeasurable e S.measure) (hE : (∫⁻ q, e q ∂S.measure) < ⊤)
    (A0 A1 : ℝ≥0∞) (Ce : Bool → ℝ≥0∞)
    (hA0 : A0 < ⊤) (hA1 : A1 < ⊤) (hCe : ∀ side, Ce side < ⊤)
    (h0 : (∫⁻ q in actualTimeSlab S.completion 0, ‖v q‖ₑ^(2 : ℕ) ∂S.measure) ≤
      A0)
    (h1 : (∫⁻ q in actualTimeSlab S.completion 1, ‖v q‖ₑ^(2 : ℕ) ∂S.measure) ≤
      A1)
    (hend : ∀ side n, 2 ≤ n →
      (∫⁻ q in {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
        ‖v q‖ₑ^(2 : ℕ) ∂S.measure) ≤
      Ce side * ∫⁻ q in actualExpandedTimeSlab S.completion n, e q ∂S.measure) :
    MemLp v 2 S.measure := by
  have hbound := actualSlab_finite_body_energy_global S (fun q => ‖v q‖ₑ^(2 : ℕ)) e
    (hv.enorm.pow_const 2) he A0 A1 Ce h0 h1 hend
  have hfinite := hbound.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hA0,hA1⟩,
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hCe false,hCe true⟩)
          (by norm_num)) hE⟩)
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hv).mpr
  simpa using hfinite

#print axioms actualSlab_finite_body_energy_global
#print axioms actualSlab_memLp_two_of_finite_body_energy
end KnotHolonomy.ContractRevision20261030.ActualSlabFiniteBodyEnergy
end
