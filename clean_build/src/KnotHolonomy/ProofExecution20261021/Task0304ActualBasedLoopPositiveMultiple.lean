import KnotHolonomy.Topology.RationalHurewiczEquiv
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.NatInt

/-!
A positive integral multiple of a specified actual rational H1 class is the
actual singular class of one based loop. This only assembles existing rational
Hurewicz, localized-tensor, and quotient-representative APIs. No cap or W
construction and no geometric pairing realization is asserted here.
-/
noncomputable section
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBasedLoopPositiveMultiple

open scoped TensorProduct
open KnotHolonomy.Topology.RationalHurewicz
set_option autoImplicit false

theorem actual_h1q_positive_multiple_based_loop
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (p : X) (z : KnotHolonomy.Geometry.SurfaceHomology.H1Q X) :
    ∃ n : ℕ, 0 < n ∧ ∃ γ : Path p p,
      KnotHolonomy.Topology.SingularLoopClass.loopClass γ = (n : ℚ) • z := by
  classical
  let A := AbelianLoopModule p
  let E := degreeOneHurewiczQ p
  let t : ℚ ⊗[ℤ] A := E.symm z
  obtain ⟨⟨a, s⟩, hs⟩ :=
    IsLocalizedModule.surj (Submonoid.pos ℤ)
      (TensorProduct.mk ℤ ℚ A 1) t
  have hspos : 0 < (s : ℤ) := s.property
  let n : ℕ := (s : ℤ).toNat
  have hn : 0 < n := Int.pos_iff_toNat_pos.mp hspos
  have hnZ : (n : ℤ) = (s : ℤ) := Int.toNat_of_nonneg hspos.le
  have hnQ : (n : ℚ) = ((s : ℤ) : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun k : ℤ => (k : ℚ)) hnZ
  have hsQ : ((s : ℤ) : ℚ) • t = (1 : ℚ) ⊗ₜ[ℤ] a := by
    simpa only [Submonoid.smul_def, Int.cast_smul_eq_zsmul, TensorProduct.mk_apply] using hs
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  obtain ⟨γ, hγ⟩ :=
    Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hγg : FundamentalGroup.fromPath ⟦γ⟧ = g := hγ
  have ha : a =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) := by
    rw [hγg]
    exact congrArg Additive.ofMul hg.symm
  have hEt : E t = z := E.apply_symm_apply z
  have hclass : (n : ℚ) • z =
      KnotHolonomy.Topology.SingularLoopClass.loopClass γ := by
    calc
      (n : ℚ) • z = ((s : ℤ) : ℚ) • E t := by rw [hnQ, hEt]
      _ = E (((s : ℤ) : ℚ) • t) := (E.map_smul _ _).symm
      _ = E ((1 : ℚ) ⊗ₜ[ℤ] a) := congrArg E hsQ
      _ = KnotHolonomy.Topology.SingularLoopClass.loopClass γ := by
        rw [ha]
        simpa only [E, one_smul] using
          (degreeOneHurewiczQ_loop p (1 : ℚ) γ)
  exact ⟨n, hn, γ, hclass.symm⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualBasedLoopPositiveMultiple
