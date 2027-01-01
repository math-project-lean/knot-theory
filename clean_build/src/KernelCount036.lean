import PhysicalBlocks

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus

open scoped InnerProductSpace

theorem count_zero_three {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ]
    [AddCommGroup τ] [Module ℝ τ] (P : Excision.Piece σ τ) (hF : P.D.IsFredholm)
    (hi : Function.Injective P.J) (hs : ∀ x, P.D x = 0 → ∃ s, P.src s = x)
    (ht : ∀ v, (∀ x, inner ℝ v (P.D x) = 0) → ∃ t, P.tgt t = v)
    (hk : ∀ s, P.tgt (P.d s) = 0 → P.J (P.src s) = 0)
    (C : RGB →ₗ[ℝ] τ) (hc : Function.Injective (P.tgt.comp C))
    (ho : ∀ t, (∀ s, inner ℝ (P.tgt t) (P.tgt (P.d s)) = 0) ↔
      ∃ v, P.tgt (C v) = P.tgt t) :
    P.D.toLinearMap.index = -3 := by
  have hKer : P.D.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hDx : P.D x = 0 := hx
    obtain ⟨s, hsrc⟩ := hs x hDx
    have hRead : P.tgt (P.d s) = 0 :=
      (P.read s).symm.trans ((congrArg P.D hsrc).trans hDx)
    apply hi
    rw [map_zero, ← hsrc]
    exact hk s hRead
  let R : Submodule ℝ P.Y := P.D.range
  have hOrth (v : P.Y) : v ∈ Rᗮ ↔ ∀ x, inner ℝ v (P.D x) = 0 := by
    rw [R.mem_orthogonal' v]
    constructor
    · intro hv x
      exact hv _ ⟨x, rfl⟩
    · rintro hv _ ⟨x, rfl⟩
      exact hv x
  have hDense (v : P.Y) (hv : ∀ s, inner ℝ v (P.tgt (P.d s)) = 0) (x : P.X) :
      inner ℝ v (P.D x) = 0 := by
    have hCont : Continuous (fun y : P.X => inner ℝ v (P.D y)) :=
      continuous_const.inner P.D.continuous
    have hCore : range P.src ⊆ {y : P.X | inner ℝ v (P.D y) = 0} := by
      rintro _ ⟨s, rfl⟩
      change inner ℝ v (P.D (P.src s)) = 0
      rw [P.read s]
      exact hv s
    exact closure_minimal hCore (isClosed_eq hCont continuous_const) (P.source_dense x)
  let A : RGB →ₗ[ℝ] P.Y := P.tgt.comp C
  have hA (v : RGB) : A v ∈ Rᗮ :=
    (hOrth (A v)).mpr (hDense (A v) ((ho (C v)).mpr ⟨v, rfl⟩))
  let L : RGB →ₗ[ℝ] Rᗮ := A.codRestrict Rᗮ hA
  have hInj : Function.Injective L := by
    intro u v h
    exact hc (congrArg Subtype.val h)
  have hSurj : Function.Surjective L := by
    intro y
    have hy := (hOrth y.val).mp y.property
    obtain ⟨t, ht'⟩ := ht y.val hy
    have hTest (s : σ) : inner ℝ (P.tgt t) (P.tgt (P.d s)) = 0 := by
      rw [ht', ← P.read s]
      exact hy (P.src s)
    obtain ⟨v, hv⟩ := (ho t).mp hTest
    exact ⟨v, Subtype.ext (hv.trans ht')⟩
  let E : RGB ≃ₗ[ℝ] Rᗮ := LinearEquiv.ofBijective L ⟨hInj, hSurj⟩
  letI : CompleteSpace R := hF.isClosed_range.completeSpace_coe
  let Q : (P.Y ⧸ R) ≃ₗ[ℝ] Rᗮ :=
    R.quotientEquivOfIsCompl Rᗮ R.isCompl_orthogonal
  have hQRank : Module.finrank ℝ (P.Y ⧸ R) = 3 := by
    calc
      _ = Module.finrank ℝ Rᗮ := Q.finrank_eq
      _ = Module.finrank ℝ RGB := E.symm.finrank_eq
      _ = 3 := by simp [RGB]
  have hKRank : Module.finrank ℝ P.D.ker = 0 := by
    rw [hKer]
    exact Module.finrank_zero_of_subsingleton
  change (Module.finrank ℝ P.D.ker : ℤ) - (Module.finrank ℝ (P.Y ⧸ R) : ℤ) = -3
  norm_num [hKRank, hQRank]

#print axioms count_zero_three

end Knot036.Harmonic
end
