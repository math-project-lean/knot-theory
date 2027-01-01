import SC25TopDimension
import SC25OrdinaryEvaluation
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Complex-valued cochain detection uses algebraic extension from the
image of the original rational differential. No finite rational-coordinate
span of a global complex cochain is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC20Actual CurrentCoefficients
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- A linear functional vanishing on the kernel factors through the
actual differential and extends from its image by vector-space splitting. -/
theorem linear_factor_of_ker_le {V W U : Type} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U] [Module ℚ V] [Module ℚ W] [Module ℚ U]
    (D : V →ₗ[ℚ] W) (a : V →ₗ[ℚ] U) (h : LinearMap.ker D ≤ LinearMap.ker a) :
    ∃ H : W →ₗ[ℚ] U, a = H.comp D := by
  let q := (LinearMap.ker D).liftQ a h
  let f : LinearMap.range D →ₗ[ℚ] U := q.comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨H, hH⟩ := f.exists_extend
  refine ⟨H, ?_⟩
  apply LinearMap.ext
  intro v
  have hr : D.quotKerEquivRange ((LinearMap.ker D).mkQ v) = D.rangeRestrict v := rfl
  have hs := D.quotKerEquivRange.symm_apply_apply ((LinearMap.ker D).mkQ v)
  rw [hr] at hs
  have hv := LinearMap.congr_fun hH (D.rangeRestrict v)
  change H (D v) = q (D.quotKerEquivRange.symm (D.rangeRestrict v)) at hv
  rw [hs] at hv
  exact hv.symm

theorem cochain_primitive_of_cycles_zero (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (a : K.X 4 ⟶ complexCoeff)
    (hz : ∀ z : K.cycles 4, a.hom ((K.iCycles 4).hom z) = 0) :
    ∃ H : K.X 3 ⟶ complexCoeff, a = K.d 4 3 ≫ H := by
  have hker : LinearMap.ker (K.d 4 3).hom ≤ LinearMap.ker a.hom := by
    intro v hv
    change a.hom v = 0
    have hc : (K.d 4 3).hom v = 0 := hv
    have h := hz (K.moduleCatCyclesMk v 3 (by simp) hc)
    simpa only [HomologicalComplex.iCycles_moduleCatCyclesMk] using h
  obtain ⟨H, hH⟩ := linear_factor_of_ker_le (K.d 4 3).hom a.hom hker
  exact ⟨ModuleCat.ofHom H, ModuleCat.hom_ext hH⟩

theorem cochain_evaluation_zero_on_cycles (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (a : K.X 4 ⟶ complexCoeff) (ha : K.d 5 4 ≫ a = 0)
    (F : K.cycles 4)
    (hF : ∀ w : K.homology 4, ∃ c : ℚ, c • (K.homologyπ 4).hom F = w)
    (haF : a.hom ((K.iCycles 4).hom F) = 0) :
    ∀ z : K.cycles 4, a.hom ((K.iCycles 4).hom z) = 0 := by
  have hc : (K.sc 4).f ≫ a = 0 := by
    change K.d ((ComplexShape.down ℕ).prev 4) 4 ≫ a = 0
    rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
    exact ha
  let φ := chainKronecker (K.sc 4) a hc
  have he (z : K.cycles 4) : φ.hom ((K.homologyπ 4).hom z) = a.hom ((K.iCycles 4).hom z) :=
    ConcreteCategory.congr_hom (chainKronecker_π (K.sc 4) a hc) z
  have hφ : φ.hom ((K.homologyπ 4).hom F) = 0 := (he F).trans haF
  intro z
  obtain ⟨c, hc⟩ := hF ((K.homologyπ 4).hom z)
  rw [← he z, ← hc, map_smul, hφ, smul_zero]

theorem cochain_class_eq_of_evaluation (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (a b : K.X 4 ⟶ complexCoeff) (ha : K.d 5 4 ≫ a = 0) (hb : K.d 5 4 ≫ b = 0)
    (F : K.cycles 4)
    (hF : ∀ w : K.homology 4, ∃ c : ℚ, c • (K.homologyπ 4).hom F = w)
    (hab : a.hom ((K.iCycles 4).hom F) = b.hom ((K.iCycles 4).hom F)) :
    P022Homological.cochainClass (P022Homological.coefficientDualComplex ℂ complexCoeff K) 4 a ha =
      P022Homological.cochainClass (P022Homological.coefficientDualComplex ℂ complexCoeff K) 4 b hb := by
  have hc : K.d 5 4 ≫ (a-b) = 0 := by rw [Preadditive.comp_sub, ha, hb, sub_zero]
  have he : (a-b).hom ((K.iCycles 4).hom F) = 0 := sub_eq_zero.mpr hab
  obtain ⟨H, hH⟩ := cochain_primitive_of_cycles_zero K (a-b)
    (cochain_evaluation_zero_on_cycles K (a-b) hc F hF he)
  let D := P022Homological.coefficientDualComplex ℂ complexCoeff K
  unfold P022Homological.cochainClass
  apply (D.moduleCat_homologyπ_eq_iff (n := 4) (m := 3) (by simp) _ _).mpr
  refine ⟨H, ?_⟩
  have hi (c : D.X 4) (hc : (D.d 4 5).hom c = 0) :
      (D.iCycles 4).hom ((P022Homological.cochainCyclesToCategorical D 4).hom ⟨c,hc⟩) = c :=
    ConcreteCategory.congr_hom (P022Homological.cochainCyclesToCategorical_i D 4) ⟨c,hc⟩
  rw [hi a ha, hi b hb]
  exact hH.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Detection of arbitrary complex-valued ordinary degree-four cohomology
by the original fundamental class, once its local positivity gives nonzero. -/
theorem ordinaryTop_class_eq_of_evaluation
    (hF : PD11.originalRelativeFundamentalClass x d n hn ≠ 0)
    (a b : (AD06.relativeOrdinary x d n hn).X 4 ⟶ complexCoeff)
    (ha : (AD06.relativeOrdinary x d n hn).d 5 4 ≫ a = 0)
    (hb : (AD06.relativeOrdinary x d n hn).d 5 4 ≫ b = 0)
    (hab : a.hom (PD12.originalPhysicalCycle x d n hn) =
      b.hom (PD12.originalPhysicalCycle x d n hn)) :
    P022Homological.cochainClass
      (P022Homological.coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) 4 a ha =
    P022Homological.cochainClass
      (P022Homological.coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) 4 b hb := by
  have hp : ((AD06.relativeOrdinary x d n hn).homologyπ 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) =
      PD11.originalRelativeFundamentalClass x d n hn := PD12.originalPhysicalRationalCycle_class x d n hn
  have hi : ((AD06.relativeOrdinary x d n hn).iCycles 4).hom
      (PD12.originalPhysicalRationalCycle x d n hn) =
      PD12.originalPhysicalCycle x d n hn := PD12.originalPhysicalRationalCycle_i x d n hn
  apply cochain_class_eq_of_evaluation (AD06.relativeOrdinary x d n hn) a b ha hb
    (PD12.originalPhysicalRationalCycle x d n hn)
  · intro w
    rw [hp]
    exact rationalTopHomology_spanned x d n hn _ hF w
  · rw [hi]
    exact hab

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
