import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartOrdinary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD07Reentry1056 PD08Reentry1057 DG01 DG01.RationalCap

section Chart
variable (X : TopCat.{0}) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (e : OpenPartialHomeomorph X E) (source : e.source = Set.univ)
variable (origin : (0 : E) ∈ e.target) (target : StarConvex ℝ 0 e.target)
include e source origin target

/-- Contractibility on the original chart carrier, transported along the
actual chart homeomorphism. -/
theorem original_chart_contractible : ContractibleSpace X := by
  letI : ContractibleSpace e.target := target.contractibleSpace ⟨0,origin⟩
  let h : X ≃ₜ e.target := ((Homeomorph.Set.univ X).symm.trans
    (Homeomorph.setCongr source.symm)).trans e.toHomeomorphSourceTarget
  exact h.contractibleSpace

def original_chart_contraction : TopCat.Homotopy
    (constantEnd X (e.symm 0)) (𝟙 X) where
  toFun z := e.symm ((z.1 : ℝ) • e z.2)
  continuous_toFun := by
    have he : Continuous e := by
      rw [← continuousOn_univ, ← source]
      exact e.continuousOn
    apply e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).smul (he.comp continuous_snd))
    intro z
    have hx : e z.2 ∈ e.target := e.map_source (by rw [source]; trivial)
    have hh := target hx (sub_nonneg.mpr z.1.property.2) z.1.property.1
      (sub_add_cancel 1 (z.1 : ℝ))
    simpa using hh
  map_zero_left z := by simp [constantEnd]
  map_one_left z := by
    simpa using e.left_inv (show z ∈ e.source by rw [source]; trivial)

def original_chart_H0_equiv : (awQChains X).homology 0 ≃ₗ[ℚ] coeff :=
  original_H0_equiv X (e.symm 0) (original_chart_contraction X e source target)

theorem original_chart_homology_off_zero (q : ℕ) (off : q ≠ 0) :
    Subsingleton ((awQChains X).homology q) := by
  letI := original_chart_contractible X e source origin target
  exact original_contractible_homology_vanish X q off

end Chart

section ActualCap
variable (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (e : OpenPartialHomeomorph U E) (source : e.source = Set.univ)
variable (origin : (0 : E) ∈ e.target) (target : StarConvex ℝ 0 e.target)
variable (dimension : Module.finrank ℝ E = 4)
include e source origin target dimension

/-- This is bijectivity of the retained PD08 cap map itself, on original
chart carriers, when both degrees are away from the sole nonzero degrees. -/
theorem original_actual_cap_off_top_bijective (p q : ℕ) (hp : p ≠ 4) (hq : q ≠ 0)
    (v : (awQChains Y).homology (p + q)) :
    Function.Bijective (actualLocalGradedCompactCap Y U hU p q v) := by
  letI := original_chart_compactSupport_off_top (TopCat.of U) e source origin target dimension p hp
  letI := original_chart_homology_off_zero (TopCat.of U) e source origin target q hq
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · intro z
    exact ⟨0, Subsingleton.elim _ z⟩

def original_chart_D2 (v : (awQChains Y).homology 4) :
    compactSupportCohomology (TopCat.of U) coeff 2 ≃ₗ[ℚ]
      (awQChains (TopCat.of U)).homology 2 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap Y U hU 2 2 v)
    (original_actual_cap_off_top_bijective Y U hU e source origin target dimension 2 2
      (by decide) (by decide) v)

def original_chart_D3 (v : (awQChains Y).homology 4) :
    compactSupportCohomology (TopCat.of U) coeff 3 ≃ₗ[ℚ]
      (awQChains (TopCat.of U)).homology 1 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap Y U hU 3 1 v)
    (original_actual_cap_off_top_bijective Y U hU e source origin target dimension 3 1
      (by decide) (by decide) v)

theorem original_chart_D2_apply (v : (awQChains Y).homology 4)
    (a : compactSupportCohomology (TopCat.of U) coeff 2) :
    original_chart_D2 Y U hU e source origin target dimension v a =
      actualLocalGradedCompactCap Y U hU 2 2 v a := rfl

theorem original_chart_D3_apply (v : (awQChains Y).homology 4)
    (a : compactSupportCohomology (TopCat.of U) coeff 3) :
    original_chart_D3 Y U hU e source origin target dimension v a =
      actualLocalGradedCompactCap Y U hU 3 1 v a := rfl

theorem original_chart_D2_left_inverse (v : (awQChains Y).homology 4) :
    Function.LeftInverse (original_chart_D2 Y U hU e source origin target dimension v).symm
      (actualLocalGradedCompactCap Y U hU 2 2 v) :=
  (original_chart_D2 Y U hU e source origin target dimension v).left_inv

theorem original_chart_D2_right_inverse (v : (awQChains Y).homology 4) :
    Function.RightInverse (original_chart_D2 Y U hU e source origin target dimension v).symm
      (actualLocalGradedCompactCap Y U hU 2 2 v) :=
  (original_chart_D2 Y U hU e source origin target dimension v).right_inv

theorem original_chart_D3_left_inverse (v : (awQChains Y).homology 4) :
    Function.LeftInverse (original_chart_D3 Y U hU e source origin target dimension v).symm
      (actualLocalGradedCompactCap Y U hU 3 1 v) :=
  (original_chart_D3 Y U hU e source origin target dimension v).left_inv

theorem original_chart_D3_right_inverse (v : (awQChains Y).homology 4) :
    Function.RightInverse (original_chart_D3 Y U hU e source origin target dimension v).symm
      (actualLocalGradedCompactCap Y U hU 3 1 v) :=
  (original_chart_D3 Y U hU e source origin target dimension v).right_inv

end ActualCap
#print axioms original_chart_contractible
#print axioms original_chart_H0_equiv
#print axioms original_chart_homology_off_zero
#print axioms original_chart_D2
#print axioms original_chart_D3
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
