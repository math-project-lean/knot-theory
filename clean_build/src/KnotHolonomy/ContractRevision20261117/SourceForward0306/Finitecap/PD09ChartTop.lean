import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RetainedNormalization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD07Reentry1056 PD04 DG01

/-- The top support stages are the duals of the actual PD04 positive
relative-homology lines. The line is obtained from PD04's original native
four-cube calibration. -/
theorem original_chart_cofinal_top_lines
    (X : TopCat.{0}) [T2Space X] (e : OpenPartialHomeomorph X (V 4))
    (source : e.source = Set.univ) (origin : (0 : V 4) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) (K : CompactSupportIndex X) :
    ∃ L : CompactSupportIndex X, K ≤ L ∧
      Nonempty (SupportStage X coeff 4 L ≃ₗ[ℚ] ℚ) := by
  obtain ⟨L,larger,star,nonempty⟩ := original_chart_cofinal_radial X e source origin target K
  obtain ⟨_,_,_,z,_,_,G,_⟩ := PD04.actual.positive4 e (L : Set X) L.property
    (by rw [source]; exact Set.subset_univ _) star nonempty
  exact ⟨L, larger, ⟨((actualSupportStageUCT X 4 L).trans
    (LinearEquiv.congrLeft ℚ ℚ G)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)⟩⟩

/-- Direct-limit transition is the accepted transition of the original
compact-support representatives. -/
theorem original_support_of_transition (X : TopCat.{0}) (q : ℕ)
    (K L : CompactSupportIndex X) (hKL : K ≤ L) (a : SupportStage X coeff q K) :
    compactSupportOf X coeff q L (supportStageMap X coeff q K L hKL a) =
      compactSupportOf X coeff q K a := by
  classical
  exact Module.DirectLimit.of_f

/-- A nonzero scalar functional on a one-dimensional original stage is
injective. This is an internal algebra lemma, with both actual arguments
kept available for the support calculation. -/
theorem line_functional_injective {A : Type} [AddCommGroup A] [Module ℚ A]
    (e : A ≃ₗ[ℚ] ℚ) (f : A →ₗ[ℚ] ℚ) (u : A) (hu : f u ≠ 0) :
    Function.Injective f := by
  have rep (a : A) : a = (e a) • e.symm 1 := by
    apply e.injective
    simp
  have formula (a : A) : f a = (e a) * f (e.symm 1) := by
    conv_lhs => rw [rep a]
    simp
  have nonzero : f (e.symm 1) ≠ 0 := by
    intro h
    apply hu
    rw [formula u, h, mul_zero]
  intro a b hab
  apply e.injective
  exact (mul_right_cancel₀ nonzero) ((formula a).symm.trans (hab.trans (formula b)))

/-- If the original compact-support colimit has cofinally one-dimensional
actual stages, any nonzero scalar cap functional on it is bijective. -/
theorem cofinal_lines_scalar_bijective (X : TopCat.{0}) (q : ℕ)
    (lines : ∀ K : CompactSupportIndex X, ∃ L : CompactSupportIndex X,
      K ≤ L ∧ Nonempty (SupportStage X coeff q L ≃ₗ[ℚ] ℚ))
    (f : compactSupportCohomology X coeff q →ₗ[ℚ] ℚ)
    (u : compactSupportCohomology X coeff q) (hu : f u ≠ 0) :
    Function.Bijective f := by
  have kernel : ∀ a, f a = 0 → a = 0 := by
    intro a ha
    obtain ⟨K,x,rfl⟩ := PD07Data.actual.representative X coeff q a
    obtain ⟨J,y,hy⟩ := PD07Data.actual.representative X coeff q u
    let N : CompactSupportIndex X := ⟨(K : Set X) ∪ (J : Set X), K.property.union J.property⟩
    obtain ⟨L,hNL,⟨e⟩⟩ := lines N
    have hKL : K ≤ L := (show (K : Set X) ⊆ (N : Set X) from Set.subset_union_left).trans hNL
    have hJL : J ≤ L := (show (J : Set X) ⊆ (N : Set X) from Set.subset_union_right).trans hNL
    let xL := supportStageMap X coeff q K L hKL x
    let yL := supportStageMap X coeff q J L hJL y
    let g := f.comp (compactSupportOf X coeff q L)
    have hxL : compactSupportOf X coeff q L xL = compactSupportOf X coeff q K x :=
      original_support_of_transition X q K L hKL x
    have hyL : compactSupportOf X coeff q L yL = u :=
      (original_support_of_transition X q J L hJL y).trans hy
    have hg : g yL ≠ 0 := by simpa only [g, LinearMap.comp_apply, hyL] using hu
    have hzero : xL = 0 := line_functional_injective e g yL hg (by
      change f (compactSupportOf X coeff q L xL) = g 0
      rw [hxL, ha, map_zero])
    rw [← hxL, hzero, map_zero]
  constructor
  · intro a b hab
    have h : a - b = 0 := kernel (a - b) (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp h
  · intro r
    refine ⟨(r / f u) • u, ?_⟩
    rw [map_smul]
    change r / f u * f u = r
    exact div_mul_cancel₀ r hu

#print axioms original_chart_cofinal_top_lines
#print axioms cofinal_lines_scalar_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
