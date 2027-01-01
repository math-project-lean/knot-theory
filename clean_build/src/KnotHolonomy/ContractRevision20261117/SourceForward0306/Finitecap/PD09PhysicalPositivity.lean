import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11Physical

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD04 PD05 PD06 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- The literal original native oriented four-cube stays nonzero after
rationalization in every physical chart. -/
theorem original_four_point_orientation_ne_zero
    {X : Type} [TopologicalSpace X] [T2Space X]
    (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p, p ∈ (a p).source) (p : X) :
    trueFourPointOrientation a ac p ≠ 0 := by
  let A := actualPhysicalChartNormalizingIso 4 (a p) p (ac p)
  obtain ⟨cal,hcal,_⟩ := four_true_local_calibration
  intro hz
  have hq : (integerToRationalRelativeH ({p}ᶜ) 4).hom
      (A.inv.hom literalFourClass) = 0 := hz
  obtain ⟨m,hm,hv⟩ := (actual_relative_integer_to_rational ({p}ᶜ) 4).2 _ hq
  have hh := congrArg (fun z => cal (A.hom.hom z)) hv
  simp only [map_nsmul, map_zero] at hh
  have hi : A.hom.hom (A.inv.hom literalFourClass) = literalFourClass :=
    ConcreteCategory.congr_hom A.inv_hom_id literalFourClass
  rw [hi,hcal] at hh
  have hm0 : (m : ℤ) = 0 := by simpa only [nsmul_eq_mul, mul_one] using hh
  omega

/-- Positivity of an original absolute orientation implies nonvanishing
on every nonempty original support. -/
theorem original_positive_absolute_support_ne_zero
    (X : Type) [TopologicalSpace X] (n : ℕ)
    (o : ∀ p : X, supportH n ({p} : Set X)) (nozero : ∀ p, o p ≠ 0)
    (v : AbsoluteH X n)
    (positive : positiveReadback n o ((absoluteToUnivSupport X n).hom.hom v))
    (K : Set X) (nonempty : K.Nonempty) :
    (absoluteRestriction X n K).hom v ≠ 0 := by
  obtain ⟨p,hp⟩ := nonempty
  have hpK : ({p} : Set X) ⊆ K := singleton_subset_iff.mpr hp
  have hcomp := supportRestriction_comp n (subset_univ K) hpK
    ((absoluteToUnivSupport X n).hom.hom v)
  have hpos := positive ⟨p,mem_univ p⟩
  have read : supportRestriction n hpK ((absoluteRestriction X n K).hom v) = o p :=
    hcomp.trans hpos
  intro hz
  rw [hz,map_zero] at read
  exact nozero p read.symm

/-- The cap/double class is precisely the class retained in PD11Physical,
chosen from the single accepted PD06 physical orientation package. -/
theorem original_double_support_ne_zero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (K : Set (GC01.ActualAuxiliaryDouble x d n hn)) (nonempty : K.Nonempty) :
    (absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4 K).hom
      (PD11.originalDoubleFundamentalClass x d n hn) ≠ 0 := by
  letI := GC01.actualBoundaryChartedSpace x d n hn
  letI := censusCapT2 (GC01.actualGC01Data x d n hn)
  apply original_positive_absolute_support_ne_zero _ 4 _ _ _
    (PD11.originalDoubleFundamentalClass_spec x d n hn).1 K nonempty
  intro p
  exact original_four_point_orientation_ne_zero _ _ p

#print axioms original_four_point_orientation_ne_zero
#print axioms original_double_support_ne_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
