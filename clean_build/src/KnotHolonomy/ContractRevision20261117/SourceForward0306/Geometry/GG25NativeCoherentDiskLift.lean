import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeDiskCoverRange
import KnotHolonomy.ContractRevision20261109.SourceCapLocalNativeLift
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
private theorem nth_mem_nativeRange (n : ℕ) (r : ℝ) (w b : puncturedNativeDisk r)
    (he : nativeDiskCover n r w=b) (u : FundamentalGroup (puncturedNativeDisk r) b) :
    u ^ n ∈ (FundamentalGroup.mapOfEq (nativeDiskCoverMap n r) he).range := by
  subst b
  have H : u^n ∈ (FundamentalGroup.map (nativeDiskCoverMap n r) w).range := by
    apply (nativeDiskCover_range_iff_winding_dvd n r w _).mpr
    refine ⟨Multiplicative.toAdd (nativeDiskWinding _ u),?_⟩
    rw [map_pow]
    change n • (Multiplicative.toAdd (nativeDiskWinding _ u)) = _
    rw [nsmul_eq_mul]
  obtain ⟨z,hz⟩ := H
  refine ⟨z,?_⟩
  have eqr (f : C(puncturedNativeDisk r,puncturedNativeDisk r)) (a : puncturedNativeDisk r)
      (b : FundamentalGroup (puncturedNativeDisk r) a) :
      (FundamentalGroup.mapOfEq f (rfl : f a=f a)) b=(FundamentalGroup.map f a) b := by
    rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.map_apply]; exact Path.Homotopic.Quotient.cast_rfl_rfl _
  exact (eqr (nativeDiskCoverMap n r) w z).trans hz

theorem existsUnique_coherentNativeDiskLift (n : ℕ) (hn : 0<n) (r s : ℝ)
    (h : C(puncturedNativeDisk r,puncturedNativeDisk s))
    (v : puncturedNativeDisk r) (w : puncturedNativeDisk s)
    (he : nativeDiskCover n s w=h (nativeDiskCover n r v)) :
    ∃! F : C(puncturedNativeDisk r,puncturedNativeDisk s), F v=w ∧
      nativeDiskCover n s ∘ F = h ∘ nativeDiskCover n r := by
  letI := nativeDisk_pathConnected v
  letI := nativeDisk_locallyPathConnected r
  let C := nativeDiskCoverMap n r
  let hcov := nativeDiskCover_isCoveringMap n hn s
  apply hcov.existsUnique_continuousMap_lifts_of_range_le (f:=h.comp C) he
  rintro y ⟨z,rfl⟩
  rw [FundamentalGroup.map_comp,MonoidHom.comp_apply]
  have heq := nativeDiskClass_eq_positive_zpow (nativeDiskCover n r v) ((FundamentalGroup.map C v) z)
  rw [nativeDiskWinding_cover_integer] at heq
  rw [heq,mul_comm,zpow_mul, zpow_natCast]
  erw [map_pow]
  exact nth_mem_nativeRange n s w _ he _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.existsUnique_coherentNativeDiskLift
