import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization

/-! Naturality at an actual fixed point, with the original integral and
rational local homology maps.  Clearing denominators transfers equality of
the integral action to the full rational local homology, without a rank or
finite-dimensionality premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
open CategoryTheory Set Function DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.LocalDegree
open DG01 DG01.RationalCap PD05

variable {X : Type} [TopologicalSpace X]

def homeoMap (h : X ≃ₜ X) : C(X,X) := ⟨h,h.continuous⟩

def fixedComplement (h : X ≃ₜ X) (p : X) (hp : h p = p) :
    MapsTo h ({p}ᶜ : Set X) ({p}ᶜ : Set X) :=
  fun z hz hzp => hz (h.injective (hzp.trans hp.symm))

abbrev localIntegralEnd (h : X ≃ₜ X) (p : X) (hp : h p = p) (k : ℕ) :=
  integralRelativeHomologyMap k (homeoMap h) (fixedComplement h p hp)

abbrev localRationalEnd (h : X ≃ₜ X) (p : X) (hp : h p = p) (k : ℕ) :=
  HomologicalComplex.homologyMap (qSubsetMap (homeoMap h) (fixedComplement h p hp)) k

theorem rational_fixed_of_integral (h : X ≃ₜ X) (p : X) (hp : h p = p) (k : ℕ)
    (hint : ∀ z : integralLocalHomology k p, localIntegralEnd h p hp k z = z) :
    ∀ z : supportH k ({p} : Set X), (localRationalEnd h p hp k).hom z = z := by
  intro z
  let R := integerToRationalRelativeH ({p}ᶜ : Set X) k
  obtain ⟨m, hm, u, hu⟩ := (PD04.actual_relative_integer_to_rational ({p}ᶜ : Set X) k).1 z
  have hn := ConcreteCategory.congr_hom
    (integerToRationalRelativeH_natural (homeoMap h) (fixedComplement h p hp) k) u
  change R.hom (localIntegralEnd h p hp k u) = (localRationalEnd h p hp k).hom (R.hom u) at hn
  have hn' : (localRationalEnd h p hp k).hom (R.hom u) = R.hom u :=
    hn.symm.trans (congrArg R.hom (hint u))
  have hz : (m : ℚ) • ((localRationalEnd h p hp k).hom z - z) = 0 := by
    rw [smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      ←map_nsmul, hu, hn', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hm.ne'))

theorem absoluteRestriction_as_projection (p : X) (k : ℕ) :
    PD06.absoluteRestriction X k ({p} : Set X) =
      HomologicalComplex.homologyMap (qSubsetπ ({p}ᶜ : Set X)) k := by
  let hsub : ({p} : Set X) ⊆ univ := subset_univ _
  have hπ : qSubsetπ ((univ : Set X)ᶜ) ≫ supportRestrictChain hsub =
      qSubsetπ ({p}ᶜ : Set X) := by
    have h := original_rational_π_nat (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) ((univ : Set X)ᶜ) ({p}ᶜ : Set X) from
        fun y hy => (hy (mem_univ y)).elim)
    have hId : qPush (𝟙 (TopCat.of X)) = 𝟙 _ :=
      (TopCat.toSSet ⋙ QF).map_id (TopCat.of X)
    change qSubsetπ ((univ : Set X)ᶜ) ≫ supportRestrictChain hsub =
      qPush (𝟙 (TopCat.of X)) ≫ qSubsetπ ({p}ᶜ : Set X) at h
    exact h.trans (by rw [hId, Category.id_comp])
  change (PD06.absoluteToUnivSupport X k).hom ≫ supportRestrictH k hsub = _
  rw [PD06.absoluteToUnivSupport_is_projection]
  change (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k).map
      (qSubsetπ ((univ : Set X)ᶜ)) ≫
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k).map
      (supportRestrictChain hsub) = _
  rw [←Functor.map_comp, hπ]
  rfl

theorem absoluteRestriction_fixed_natural
    (h : X ≃ₜ X) (p : X) (hp : h p = p) (k : ℕ) :
    HomologicalComplex.homologyMap (qPush (TopCat.ofHom (homeoMap h))) k ≫
      PD06.absoluteRestriction X k ({p} : Set X) =
    PD06.absoluteRestriction X k ({p} : Set X) ≫ localRationalEnd h p hp k := by
  rw [absoluteRestriction_as_projection]
  have hπ := original_rational_π_nat (homeoMap h) (fixedComplement h p hp)
  have hh := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k).map f) hπ.symm
  simp only [Functor.map_comp] at hh
  exact hh

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.LocalDegree
