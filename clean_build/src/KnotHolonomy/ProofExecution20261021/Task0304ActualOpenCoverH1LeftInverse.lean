import KnotHolonomy.Topology.BasedVanKampen
import KnotHolonomy.Topology.RationalHurewiczEquiv
import KnotHolonomy.Topology.SingularLoopNaturality
import KnotHolonomy.ProofExecution20261021.Task0304ActualBasedLoopPositiveMultiple

/-! An actual rational H1 left inverse for one inclusion in an open cover.
The overlap map is assumed zero in the unchanged singular H1 functor.
No finite-dimensionality, H1(V)=0, or higher-degree duality is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverH1LeftInverse
open Set CategoryTheory
open scoped Topology TensorProduct
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology
open SingularLoopClass SingularLoopNaturality RationalHurewicz
open Task0304ActualBasedLoopPositiveMultiple

private def linearizePi1Hom
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (p : X) (M : Type u) [AddCommGroup M] [Module ℚ M]
    (h : FundamentalGroup X p →* Multiplicative M) : H1Q X →ₗ[ℚ] M :=
  let a : AbelianLoopModule p →+ M := (Abelianization.lift h).toAdditive
  (a.toIntLinearMap.liftBaseChange ℚ).comp
    (degreeOneHurewiczQ p).symm.toLinearMap

private theorem linearizePi1Hom_loop
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (p : X) (M : Type u) [AddCommGroup M] [Module ℚ M]
    (h : FundamentalGroup X p →* Multiplicative M) (γ : Path p p) :
    linearizePi1Hom p M h (loopClass γ) =
      Multiplicative.toAdd (h (FundamentalGroup.fromPath ⟦γ⟧)) := by
  let a : AbelianLoopModule p →+ M := (Abelianization.lift h).toAdditive
  change (a.toIntLinearMap.liftBaseChange ℚ)
    (backwardTensor p (loopClass γ)) = _
  rw [backwardTensor_loop, LinearMap.liftBaseChange_tmul]
  simp only [one_smul]
  rfl

/-- The literal U inclusion has an actual rational H1 left inverse whenever
its overlap inclusion is zero on actual H1. All topology and basepoints remain
those of the supplied space and inherited open subspaces. -/
theorem actual_open_cover_h1_left_inverse
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (U V : Set X) [PathConnectedSpace ↥U] [PathConnectedSpace ↥V]
    [PathConnectedSpace ↥(U ∩ V)]
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (p : X) (hp : p ∈ U ∩ V)
    (hzero : (H1Functor.map (TopCat.ofHom
      (BasedVanKampen.leftMap U V))).hom = 0) :
    ∃ R : H1Q X →ₗ[ℚ] H1Q ↥U,
      R.comp (H1Functor.map (TopCat.ofHom
        (BasedVanKampen.ambientMap U))).hom = LinearMap.id := by
  classical
  let pU : ↥U := ⟨p,hp.1⟩
  let pV : ↥V := ⟨p,hp.2⟩
  let pI : ↥(U ∩ V) := ⟨p,hp⟩
  let G := Multiplicative (H1Q ↥U)
  let fU : FundamentalGroup ↥U pU →* G := fundamentalGroupLoopClass pU
  let fV : FundamentalGroup ↥V pV →* G := 1
  have hcompat :
      fU.comp (FundamentalGroup.map (BasedVanKampen.leftMap U V) pI) =
      fV.comp (FundamentalGroup.map (BasedVanKampen.rightMap U V) pI) := by
    ext g
    refine Quotient.inductionOn g ?_
    intro γ
    change loopClass (γ.map (BasedVanKampen.leftMap U V).continuous) = 0
    have hz := congrArg (fun L => L (loopClass γ)) hzero
    simpa only [loopClass_map, LinearMap.zero_apply] using hz
  obtain ⟨h,⟨hleft,_hright⟩,_hunique⟩ :=
    BasedVanKampen.basedOpenCoverUniversal U V p hp hU hV hcover G fU fV hcompat
  let R : H1Q X →ₗ[ℚ] H1Q ↥U := linearizePi1Hom p (H1Q ↥U) h
  let I : H1Q ↥U →ₗ[ℚ] H1Q X :=
    (H1Functor.map (TopCat.ofHom (BasedVanKampen.ambientMap U))).hom
  have hloop (γ : Path pU pU) : R (I (loopClass γ)) = loopClass γ := by
    change linearizePi1Hom p (H1Q ↥U) h
      ((H1Functor.map (TopCat.ofHom (BasedVanKampen.ambientMap U))).hom
        (loopClass γ)) = _
    rw [loopClass_map, linearizePi1Hom_loop]
    have hh := congrArg (fun g => g (FundamentalGroup.fromPath ⟦γ⟧)) hleft
    change h (FundamentalGroup.fromPath
      ⟦γ.map (BasedVanKampen.ambientMap U).continuous⟧) =
        Multiplicative.ofAdd (loopClass γ) at hh
    exact congrArg Multiplicative.toAdd hh
  refine ⟨R,?_⟩
  apply LinearMap.ext
  intro z
  change R (I z) = z
  obtain ⟨n,hn,γ,hγ⟩ := actual_h1q_positive_multiple_based_loop pU z
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hscaled : (n : ℚ) • R (I z) = (n : ℚ) • z := by
    simpa only [hγ, map_smul] using hloop γ
  have hcancel := congrArg (fun y : H1Q ↥U => (n : ℚ)⁻¹ • y) hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hnQ, one_smul] using hcancel

end KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverH1LeftInverse
