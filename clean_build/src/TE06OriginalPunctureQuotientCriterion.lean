import TE06OriginalShuffleRelativeCongruence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Limits DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalPunctureChainMap (X : TopCat.{0}) (x : X) :=
  originalChainPush (originalSubspaceInclusion X (puncture X x))

abbrev originalPunctureRelative (X : TopCat.{0}) (x : X) :=
  cokernel (originalPunctureChainMap X x)

abbrev originalPunctureProjection (X : TopCat.{0}) (x : X) :=
  cokernel.π (originalPunctureChainMap X x)

theorem originalPunctureProjection_eq_zero (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : (chainComplexQ X).X r) :
    (originalPunctureProjection X x).f r z = 0 ↔ z ∈ originalPunctureSupports X x r := by
  exact chainCokernelπ_eq_zero_iff (originalPunctureChainMap X x) r z

theorem originalPunctureProjection_surjective (X : TopCat.{0}) (x : X) (r : ℕ) :
    Function.Surjective ((originalPunctureProjection X x).f r).hom :=
  chainCokernelπ_surjective (originalPunctureChainMap X x) r

theorem originalPunctureProjection_d (X : TopCat.{0}) (x : X) (i j : ℕ)
    (z : (chainComplexQ X).X i) :
    (originalPunctureRelative X x).d i j ((originalPunctureProjection X x).f i z) =
      (originalPunctureProjection X x).f j ((chainComplexQ X).d i j z) :=
  congrArg (fun F : (chainComplexQ X).X i ⟶ (originalPunctureRelative X x).X j => F z)
    ((originalPunctureProjection X x).comm i j)

theorem originalPunctureRelativeCycle_iff (X : TopCat.{0}) (x : X) (r : ℕ)
    (a : (chainComplexQ X).X (r+1)) :
    originalPunctureRelativeCycle X x r a ↔
      (originalPunctureRelative X x).d (r+1) r ((originalPunctureProjection X x).f (r+1) a) = 0 := by
  rw [originalPunctureProjection_d]
  exact (originalPunctureProjection_eq_zero X x r _).symm

theorem originalPunctureRelativeCongruent_iff (X : TopCat.{0}) (x : X) (r : ℕ)
    (a b : (chainComplexQ X).X r) :
    originalPunctureRelativeCongruent X x r a b ↔
      ∃ z : (originalPunctureRelative X x).X (r+1),
        (originalPunctureProjection X x).f r a - (originalPunctureProjection X x).f r b =
          (originalPunctureRelative X x).d (r+1) r z := by
  let C := chainComplexQ X
  let Q := originalPunctureRelative X x
  let π := originalPunctureProjection X x
  have hπ (z : C.X (r+1)) : π.f r (a-b-C.d (r+1) r z) =
      π.f r a - π.f r b - Q.d (r+1) r (π.f (r+1) z) := by
    change (π.f r).hom (a-b-(C.d (r+1) r).hom z) =
      (π.f r).hom a-(π.f r).hom b-(Q.d (r+1) r).hom ((π.f (r+1)).hom z)
    rw [map_sub,map_sub, ← originalPunctureProjection_d X x (r+1) r z]
  constructor
  · rintro ⟨z,hz⟩
    have h₀ := (originalPunctureProjection_eq_zero X x r _).mpr hz
    refine ⟨π.f (r+1) z,sub_eq_zero.mp ?_⟩
    exact (hπ z).symm.trans h₀
  · rintro ⟨Z,hZ⟩
    obtain ⟨z,e⟩ := originalPunctureProjection_surjective X x (r+1) Z
    refine ⟨z,(originalPunctureProjection_eq_zero X x r _).mp ?_⟩
    exact (hπ z).trans (sub_eq_zero.mpr (hZ.trans
      (congrArg (fun a : Q.X (r+1) => Q.d (r+1) r a) e.symm)))

#print axioms originalPunctureProjection_eq_zero
#print axioms originalPunctureRelativeCycle_iff
#print axioms originalPunctureRelativeCongruent_iff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
