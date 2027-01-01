import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalTensorProjection
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exact source-only TE05 H² mechanism. This is the genuine dual
cochain quotient for the original coefficient, not H₂ or a dimension proxy.
The final actual receiver instantiates this with the new TE04Data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.CohomologyReceiver
open TE04.NormalizedProduct
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev OriginalCochain (C : RationalChains) (n : ℕ) := C.X n →ₗ[ℚ] rationalCoefficient

def originalCoboundary (C : RationalChains) (n : ℕ) :
    OriginalCochain C n →ₗ[ℚ] OriginalCochain C (n + 1) where
  toFun a := a.comp (C.d (n + 1) n).hom
  map_add' a b := by ext x; rfl
  map_smul' c a := by ext x; rfl

def OriginalCycleTwo (C : RationalChains) : Submodule ℚ (OriginalCochain C 2) :=
  LinearMap.ker (originalCoboundary C 2)

private theorem originalδ1_cycle (C : RationalChains) (a : OriginalCochain C 1) :
    originalCoboundary C 1 a ∈ OriginalCycleTwo C := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  change a (C.d 2 1 (C.d 3 2 z)) = 0
  have h : C.d 2 1 (C.d 3 2 z) = 0 :=
    congrArg (fun f : C.X 3 ⟶ C.X 1 => f z) (C.d_comp_d 3 2 1)
  rw [h, map_zero]

def originalδ1_into_cycles (C : RationalChains) : OriginalCochain C 1 →ₗ[ℚ] OriginalCycleTwo C :=
  (originalCoboundary C 1).codRestrict _ (originalδ1_cycle C)

def OriginalBoundariesTwo (C : RationalChains) : Submodule ℚ (OriginalCycleTwo C) :=
  LinearMap.range (originalδ1_into_cycles C)

private abbrev originalModuleQuotient (V : Type) [AddCommGroup V] [Module ℚ V]
    (U : Submodule ℚ V) : Type := V ⧸ U

abbrev OriginalCohomologyTwo (C : RationalChains) : Type :=
  originalModuleQuotient (↥(OriginalCycleTwo C)) (OriginalBoundariesTwo C)

def originalPullCochain {C D : RationalChains} (f : C ⟶ D) (n : ℕ) :
    OriginalCochain D n →ₗ[ℚ] OriginalCochain C n where
  toFun a := a.comp (f.f n).hom
  map_add' a b := by ext z; rfl
  map_smul' c a := by ext z; rfl

private theorem originalPullCochain_δ {C D : RationalChains} (f : C ⟶ D) (n : ℕ)
    (a : OriginalCochain D n) :
    originalCoboundary C n (originalPullCochain f n a) =
      originalPullCochain f (n + 1) (originalCoboundary D n a) := by
  apply LinearMap.ext
  intro z
  change a (f.f n (C.d (n + 1) n z)) = a (D.d (n + 1) n (f.f (n + 1) z))
  exact congrArg a ((congrArg (fun L : C.X (n + 1) ⟶ D.X n => L z) (f.comm (n + 1) n)).symm)

def originalPullCyclesTwo {C D : RationalChains} (f : C ⟶ D) :
    OriginalCycleTwo D →ₗ[ℚ] OriginalCycleTwo C :=
  ((originalPullCochain f 2).comp (OriginalCycleTwo D).subtype).codRestrict _ (fun a => by
    apply LinearMap.mem_ker.mpr
    change originalCoboundary C 2 (originalPullCochain f 2 a.val) = 0
    rw [originalPullCochain_δ, LinearMap.mem_ker.mp a.property, map_zero])

private theorem originalPull_preserves_boundaries {C D : RationalChains} (f : C ⟶ D) :
    OriginalBoundariesTwo D ≤ Submodule.comap (originalPullCyclesTwo f) (OriginalBoundariesTwo C) := by
  rintro z ⟨a, rfl⟩
  refine ⟨originalPullCochain f 1 a, ?_⟩
  apply Subtype.ext
  change originalCoboundary C 1 (originalPullCochain f 1 a) =
    originalPullCochain f 2 (originalCoboundary D 1 a)
  exact originalPullCochain_δ f 1 a

private abbrev originalModuleQuotientMap {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (U : Submodule ℚ V) (S : Submodule ℚ W)
    (L : V →ₗ[ℚ] W) (h : U ≤ Submodule.comap L S) :
    originalModuleQuotient V U →ₗ[ℚ] originalModuleQuotient W S :=
  U.mapQ S L h

set_option maxHeartbeats 500000 in
def originalCohomologyTwoPull {C D : RationalChains} (f : C ⟶ D) :=
  originalModuleQuotientMap (V := ↥(OriginalCycleTwo D)) (W := ↥(OriginalCycleTwo C))
    (OriginalBoundariesTwo D) (OriginalBoundariesTwo C)
    (originalPullCyclesTwo f) (originalPull_preserves_boundaries f)

private theorem originalModuleQuotientMap_id_of_eq {V : Type} [AddCommGroup V] [Module ℚ V]
    (U : Submodule ℚ V) (F : V →ₗ[ℚ] V) (h : U ≤ Submodule.comap F U)
    (e : F = LinearMap.id) : originalModuleQuotientMap U U F h = LinearMap.id := by
  subst F
  exact U.mapQ_id h

private theorem originalModuleQuotientMap_comp_of_eq {V W Z : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]
    (U : Submodule ℚ V) (S : Submodule ℚ W) (T : Submodule ℚ Z)
    (F : V →ₗ[ℚ] W) (G : W →ₗ[ℚ] Z) (J : V →ₗ[ℚ] Z)
    (hF : U ≤ Submodule.comap F S) (hG : S ≤ Submodule.comap G T)
    (hJ : U ≤ Submodule.comap J T) (e : J = G.comp F) :
    originalModuleQuotientMap U T J hJ =
      (originalModuleQuotientMap S T G hG).comp (originalModuleQuotientMap U S F hF) := by
  subst J
  exact Submodule.mapQ_comp U S T F G hF hG hJ

private theorem originalModuleQuotientMap_eq_of_diff {V W : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (U : Submodule ℚ V) (S : Submodule ℚ W)
    (F G : V →ₗ[ℚ] W) (hF : U ≤ Submodule.comap F S) (hG : U ≤ Submodule.comap G S)
    (h : ∀ a : V, F a - G a ∈ S) :
    originalModuleQuotientMap U S F hF = originalModuleQuotientMap U S G hG := by
  refine U.quot_hom_ext _ _ ?_
  intro a
  exact (Submodule.Quotient.eq S).2 (h a)

private theorem originalPullCyclesTwo_id (C : RationalChains) :
    originalPullCyclesTwo (𝟙 C) = LinearMap.id := by
  refine LinearMap.ext (fun a => ?_)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rfl

private theorem originalPullCyclesTwo_comp {C D E : RationalChains} (f : C ⟶ D) (g : D ⟶ E) :
    originalPullCyclesTwo (f ≫ g) = (originalPullCyclesTwo f).comp (originalPullCyclesTwo g) := by
  refine LinearMap.ext (fun a => ?_)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rfl

set_option maxHeartbeats 350000 in
theorem originalCohomologyTwoPull_id (C : RationalChains) :
    originalCohomologyTwoPull (𝟙 C) = LinearMap.id := by
  unfold originalCohomologyTwoPull
  have h := @originalModuleQuotientMap_id_of_eq (↥(OriginalCycleTwo C))
    (Submodule.addCommGroup (OriginalCycleTwo C)) (Submodule.module (OriginalCycleTwo C))
    (OriginalBoundariesTwo C) (originalPullCyclesTwo (𝟙 C))
    (originalPull_preserves_boundaries (𝟙 C)) (originalPullCyclesTwo_id C)
  exact h

set_option maxHeartbeats 350000 in
theorem originalCohomologyTwoPull_comp {C D E : RationalChains} (f : C ⟶ D) (g : D ⟶ E) :
    originalCohomologyTwoPull (f ≫ g) =
      (originalCohomologyTwoPull f).comp (originalCohomologyTwoPull g) := by
  unfold originalCohomologyTwoPull
  have h := @originalModuleQuotientMap_comp_of_eq
    (↥(OriginalCycleTwo E)) (↥(OriginalCycleTwo D)) (↥(OriginalCycleTwo C))
    (Submodule.addCommGroup (OriginalCycleTwo E)) (Submodule.module (OriginalCycleTwo E))
    (Submodule.addCommGroup (OriginalCycleTwo D)) (Submodule.module (OriginalCycleTwo D))
    (Submodule.addCommGroup (OriginalCycleTwo C)) (Submodule.module (OriginalCycleTwo C))
    (OriginalBoundariesTwo E) (OriginalBoundariesTwo D) (OriginalBoundariesTwo C)
    (originalPullCyclesTwo g) (originalPullCyclesTwo f) (originalPullCyclesTwo (f ≫ g))
    (originalPull_preserves_boundaries g) (originalPull_preserves_boundaries f)
    (originalPull_preserves_boundaries (f ≫ g)) (originalPullCyclesTwo_comp f g)
  exact h

private theorem originalPullCyclesTwo_diff_of_homotopy {C D : RationalChains}
    {f g : C ⟶ D} (H : Homotopy f g) (a : ↥(OriginalCycleTwo D)) :
    originalPullCyclesTwo f a - originalPullCyclesTwo g a ∈ OriginalBoundariesTwo C := by
  refine ⟨a.val.comp (H.hom 1 2).hom, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change a.val (H.hom 1 2 (C.d 2 1 z)) =
    a.val (f.f 2 z) - a.val (g.f 2 z)
  have hzero : a.val (D.d 3 2 (H.hom 2 3 z)) = 0 :=
    congrArg (fun F : OriginalCochain D 3 => F (H.hom 2 3 z))
      (LinearMap.mem_ker.mp a.property)
  have h : a.val (f.f 2 z) = a.val (H.hom 1 2 (C.d 2 1 z)) + a.val (g.f 2 z) := by
    simpa only [map_add, hzero, add_zero] using
      congrArg (fun u : D.X 2 => a.val u) (H.comm_succ_apply 1 z)
  exact (sub_eq_iff_eq_add.mpr h).symm

set_option maxHeartbeats 350000 in
/-- On degree-two cocycles the difference is an actual coboundary. -/
theorem originalCohomologyTwoPull_of_homotopy {C D : RationalChains} {f g : C ⟶ D}
    (H : Homotopy f g) :
    originalCohomologyTwoPull f = originalCohomologyTwoPull g := by
  unfold originalCohomologyTwoPull
  have h := @originalModuleQuotientMap_eq_of_diff (↥(OriginalCycleTwo D)) (↥(OriginalCycleTwo C))
    (Submodule.addCommGroup (OriginalCycleTwo D)) (Submodule.module (OriginalCycleTwo D))
    (Submodule.addCommGroup (OriginalCycleTwo C)) (Submodule.module (OriginalCycleTwo C))
    (OriginalBoundariesTwo D) (OriginalBoundariesTwo C) (originalPullCyclesTwo f)
    (originalPullCyclesTwo g) (originalPull_preserves_boundaries f)
    (originalPull_preserves_boundaries g) (originalPullCyclesTwo_diff_of_homotopy H)
  exact h

structure ActualTwoPullbackEquivalence {C D : RationalChains}
    (f : C ⟶ D) (g : D ⟶ C) : Prop where
  on_source : (originalCohomologyTwoPull f).comp (originalCohomologyTwoPull g) = LinearMap.id
  on_target : (originalCohomologyTwoPull g).comp (originalCohomologyTwoPull f) = LinearMap.id

theorem original_actual_two_pullback_equivalence {C D : RationalChains}
    (f : C ⟶ D) (g : D ⟶ C) (hC : Homotopy (𝟙 C) (f ≫ g))
    (hD : Homotopy (𝟙 D) (g ≫ f)) : ActualTwoPullbackEquivalence f g := by
  constructor
  · rw [← originalCohomologyTwoPull_comp, ← originalCohomologyTwoPull_of_homotopy hC,
      originalCohomologyTwoPull_id]
  · rw [← originalCohomologyTwoPull_comp, ← originalCohomologyTwoPull_of_homotopy hD,
      originalCohomologyTwoPull_id]

#print axioms originalCohomologyTwoPull_of_homotopy
#print axioms original_actual_two_pullback_equivalence

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.CohomologyReceiver
