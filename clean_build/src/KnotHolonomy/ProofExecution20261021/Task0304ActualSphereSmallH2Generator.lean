import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso
import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereOverlapH1QGenerator

/-! Actual nonzero scalar-span generator of the SAME small image-complex H2.
The original M587 payload and exact LES-delta forward map are retained.
SOURCE ONLY: no small/full comparison or full-sphere H2 claim is made. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace M598Internal

private theorem completeGenerator_transport
    {M N : Type u}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (e : M ≃ₗ[ℚ] N) (gN : N) (hgN : gN ≠ 0)
    (hgen : ∀ z : N, ∃ q : ℚ, z = q • gN) :
    e.symm gN ≠ 0 ∧
      (∀ z : M, ∃ q : ℚ, z = q • e.symm gN) ∧
      e (e.symm gN) = gN := by
  refine ⟨(e.symm.map_ne_zero_iff).2 hgN,?_,e.apply_symm_apply gN⟩
  intro z
  obtain ⟨q,hq⟩ := hgen (e z)
  refine ⟨q,?_⟩
  calc
    z = e.symm (e z) := (e.symm_apply_apply z).symm
    _ = e.symm (q • gN) := congrArg e.symm hq
    _ = q • e.symm gN := e.symm.map_smul q gN

end M598Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallH2Generator
open M598Internal

theorem actual_sphere_small_h2_generator :
let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let A : Set X := U ∩ V
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let kU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  let kV : TopCat.of ↥A ⟶ TopCat.of ↥V :=
    TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
      continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
  let CU := C.obj (TopCat.of ↥U)
  let CV := C.obj (TopCat.of ↥V)
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let B : ChainComplex (ModuleCat.{u} ℚ) ℕ := CU ⊞ CV
  let f : B ⟶ CX := biprod.desc (C.map iU) (C.map iV)
  let tau : CA ⟶ B := biprod.lift (C.map kU) (-(C.map kV))
  let S : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.image f
  let sigma : B ⟶ S := CategoryTheory.Limits.factorThruImage f
  ∃ hzero : tau ≫ sigma = 0,
    ∃ hSE : (ShortComplex.mk tau sigma hzero).ShortExact,
      IsZero (B.homology 2) ∧ IsZero (B.homology 1) ∧
        ∃ e : S.homology 2 ≃ₗ[ℚ] CA.homology 1,
          e.toLinearMap = (hSE.δ 2 1 (by decide)).hom ∧
            ∃ gA : CA.homology 1,
              gA ≠ 0 ∧ (∀ z : CA.homology 1, ∃ q : ℚ, z = q • gA) ∧
                ∃ g2 : S.homology 2,
                  g2 = e.symm gA ∧ g2 ≠ 0 ∧
                    (∀ z : S.homology 2, ∃ q : ℚ, z = q • g2) ∧
                    e g2 = gA ∧ (hSE.δ 2 1 (by decide)).hom g2 = gA := by
  obtain ⟨hzero,hSE,hB2,hB1,e,hMap⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso.actual_sphere_small_homology_connecting_iso.{u}
  refine ⟨hzero,hSE,hB2,hB1,e,hMap,?_⟩
  -- HA unfolds to CA.homology 1 via the actual singularHomologyFunctor definition.
  -- No opaque-model equality or additional isomorphism is supplied or assumed.
  obtain ⟨E,hE,L,hL,gA,hgA,hgenA⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereOverlapH1QGenerator.actual_sphere_overlap_h1q_generator.{u}
  obtain ⟨hNZ,hSpan,hImage⟩ := completeGenerator_transport e gA hgA hgenA
  refine ⟨gA,hgA,hgenA,e.symm gA,rfl,hNZ,hSpan,hImage,?_⟩
  calc
    _ = e (e.symm gA) := by rw [← hMap]; rfl
    _ = gA := hImage

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallH2Generator
