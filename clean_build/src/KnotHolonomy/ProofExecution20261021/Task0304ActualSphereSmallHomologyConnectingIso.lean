import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact
import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereCoverContractible
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Actual small-sphere H2 to overlap H1 connecting isomorphism, SOURCE ONLY.
The small complex is the same canonical image of the sum of inclusions.
No comparison with the full-space complex or H2 generator is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace M587Internal

private theorem positiveHomology_isZero_of_id_const_homotopy
    (R : ModuleCat.{u} ℚ) (X : TopCat.{u}) (x : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X)
      (ContinuousMap.const X x))
    (n : ℕ) (hn : n ≠ 0) :
    IsZero
      (((((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).obj X)).homology n) := by
  classical
  let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
    (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  change IsZero (F.obj X)
  letI : TopologicalSpace (PUnit.{u + 1}) := ⊥
  let point : TopCat.{u} := TopCat.of (PUnit.{u + 1})
  let p : X ⟶ point :=
    TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1}))
  let s : point ⟶ X :=
    TopCat.ofHom (ContinuousMap.const (PUnit.{u + 1}) x)
  let c : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x)
  have hps : p ≫ s = c := by
    rfl
  have hpoint : IsZero (F.obj point) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) n R point hn
  have Hcat : TopCat.Homotopy (𝟙 X) c := H
  have hmaps := Hcat.congr_homologyMap_singularChainComplexFunctor R n
  change F.map (𝟙 X) = F.map c at hmaps
  apply (IsZero.iff_id_eq_zero (F.obj X)).2
  calc
    𝟙 (F.obj X) = F.map (𝟙 X) := (F.map_id X).symm
    _ = F.map c := hmaps
    _ = F.map (p ≫ s) := congrArg (fun k : X ⟶ X => F.map k) hps.symm
    _ = F.map p ≫ F.map s := F.map_comp p s
    _ = 0 := by
      rw [hpoint.eq_zero_of_src (F.map s), comp_zero]

/- No inputs: the actual M576 contraction data supply both H terms below.
   Coefficients are literally ModuleCat.of ℚ (ULift.{u} ℚ). -/
private theorem actualSphereCover_positiveHomology_isZero :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let X : Type u := ULift.{u} ↥(Metric.sphere (0 : E3) 1)
    let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
    let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    ∀ (n : ℕ), n ≠ 0 →
      IsZero ((C.obj (TopCat.of ↥U)).homology n) ∧
        IsZero ((C.obj (TopCat.of ↥V)).homology n) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} ↥(Metric.sphere (0 : E3) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  change ∀ (n : ℕ), n ≠ 0 →
    IsZero ((C.obj (TopCat.of ↥U)).homology n) ∧
      IsZero ((C.obj (TopCat.of ↥V)).homology n)
  obtain ⟨hU,hV,hUeq,hVeq,hCU,hCV,HU,HV,hHU,hHV⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereCoverContractible.actual_sphere_cover_contractible.{u}
  intro n hn
  exact
    ⟨positiveHomology_isZero_of_id_const_homotopy R (TopCat.of ↥U)
        (hU.symm 0) HU n hn,
      positiveHomology_isZero_of_id_const_homotopy R (TopCat.of ↥V)
        (hV.symm 0) HV n hn⟩


private theorem chain_biprod_homology_isZero
    (P Q : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)
    (hP : IsZero (P.homology n)) (hQ : IsZero (Q.homology n)) :
    IsZero ((P ⊞ Q).homology n) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n
  letI : F.Additive := inferInstance
  letI : PreservesFiniteBiproducts F :=
    Functor.preservesFiniteBiproductsOfAdditive F
  letI : PreservesBinaryBiproduct P Q F :=
    preservesBinaryBiproduct_of_preservesBiproduct F P Q
  -- Match EXACTLY the target biproduct used by the actual mapBiprod API.
  -- This changes no source biproduct: P ⊞ Q remains the original actual B.
  letI : HasBinaryBiproduct (F.obj P) (F.obj Q) :=
    Functor.hasBinaryBiproduct_of_preserves F P Q
  have hP' : IsZero (F.obj P) := hP
  have hQ' : IsZero (F.obj Q) := hQ
  have hTarget : IsZero (F.obj P ⊞ F.obj Q) :=
    (biprod_isZero_iff (F.obj P) (F.obj Q)).2 ⟨hP',hQ'⟩
  change IsZero (F.obj (P ⊞ Q))
  exact hTarget.of_iso (F.mapBiprod P Q)


private abbrev sphereX : Type u :=
  ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
private def sphereU : Set sphereX.{u} := {x | -(1 : ℝ) < x.down.val 0}
private def sphereV : Set sphereX.{u} := {x | x.down.val 0 < (1 : ℝ)}
private abbrev sphereA : Set sphereX.{u} := sphereU ∩ sphereV
private abbrev sphereC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))
private def sphereIU : TopCat.of ↥sphereU.{u} ⟶ TopCat.of sphereX.{u} :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def sphereIV : TopCat.of ↥sphereV.{u} ⟶ TopCat.of sphereX.{u} :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def sphereKU : TopCat.of ↥sphereA.{u} ⟶ TopCat.of ↥sphereU.{u} :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
private def sphereKV : TopCat.of ↥sphereA.{u} ⟶ TopCat.of ↥sphereV.{u} :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,
    continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩

private abbrev sphereCU := sphereC.{u}.obj (TopCat.of ↥sphereU)
private abbrev sphereCV := sphereC.{u}.obj (TopCat.of ↥sphereV)
private abbrev sphereCA := sphereC.{u}.obj (TopCat.of ↥sphereA)
private abbrev sphereCX := sphereC.{u}.obj (TopCat.of sphereX)
private abbrev sphereB : ChainComplex (ModuleCat.{u} ℚ) ℕ := sphereCU ⊞ sphereCV
private def sphereSum : sphereB.{u} ⟶ sphereCX.{u} :=
  biprod.desc (sphereC.map sphereIU) (sphereC.map sphereIV)
private def sphereTau : sphereCA.{u} ⟶ sphereB.{u} :=
  biprod.lift (sphereC.map sphereKU) (-(sphereC.map sphereKV))
private abbrev sphereSmall : ChainComplex (ModuleCat.{u} ℚ) ℕ := image sphereSum
private def sphereSigma : sphereB.{u} ⟶ sphereSmall.{u} := factorThruImage sphereSum

private theorem actualConnectingIso :
    ∃ hzero : sphereTau.{u} ≫ sphereSigma.{u} = 0,
      ∃ hSE : (ShortComplex.mk sphereTau.{u} sphereSigma.{u} hzero).ShortExact,
        IsZero (sphereB.{u}.homology 2) ∧ IsZero (sphereB.{u}.homology 1) ∧
          ∃ e : sphereSmall.{u}.homology 2 ≃ₗ[ℚ] sphereCA.{u}.homology 1,
            e.toLinearMap = (hSE.δ 2 1 (by decide)).hom := by
  obtain ⟨hzero,hSE,hRest⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact.actual_sphere_small_chain_short_exact.{u}
  have hUV : ∀ n : ℕ, n ≠ 0 →
      IsZero (sphereCU.{u}.homology n) ∧ IsZero (sphereCV.{u}.homology n) :=
    actualSphereCover_positiveHomology_isZero.{u}
  have hUV2 := hUV 2 (by decide)
  have hUV1 := hUV 1 (by decide)
  have hB2 : IsZero (sphereB.{u}.homology 2) :=
    chain_biprod_homology_isZero sphereCU.{u} sphereCV.{u} 2 hUV2.1 hUV2.2
  have hB1 : IsZero (sphereB.{u}.homology 1) :=
    chain_biprod_homology_isZero sphereCU.{u} sphereCV.{u} 1 hUV1.1 hUV1.2
  refine ⟨hzero,hSE,hB2,hB1,(hSE.δIso 2 1 (by decide) hB2 hB1).toLinearEquiv,?_⟩
  rfl

end M587Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso
open M587Internal

theorem actual_sphere_small_homology_connecting_iso :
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
          e.toLinearMap = (hSE.δ 2 1 (by decide)).hom := by
  exact actualConnectingIso.{u}

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso
