import P032TE02CupReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open DG01 DG01.RationalCap PD03Reentry1024 PD08Reentry1057

theorem original_cap_zero (Y : TopCat.{0}) (p q : ℕ) : PD01Data.actual.cap Y p q 0 = 0 := by
  change rationalAWChains Y p q 0 = 0
  exact rationalAWChains_zero Y p q

theorem originalDegreeOneCup_sub_left (Y : TopCat.{0})
    (a a' b : (awQChains Y).X 1 ⟶ coeff) :
    originalDegreeOneCup Y (a-a') b = originalDegreeOneCup Y a b - originalDegreeOneCup Y a' b := by
  change rationalAWChains Y 1 1 (a-a') ≫ b =
    rationalAWChains Y 1 1 a ≫ b - rationalAWChains Y 1 1 a' ≫ b
  rw [aw_sub,Preadditive.sub_comp]

theorem originalDegreeOneCup_sub_right (Y : TopCat.{0})
    (a b b' : (awQChains Y).X 1 ⟶ coeff) :
    originalDegreeOneCup Y a (b-b') = originalDegreeOneCup Y a b - originalDegreeOneCup Y a b' :=
  Preadditive.comp_sub _ _ _

theorem originalDegreeOneCup_closed (Y : TopCat.{0})
    (a b : (awQChains Y).X 1 ⟶ coeff)
    (ha : (awQChains Y).d 2 1 ≫ a = 0) (hb : (awQChains Y).d 2 1 ≫ b = 0) :
    (awQChains Y).d 3 2 ≫ originalDegreeOneCup Y a b = 0 := by
  have h := PD02Data.actual.boundary Y 1 1 a
  rw [ha,original_cap_zero,comp_zero,sub_zero] at h
  simp only [pow_one,neg_one_zsmul] at h
  have hh := congrArg (fun f => f ≫ b) h
  rw [Category.assoc,hb,comp_zero,Preadditive.neg_comp] at hh
  change (awQChains Y).d 3 2 ≫ (PD01Data.actual.cap Y 1 1 a ≫ b) = 0
  rw [←Category.assoc]
  exact neg_eq_zero.mp hh.symm

theorem original_degree_one_cap_cycle (Y : TopCat.{0})
    (a : (awQChains Y).X 1 ⟶ coeff) (ha : (awQChains Y).d 2 1 ≫ a = 0)
    (z : (awQChains Y).X 2) (hz : ((awQChains Y).d 2 1).hom z = 0) :
    ((awQChains Y).d 1 0).hom ((PD01Data.actual.cap Y 1 1 a).hom z) = 0 := by
  have h := actual_closed_cycle_cap_sign Y 1 0 a z hz
  rw [ha,original_cap_zero] at h
  simpa only [ModuleCat.hom_zero,LinearMap.zero_apply,zsmul_zero] using h

theorem originalDegreeOneCup_coboundary_left (Y : TopCat.{0})
    (u : (awQChains Y).X 0 ⟶ coeff) (b : (awQChains Y).X 1 ⟶ coeff)
    (hb : (awQChains Y).d 2 1 ≫ b = 0)
    (z : (awQChains Y).X 2) (hz : ((awQChains Y).d 2 1).hom z = 0) :
    (originalDegreeOneCup Y ((awQChains Y).d 1 0 ≫ u) b).hom z = 0 := by
  have h := actual_closed_cycle_cap_sign Y 0 1 u z hz
  simp only [PD02Reentry1012.chainCast, Nat.zero_add, pow_one, neg_one_zsmul, neg_one_smul, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  have hh := congrArg b.hom h
  have h0 := ConcreteCategory.congr_hom hb ((PD01Data.actual.cap Y 0 2 u).hom z)
  change b.hom (((awQChains Y).d 2 1).hom ((PD01Data.actual.cap Y 0 2 u).hom z)) = 0 at h0
  change b.hom (((awQChains Y).d 2 1).hom ((PD01Data.actual.cap Y 0 2 u).hom z)) =
    b.hom (-((PD01Data.actual.cap Y 1 1 ((awQChains Y).d 1 0 ≫ u)).hom z)) at hh
  rw [h0,map_neg] at hh
  exact neg_eq_zero.mp hh.symm

theorem originalDegreeOneCup_coboundary_right (Y : TopCat.{0})
    (a : (awQChains Y).X 1 ⟶ coeff) (ha : (awQChains Y).d 2 1 ≫ a = 0)
    (u : (awQChains Y).X 0 ⟶ coeff)
    (z : (awQChains Y).X 2) (hz : ((awQChains Y).d 2 1).hom z = 0) :
    (originalDegreeOneCup Y a ((awQChains Y).d 1 0 ≫ u)).hom z = 0 := by
  change u.hom (((awQChains Y).d 1 0).hom ((PD01Data.actual.cap Y 1 1 a).hom z)) = 0
  rw [original_degree_one_cap_cycle Y a ha z hz,map_zero]

/-- The literal cup evaluation respects both cochain quotient relations
and the original homology quotient relation. -/
theorem originalDegreeOneCup_quotient_invariant (Y : TopCat.{0})
    (a a' b b' : ((awQChains Y).linearYonedaObj ℚ coeff).cycles 1)
    (z z' : (awQChains Y).cycles 2)
    (ha : ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom a =
      (((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom a'))
    (hb : ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b =
      (((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b'))
    (hz : ((awQChains Y).homologyπ 2).hom z = ((awQChains Y).homologyπ 2).hom z') :
    (originalDegreeOneCup Y
      ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom a)
      ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom b)).hom
        (((awQChains Y).iCycles 2).hom z) =
    (originalDegreeOneCup Y
      ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom a')
      ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom b')).hom
        (((awQChains Y).iCycles 2).hom z') := by
  let C := awQChains Y
  let D := C.linearYonedaObj ℚ coeff
  let ar := (D.iCycles 1).hom a
  let ar' := (D.iCycles 1).hom a'
  let br := (D.iCycles 1).hom b
  let br' := (D.iCycles 1).hom b'
  let zr := (C.iCycles 2).hom z
  let zr' := (C.iCycles 2).hom z'
  have hac : C.d 2 1 ≫ ar' = 0 := ConcreteCategory.congr_hom (D.iCycles_d 1 2) a'
  have hbc : C.d 2 1 ≫ br = 0 := ConcreteCategory.congr_hom (D.iCycles_d 1 2) b
  have hbc' : C.d 2 1 ≫ br' = 0 := ConcreteCategory.congr_hom (D.iCycles_d 1 2) b'
  have hzc : (C.d 2 1).hom zr = 0 := ConcreteCategory.congr_hom (C.iCycles_d 2 1) z
  obtain ⟨u,hu⟩ := (D.moduleCat_homologyπ_eq_iff (n:=1) (m:=0) (by simp) a a').mp ha
  change C.d 1 0 ≫ u = ar-ar' at hu
  obtain ⟨t,ht⟩ := (D.moduleCat_homologyπ_eq_iff (n:=1) (m:=0) (by simp) b b').mp hb
  change C.d 1 0 ≫ t = br-br' at ht
  obtain ⟨c,hc⟩ := (C.moduleCat_homologyπ_eq_iff (n:=2) (m:=3) (by simp) z z').mp hz
  change (C.d 3 2).hom c = zr-zr' at hc
  have hleft : (originalDegreeOneCup Y ar br).hom zr = (originalDegreeOneCup Y ar' br).hom zr := by
    have h := originalDegreeOneCup_coboundary_left Y u br hbc zr hzc
    rw [hu,originalDegreeOneCup_sub_left,ModuleCat.hom_sub,LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  have hright : (originalDegreeOneCup Y ar' br).hom zr = (originalDegreeOneCup Y ar' br').hom zr := by
    have h := originalDegreeOneCup_coboundary_right Y ar' hac t zr hzc
    rw [ht,originalDegreeOneCup_sub_right,ModuleCat.hom_sub,LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  have hcycle : (originalDegreeOneCup Y ar' br').hom zr = (originalDegreeOneCup Y ar' br').hom zr' := by
    have h := ConcreteCategory.congr_hom (originalDegreeOneCup_closed Y ar' br' hac hbc') c
    change (originalDegreeOneCup Y ar' br').hom ((C.d 3 2).hom c) = 0 at h
    rw [hc,map_sub] at h
    exact sub_eq_zero.mp h
  exact hleft.trans (hright.trans hcycle)

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD06 TE01
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local notation "Y" => TopCat.of Sigma
local instance cupSurfaceT2Space : T2Space Sigma := originalSigmaHausdorff x d S.completion
local instance cupSurfaceCompactSpace : CompactSpace Sigma := originalSigma_compact x d S.completion

abbrev actualSurfaceCupPairing := actualSurfaceCapPairing x d n S

theorem actualSurfaceCupPairing_on_representatives
    (a b : ((awQChains Y).linearYonedaObj ℚ coeff).cycles 1)
    (z : (awQChains Y).cycles 2)
    (hz : ((awQChains Y).homologyπ 2).hom z = surfaceFundamentalClass x d n S) :
    actualSurfaceCupPairing x d n S
        ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom a)
        ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b) =
      ((originalDegreeOneCup Y
        ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom a)
        ((((awQChains Y).linearYonedaObj ℚ coeff).iCycles 1).hom b)).hom
        (((awQChains Y).iCycles 2).hom z)).down := by
  obtain ⟨a',b',z',ha',hb',hz',h⟩ := original_closed_cup_representatives Y
    ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom a)
    ((((awQChains Y).linearYonedaObj ℚ coeff).homologyπ 1).hom b)
    (surfaceFundamentalClass x d n S)
  have hi := originalDegreeOneCup_quotient_invariant Y a' a b' b z' z ha' hb' (hz'.trans hz.symm)
  exact h.trans (congrArg ULift.down hi)

theorem actualSurfaceCupPairing_nondegenerate :
    (∀ a, (∀ b, actualSurfaceCupPairing x d n S a b = 0) → a = 0) ∧
    (∀ b, (∀ a, actualSurfaceCupPairing x d n S a b = 0) → b = 0) :=
  actualSurfaceCapPairing_nondegenerate x d n S

#print axioms originalDegreeOneCup_closed
#print axioms originalDegreeOneCup_quotient_invariant
#print axioms actualSurfaceCupPairing_on_representatives
#print axioms actualSurfaceCupPairing_nondegenerate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
