import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT01
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualIntegralWToClosedH2
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open DifferentialGeometry.Topology
private abbrev Z := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev H (k : ℕ) := (singularHomologyFunctor (ModuleCat ℤ) k).obj Z

/-- Degree zero of the literal empty intersection, for the exact integral
coefficient, from the actual Mathlib component comparison. -/
private theorem ct01_H0_empty {Y : Type} [TopologicalSpace Y] [IsEmpty Y] :
    IsZero ((H 0).obj (TopCat.of Y)) := by
  let : IsEmpty (ZerothHomotopy Y) := ⟨fun a => by
    induction a with
    | mk y => exact isEmptyElim y⟩
  have h : IsZero (∐ (fun (_ : ZerothHomotopy Y) => Z)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro j
    exact isEmptyElim j
  exact h.of_iso (TopCat.singularHomology₀Iso (TopCat.of Y) Z)


private theorem zEmpty {Y : Type} [TopologicalSpace Y] [IsEmpty Y] (n : ℕ) :
    IsZero ((H n).obj (TopCat.of Y)) := by
  cases n with
  | zero => exact ct01_H0_empty
  | succ n => exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) (n+1) Z (TopCat.of Y) (by omega)

private theorem sumZero {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (zS : IsZero ((H (n+1)).obj (TopCat.of Y))) :
    IsZero ((H (n+1)).obj (TopCat.of (Y ⊕ Y))) := by
  let L : Set (Y ⊕ Y) := range Sum.inl
  let R : Set (Y ⊕ Y) := range Sum.inr
  have el : IsOpenEmbedding (Sum.inl : Y → Y ⊕ Y) := IsOpenEmbedding.inl
  have er : IsOpenEmbedding (Sum.inr : Y → Y ⊕ Y) := IsOpenEmbedding.inr
  have hl : IsOpen L := el.isOpen_range
  have hr : IsOpen R := er.isOpen_range
  have cov : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    cases p with
    | inl a => exact Or.inl (mem_range_self a)
    | inr b => exact Or.inr (mem_range_self b)
  let : IsEmpty ↥(L ∩ R) := ⟨fun p => by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := p.property
    cases ha.trans hb.symm⟩
  have zW : IsZero ((H n).obj (TopCat.of ↥(L ∩ R))) := zEmpty n
  let el₀ : TopCat.of Y ≅ TopCat.of (↥L) :=
    TopCat.isoOfHomeo (X := TopCat.of Y) (Y := TopCat.of (↥L)) el.isEmbedding.toHomeomorph
  let er₀ : TopCat.of Y ≅ TopCat.of (↥R) :=
    TopCat.isoOfHomeo (X := TopCat.of Y) (Y := TopCat.of (↥R)) er.isEmbedding.toHomeomorph
  let il := (H (n+1)).mapIso el₀
  let ir := (H (n+1)).mapIso er₀
  have zl : IsZero ((H (n+1)).obj (TopCat.of ↥L)) := zS.of_iso il.symm
  have zr : IsZero ((H (n+1)).obj (TopCat.of ↥R)) := zS.of_iso ir.symm
  let HL := (TopCat.toSSet.obj (TopCat.of (↥L))).homology Z (n+1)
  let HR := (TopCat.toSSet.obj (TopCat.of (↥R))).homology Z (n+1)
  let HY := (TopCat.toSSet.obj (TopCat.of (Y ⊕ Y))).homology Z (n+1)
  have zL : IsZero HL := zl
  have zR : IsZero HR := zr
  let f : HL ⊞ HR ⟶ HY := SSet.mayerVietorisFromBiprod Z
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal L)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal R))) (n+1)
  let ef := TopCat.mayerVietoris_exact₃ (X:=TopCat.of (Y ⊕ Y)) Z hl hr cov (n+1) n rfl
  let : Epi f := ef.epi_f (zW.eq_of_tgt _ _)
  have hf : f = 0 :=
    biprod.hom_ext' f 0 (zL.eq_of_src _ _) (zR.eq_of_src _ _)
  change IsZero HY
  apply (IsZero.iff_id_eq_zero HY).mpr
  apply (cancel_epi f).mp
  calc
    f ≫ 𝟙 HY = f := Category.comp_id f
    _ = 0 := hf
    _ = f ≫ (0 : HY ⟶ HY) := by rw [comp_zero]


open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing
open GP031045V2
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientCapsOpenSDRV2
open CT01CurrentAmbientOverlapProjectionV4 CT01CurrentFixedClockSeamHomeomorph
open CT01AmbientSmallSignedClock CT01LiteralRetainedW
attribute [local instance] quotientTopology

private def strongCoreEquiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A,B)) (hi : StrongCore i) : ContinuousMap.HomotopyEquiv A B := by
  let r := Classical.choose hi
  let H₀ := Classical.choose (Classical.choose_spec hi)
  obtain ⟨hinv,h0,h1,_⟩ := Classical.choose_spec (Classical.choose_spec hi)
  have hl : ContinuousMap.Homotopy (r.comp i) (ContinuousMap.id A) :=
    ⟨⟨Prod.snd,continuous_snd⟩,fun p => (hinv p).symm,fun _ => rfl⟩
  have hr : ContinuousMap.Homotopy (ContinuousMap.id B) (i.comp r) := ⟨H₀,h0,h1⟩
  exact ⟨i,r,⟨hl⟩,⟨hr.symm⟩⟩

private theorem sphereZero (n : ℕ) (hp : 0 < n) (hlt : n < 3) :
    IsZero ((H n).obj (TopCat.of UnitS3)) := by
  let : Subsingleton ((H n).obj (TopCat.of UnitS3)) := by
    change Subsingleton (integralSingularHomology n (Metric.sphere (0:E4) 1))
    exact integralSphereHomology_subsingleton 3 n _ (by simp) (by omega) (by omega)
  exact ModuleCat.isZero_of_subsingleton ((H n).obj (TopCat.of UnitS3))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "Ret" => ambientRetainedOpen x d G
local notation "Caps" => ambientCapsOpen x d G

/-- Actual native ambient cap, not either source surface cap, so positive
integral homology vanishes in every degree. -/
theorem actual_CT01_ambient_caps_positive_integral_zero (n : ℕ) (hn : 0 < n) :
    IsZero ((H n).obj (TopCat.of ↥Caps)) := by
  let B := Metric.ball (0:E4) 1
  let : ContractibleSpace B := Metric.contractibleSpace_ball (by norm_num)
  have hb : IsZero ((H n).obj (TopCat.of B)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Z (TopCat.of B) (by omega)
  have hh : IsZero ((H n).obj (TopCat.of (actualTwoCapPieces x d))) := by
    change IsZero ((H n).obj (TopCat.of (B ⊕ B)))
    cases n with
    | zero => omega
    | succ k => exact sumZero k hb
  let e : actualTwoCapPieces x d ≃ₜ ↥Caps := ct01CurrentCapsOpenChart x d G
  exact hh.of_iso ((H n).mapIso (TopCat.isoOfHomeo e)).symm

/-- Physical overlap homology read from the two exact checked S³ seam
coordinates at this very CT01 clock, in retained-first MV order. -/
theorem actual_CT01_ambient_overlap_low_integral_zero (K : CT01Data x d G)
    (n : ℕ) (hn : 0 < n) (hlt : n < 3) :
    IsZero ((H n).obj (TopCat.of ↥(Ret ∩ Caps))) := by
  let := actualAmbientTopology x d G
  let i := ct01CurrentAmbientCompactSeamIntoOverlap x d G K.clock
  let a := ct01_actual_compact_seam_homeomorph x d G K.clock
  let e := strongCoreEquiv i K.ambient.2.2.1.2.2
  have zz : IsZero ((H n).obj (TopCat.of (UnitS3 ⊕ UnitS3))) := by
    cases n with
    | zero => omega
    | succ k => exact sumZero k (sphereZero (k+1) (by omega) hlt)
  let order : ↥(Caps ∩ Ret) ≃ₜ ↥(Ret ∩ Caps) := Homeomorph.setCongr (inter_comm Caps Ret)
  let allMaps := a.toHomotopyEquiv.trans (e.trans order.toHomotopyEquiv)
  exact zz.of_iso (allMaps.singularHomologyIso Z n).symm

/-- The retained open inclusion into X is an integral H₂ isomorphism by
actual retained-first Mayer–Vietoris. This does not assume CT04, CT05, or CT06. -/
theorem actual_CT01_retained_open_to_X_integral_H2_iso (K : CT01Data x d G) :
    IsIso ((H 2).map (TopCat.ofHom (ContinuousMap.subtypeVal Ret))) := by
  obtain ⟨hRet,hCaps,hCov⟩ := K.ambient.1
  have zi := actual_CT01_ambient_overlap_low_integral_zero x d G K 2 (by decide) (by decide)
  have zδ := actual_CT01_ambient_overlap_low_integral_zero x d G K 1 (by decide) (by decide)
  have zc := actual_CT01_ambient_caps_positive_integral_zero x d G 2 (by decide)
  let r := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Ret))
  let c := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Caps))
  let f := SSet.mayerVietorisFromBiprod Z r c 2
  let e₁ := TopCat.mayerVietoris_exact₂ (X := TopCat.of XX) Z hRet hCaps hCov 2
  let e₂ := TopCat.mayerVietoris_exact₃ (X := TopCat.of XX) Z hRet hCaps hCov 2 1 rfl
  let : Mono f := e₁.mono_g (zi.eq_of_src _ _)
  let : Epi f := e₂.epi_f (zδ.eq_of_tgt _ _)
  let : IsIso f := isIso_of_mono_of_epi f
  let HL := (TopCat.toSSet.obj (TopCat.of ↥Ret)).homology Z 2
  let HR := (TopCat.toSSet.obj (TopCat.of ↥Caps)).homology Z 2
  let i : HL ⟶ HL ⊞ HR := biprod.inl
  let : IsIso i := by
    refine ⟨biprod.fst,biprod.inl_fst,?_⟩
    apply biprod.hom_ext _ _
    · rw [Category.assoc,biprod.inl_fst,Category.comp_id,Category.id_comp]
    · exact zc.eq_of_tgt _ _
  have hh : i ≫ f = SSet.homologyMap r Z 2 := SSet.inl_mayerVietorisFromBiprod Z r c 2
  change IsIso (SSet.homologyMap r Z 2)
  rw [←hh]
  infer_instance

/-- Exact frozen A4 original W→X through its literal original retained
inclusion, not H₂ of an independently chosen collar-truncated substitute. -/
theorem actual_CT01_original_W_to_X_integral_H2_iso (K : CT01Data x d G) :
    letI := actualAmbientTopology x d G
    IsIso ((H 2).map (TopCat.ofHom
      ((ContinuousMap.subtypeVal Ret).comp (actual_CT01_retained_W_inclusion x d G)))) := by
  let := actualAmbientTopology x d G
  let i := actual_CT01_retained_W_inclusion x d G
  let j := ContinuousMap.subtypeVal Ret
  let e := strongCoreEquiv i K.originalW.1
  let : IsIso ((H 2).map (TopCat.ofHom i)) := by
    change IsIso ((H 2).map (TopCat.ofHom e.toFun))
    rw [←e.singularHomologyIso_hom Z 2]
    infer_instance
  let : IsIso ((H 2).map (TopCat.ofHom j)) :=
    actual_CT01_retained_open_to_X_integral_H2_iso x d G K
  change IsIso ((H 2).map (TopCat.ofHom i ≫ TopCat.ofHom j))
  rw [(H 2).map_comp]
  infer_instance

#print axioms actual_CT01_ambient_caps_positive_integral_zero
#print axioms actual_CT01_ambient_overlap_low_integral_zero
#print axioms actual_CT01_retained_open_to_X_integral_H2_iso
#print axioms actual_CT01_original_W_to_X_integral_H2_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualIntegralWToClosedH2
